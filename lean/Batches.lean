import Columns

namespace StreamGraph

def owner (m a : Nat) := if a < 15*m then a%15/5 else 2

/- Fill the hidden string with zeros. The player receives only the
ordered pairs of visible bits, along with the public padding length. -/
def fill (i : Nat) (bits : Bool × Bool) : Column :=
  if i = 0 then (bits.1,bits.2,false) else
  if i = 1 then (false,bits.1,bits.2) else (bits.2,false,bits.1)

theorem recover (i : Nat) (x : Column) : view i (fill i (view i x)) = view i x := by
  unfold view fill
  split <;> simp_all <;> split <;> simp_all

theorem localEdge {i a : Nat} {cs : List Column} (h : owner cs.length a = i) (b : Nat) :
    edge ((cs.map (view i)).map (fill i)) a b = edge cs a b := by
  induction cs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,edge,edge]
    by_cases ha : a < 15
    · have e : a / 5 = i := by
        unfold owner at h
        rw [List.length_cons,if_pos (by omega),Nat.mod_eq_of_lt ha] at h
        exact h
      simp only [ha,if_true,inside,e,recover]
    · have next : owner xs.length (a-15) = i := by
        unfold owner at h ⊢
        rw [List.length_cons] at h
        split at h <;> split <;> omega
      simp only [ha,if_false,ih next]

abbrev Row := Nat × List Nat

def neighbors (cs : List Column) (pad a : Nat) : List Nat :=
  (List.range (size cs pad)).filter (edge cs a)

theorem listed (cs : List Column) (pad a b : Nat) :
    b ∈ neighbors cs pad a ↔ b < size cs pad ∧ edge cs a b = true := by
  simp [neighbors]

def labels (m pad i : Nat) :=
  (List.range (15*m+pad)).filter (fun a => owner m a == i)

def batch (i pad : Nat) (seen : List (Bool × Bool)) : List Row :=
  (labels seen.length pad i).map fun a => (a, neighbors (seen.map (fill i)) pad a)

def rows (cs : List Column) (pad i : Nat) := batch i pad (cs.map (view i))

theorem fullLists (cs : List Column) (pad i : Nat) :
    rows cs pad i = (labels cs.length pad i).map (fun a => (a,neighbors cs pad a)) := by
  unfold rows batch
  rw [List.length_map]
  apply List.map_congr_left
  intro a ha
  have own := beq_iff_eq.mp (List.mem_filter.mp ha).2
  simp only [neighbors,size,List.length_map,Prod.mk.injEq,true_and]
  apply List.filter_congr
  exact fun b _ => localEdge own b

def stream (cs : List Column) (pad : Nat) :=
  rows cs pad 0 ++ (rows cs pad 1 ++ rows cs pad 2)

theorem labelPartition (m pad : Nat) :
    (labels m pad 0 ++ (labels m pad 1 ++ labels m pad 2)).Perm (List.range (15*m+pad)) := by
  let l := List.range (15*m+pad)
  let rest := l.filter (fun a => !(owner m a == 0))
  have h₀ := List.filter_append_perm (fun a => owner m a == 0) l
  have h₁ := List.filter_append_perm (fun a => owner m a == 1) rest
  have h : ∀ a, owner m a < 3 := by intro a; unfold owner; split <;> omega
  have one : rest.filter (fun a => owner m a == 1) = labels m pad 1 := by
    unfold rest labels
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    have cases3 : owner m a = 0 ∨ owner m a = 1 ∨ owner m a = 2 := by have := h a; omega
    rcases cases3 with e|e|e <;> simp [e]
  have two : rest.filter (fun a => !(owner m a == 1)) = labels m pad 2 := by
    unfold rest labels
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    have cases3 : owner m a = 0 ∨ owner m a = 1 ∨ owner m a = 2 := by have := h a; omega
    rcases cases3 with e|e|e <;> simp [e]
  rw [one,two] at h₁
  exact (h₁.append_left (labels m pad 0)).trans h₀

theorem complete (cs : List Column) (pad : Nat) :
    (stream cs pad).Perm ((List.range (size cs pad)).map (fun a => (a,neighbors cs pad a))) := by
  unfold stream
  rw [fullLists,fullLists,fullLists,← List.map_append,← List.map_append]
  exact (labelPartition cs.length pad).map _

/- A deterministic pass after fixing the coins. An arbitrary transition
can depend on the pass index. Messages are states with S bits. -/
abbrev State (S : Nat) := Fin (2^S)
abbrev Step (S : Nat) := Nat → State S → Row → State S

variable {S : Nat}

def passes (step : Step S) (init : State S) (input : List Row) : Nat → State S
  | 0 => init
  | p+1 => input.foldl (step p) (passes step init input p)

/- Return the last state and the transcript in reverse chronological order.
Each player uses just one view and the incoming state. -/
def protocol (step : Step S) (init : State S) (cs : List Column) (pad : Nat) :
    Nat → State S × List (State S)
  | 0 => (init,[])
  | p+1 =>
    let prev := protocol step init cs pad p
    let u := (rows cs pad 0).foldl (step p) prev.1
    let v := (rows cs pad 1).foldl (step p) u
    let w := (rows cs pad 2).foldl (step p) v
    (w,w::v::u::prev.2)

theorem simulation (step : Step S) (init : State S) (cs : List Column) (pad p : Nat) :
    (protocol step init cs pad p).1 = passes step init (stream cs pad) p ∧
    (protocol step init cs pad p).2.length = 3*p := by
  induction p with
  | zero => exact ⟨rfl,rfl⟩
  | succ p ih =>
    simp only [protocol,passes,stream,List.foldl_append,List.length_cons] at ih ⊢
    rw [ih.1,ih.2]
    exact ⟨rfl,by omega⟩

#print axioms complete
#print axioms listed
#print axioms simulation
end StreamGraph

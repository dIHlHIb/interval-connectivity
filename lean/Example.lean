import Parity

namespace StreamGraph

/- Nonvacuity of the finite-coin lower bound. A deterministic two-bit
machine reads one designated row per pass. Three passes test a single
column. The public pass number identifies the required block. -/
def storeBits (a b : Bool) : State 2 :=
  if a then (if b then 3 else 2) else (if b then 1 else 0)
def high (s : State 2) := decide (2 ≤ s.val)
def low (s : State 2) := decide (s.val%2 = 1)
def firstBit (s : State 2) (x : Bool) := storeBits (high s) x
def nextBit (s : State 2) (x : Bool) := storeBits (high s) (low s && x)
def lastBit (s : State 2) (x : Bool) := storeBits (high s != (low s && x)) false

/- The edge from a_i to b_i occurs exactly when x_i is true. -/
def readRow (u : Nat) (update : State 2 → Bool → State 2) (s : State 2) (r : Row) :=
  if r.1 = u then update s (r.2.contains (u+1)) else s

theorem skip {u : Nat} {l : List Row} (no : u ∉ l.map Prod.fst)
    (f : State 2 → Bool → State 2) (s : State 2) :
    l.foldl (readRow u f) s = s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at no
    rw [List.foldl_cons,readRow,if_neg (Ne.symm no.1)]
    exact ih no.2

theorem oneRow {l : List Row} {u : Nat} {ns : List Nat}
    (unique : (l.map Prod.fst).Nodup) (seen : (u,ns) ∈ l)
    (f : State 2 → Bool → State 2) (s : State 2) :
    l.foldl (readRow u f) s = f s (ns.contains (u+1)) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp seen with eq|tail
    · subst a
      rw [List.foldl_cons,readRow,if_pos rfl,skip unique.1]
    · have ne : a.1 ≠ u := by
        intro e
        exact unique.1 (List.mem_map.mpr ⟨_,tail,e.symm⟩)
      rw [List.foldl_cons,readRow,if_neg ne]
      exact ih unique.2 tail

theorem probe {cs : List Column} {pad u : Nat} (inside : u+1 < size cs pad)
    (f : State 2 → Bool → State 2) (s : State 2) :
    (stream cs pad).foldl (readRow u f) s = f s (edge cs u (u+1)) := by
  have full := complete cs pad
  have keys := full.map Prod.fst
  simp [List.map_map,Function.comp_def] at keys
  have unique : ((stream cs pad).map Prod.fst).Nodup := keys.nodup_iff.mpr List.nodup_range
  have seen : (u,neighbors cs pad u) ∈ stream cs pad :=
    full.mem_iff.mpr (List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩)
  rw [oneRow unique seen]
  have eq : (neighbors cs pad u).contains (u+1) = edge cs u (u+1) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,listed]
    simp [inside]
  rw [eq]

theorem bitEdges {j : Nat} {cs : List Column} {x : Column} (hx : cs[j]? = some x) :
    edge cs (15*j+2) (15*j+3) = x.1 ∧
    edge cs (15*j+7) (15*j+8) = x.2.1 ∧
    edge cs (15*j+12) (15*j+13) = x.2.2 := by
  induction j generalizing cs with
  | zero =>
    cases cs with
    | nil => contradiction
    | cons y ys =>
      simp at hx
      subst y
      obtain ⟨a,b,c⟩ := x
      cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    cases cs with
    | nil => simp at hx
    | cons y ys =>
      rw [List.getElem?_cons_succ] at hx
      have red (i k : Nat) :
          edge (y::ys) (15*(j+1)+i) (15*(j+1)+k) = edge ys (15*j+i) (15*j+k) := by
        rw [edge,if_neg (by omega),if_neg (by omega)]
        rw [show 15*(j+1)+i-15 = 15*j+i by omega,show 15*(j+1)+k-15 = 15*j+k by omega]
      rw [red,red,red]
      exact ih hx

def scan : Step 2 := fun p =>
  if p%3 = 0 then readRow (15*(p/3)+2) firstBit
  else if p%3 = 1 then readRow (15*(p/3)+7) nextBit
  else readRow (15*(p/3)+12) lastBit

theorem round (cs : List Column) (pad j : Nat) (hj : j < cs.length)
    (x : Column) (hx : cs[j]? = some x) (a : Bool) :
    let l := stream cs pad
    l.foldl (scan (3*j+2)) (l.foldl (scan (3*j+1)) (l.foldl (scan (3*j)) (storeBits a false))) =
    storeBits (a != (x.1 && x.2.1 && x.2.2)) false := by
  have bound : 15*j+13 < size cs pad := by unfold size; omega
  obtain ⟨e,f,g⟩ := bitEdges hx
  have s₀ : scan (3*j) = readRow (15*j+2) firstBit := by
    rw [scan,if_pos (by omega),show 3*j/3 = j by omega]
  have s₁ : scan (3*j+1) = readRow (15*j+7) nextBit := by
    rw [scan,if_neg (by omega),if_pos (by omega),show (3*j+1)/3 = j by omega]
  have s₂ : scan (3*j+2) = readRow (15*j+12) lastBit := by
    rw [scan,if_neg (by omega),if_neg (by omega),show (3*j+2)/3 = j by omega]
  dsimp only
  rw [s₀,s₁,s₂,probe (by omega),probe (by omega),probe (by omega),e,f,g]
  obtain ⟨u,v,w⟩ := x
  cases a <;> cases u <;> cases v <;> cases w <;> rfl

theorem prefixStep {cs : List Column} {j : Nat} (hj : j < cs.length) :
    ∃ x, cs[j]? = some x ∧ triangles (cs.take (j+1)) = triangles (cs.take j)+hit x := by
  induction j generalizing cs with
  | zero => cases cs <;> simp [triangles] at *
  | succ j ih =>
    cases cs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨x,hx,eq⟩ := ih (cs := ys) (by simp at hj; omega)
      exact ⟨x,by simpa using hx,by simp only [List.take_succ_cons,triangles,eq,Nat.add_assoc]⟩

theorem counted (cs : List Column) (pad j : Nat) (hj : j ≤ cs.length) :
    passes scan (storeBits true false) (stream cs pad) (3*j) =
      storeBits (decide (triangles (cs.take j)%2 = 0)) false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨x,hx,eq⟩ := prefixStep hj
    rw [Nat.mul_succ,passes,passes,passes,ih (by omega),round cs pad j hj x hx,eq]
    congr 1
    apply Bool.eq_iff_iff.mpr
    unfold hit
    by_cases a : (x.1 && x.2.1 && x.2.2) = true
    · rw [a]; simp; omega
    · rw [Bool.eq_false_iff.mpr a]; simp

def exampleRun : Run 2 := ⟨scan,storeBits true false,high⟩

theorem solverExample (m pad : Nat) : ParitySolver [exampleRun] m pad (3*m) := by
  refine ⟨by simp,?_⟩
  intro cs len
  subst m
  have eq := counted cs pad cs.length (Nat.le_refl _)
  rw [List.take_length] at eq
  have read (b : Bool) : high (storeBits b false) = b := by cases b <;> rfl
  have out : (decide (triangles cs%2 = 0)) = decide ((triangles cs+1)%2 = 1) := by
    apply Bool.eq_iff_iff.mpr; simp; omega
  simp [errorThird,answers,exampleRun,eq,read,out]

example : 1440 ≤ 2160*288*2 :=
  parityLower (n := 1440) (p := 288) (S := 2) (by decide) (solverExample 96 0)

#print axioms solverExample
end StreamGraph

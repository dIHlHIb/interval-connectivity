import Shuffle

namespace Encoding
open StreamGraph Discrepancy

theorem join (l r : List Column) : triangles (l++r) = triangles l + triangles r := by
  induction l <;> simp_all [triangles,Nat.add_assoc]

theorem respects {l r : List Column} (p : l.Perm r) : triangles l = triangles r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [triangles,ih]
  | swap => simp only [triangles]; omega
  | trans _ _ i j => exact i.trans j

abbrev Wire := (Bits → Bool) × (Bits → Bool) × (Bits → Bool)
abbrev Net := List Wire
def read (x y z : Bits) (w : Wire) : Column := (w.1 x, w.2.1 y, w.2.2 z)
def plain (c : Column) : Wire := (fun _ => c.1, fun _ => c.2.1, fun _ => c.2.2)

def core : Bool → List Column
  | false => [(false,false,false),(false,true,true),(true,false,true),(true,true,false)]
  | true => [(true,true,true),(true,false,false),(false,true,false),(false,false,true)]

def Codes (l : List Column) (f : Game) :=
  ∃ ws : Net, ∀ x y z, (ws.map (read x y z)).Perm (core (f x y z) ++ l)

def cut (c : Column) (v : Column) : Column :=
  (c.1 && v.1,c.2.1 && v.2.1,c.2.2 && v.2.2)

def gate (g : Wire) (w : Wire) : Wire :=
  (fun x => g.1 x && w.1 x,fun y => g.2.1 y && w.2.1 y,fun z => g.2.2 z && w.2.2 z)

def waste (c : Column) (l : List Column) := (core false ++ l).map (cut c)
def on : Column := (true,true,true)

theorem noHit (c : Column) (h : c ≠ on) (l : List Column) :
    triangles (waste c l) = 0 := by
  have aux (v : Column) : hit (cut c v) = 0 := by
    rcases c with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp_all [hit,cut,on]
  unfold waste
  generalize core false ++ l = u
  induction u <;> simp_all only [List.map_cons,List.map_nil,triangles,aux,Nat.zero_add]

theorem inert (c : Column) (h : c ≠ on) (b : Bool) :
    ((core b).map (cut c)).Perm ((core false).map (cut c)) := by
  apply List.perm_iff_count.mpr
  intro a; rcases a with ⟨r,s,t⟩; revert b r s t
  rcases c with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> first | exact absurd rfl h | decide

theorem closed (c : Column) (h : c ≠ on) (b : Bool) (l : List Column) :
    ((core b ++ l).map (cut c)).Perm (waste c l) := by
  rw [waste,List.map_append,List.map_append]
  exact (inert c h b).append_right _

theorem opened (l : List Column) : l.map (cut on) = l := by
  have u : cut on = id := by funext v; simp [cut,on]
  rw [u,List.map_id]

def next (c : Column) (l : List Column) := l ++ waste c l

theorem switch {l : List Column} (c : Column) (hc : c ≠ on) (t : Game)
    (u v : Wire) (hu : ∀ x y z, read x y z u = if t x y z then c else on)
    (hv : ∀ x y z, read x y z v = if t x y z then on else c)
    (f : Bool → Game) (h : ∀ b, Codes l (f b)) :
    Codes (next c l) (fun x y z => f (t x y z) x y z) := by
  obtain ⟨a,ha⟩ := h false
  obtain ⟨b,hb⟩ := h true
  refine ⟨a.map (gate u) ++ b.map (gate v),?_⟩
  intro x y z
  have eq (g : Wire) (s : Net) :
      (s.map (gate g)).map (read x y z) = (s.map (read x y z)).map (cut (read x y z g)) := by
    simp only [List.map_map]; rfl
  rw [List.map_append,eq,eq]
  apply (((ha x y z).map _).append ((hb x y z).map _)).trans
  rw [hu,hv,next,← List.append_assoc]
  dsimp only
  cases t x y z
  · simp only [Bool.false_eq_true,if_false,opened]
    exact List.Perm.append_left _ (closed c hc _ _)
  · simp only [if_true,opened]
    exact List.perm_append_comm.trans (List.Perm.append_left _ (closed c hc _ _))

def cx : Column := (false,true,true)
def cy : Column := (true,false,true)
def cz : Column := (true,true,false)

def more (l : List Column) := next cx (next cy (next cz l))

theorem clean {l : List Column} (h : triangles l = 0) : triangles (more l) = 0 := by
  simp only [more,next,join,noHit cx (by decide),noHit cy (by decide),
    noHit cz (by decide),h,Nat.add_zero]

def head (x : Bits) := x.headD false

theorem select {l : List Column} (f : Bool → Bool → Bool → Game)
    (h : ∀ i j k, Codes l (f i j k)) :
    Codes (more l) (fun x y z => f (head x) (head y) (head z) x y z) := by
  apply switch cx (by decide) (fun x _ _ => head x)
    (fun x => !(head x),fun _ => true,fun _ => true) (head,fun _ => true,fun _ => true)
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz])
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz])
    (fun i x y z => f i (head y) (head z) x y z)
  intro i
  apply switch cy (by decide) (fun _ y _ => head y)
    (fun _ => true,fun y => !(head y),fun _ => true) (fun _ => true,head,fun _ => true)
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz])
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz])
    (fun j x y z => f i j (head z) x y z)
  intro j
  exact switch cz (by decide) (fun _ _ z => head z)
    (fun _ => true,fun _ => true,fun z => !(head z)) (fun _ => true,fun _ => true,head)
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz])
    (by intro x y z; simp only [read]; split <;> rename_i e <;> simp [Bool.eq_false_iff.mpr, e,on,cx,cy,cz]) (f i j) (h i j)

def pull (g : Bits → Bits) (w : Wire) : Wire := (w.1 ∘ g,w.2.1 ∘ g,w.2.2 ∘ g)

theorem changeInput {l : List Column} {f : Game} (g : Bits → Bits) (h : Codes l f) :
    Codes l (fun x y z => f (g x) (g y) (g z)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.map (pull g),?_⟩
  intro x y z
  rw [List.map_map]
  exact ha _ _ _

def bit : Nat → Bool → Game
  | 0,b,_,_,_ => b
  | n+1,b,x,y,z => bit n (b ^^ (head x && head y && head z)) x.tail y.tail z.tail

theorem generate (n : Nat) :
    ∃ l : List Column, triangles l = 0 ∧ ∀ b, Codes l (bit n b) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,fun b => ⟨(core b).map plain,?_⟩⟩
    intro x y z
    cases b <;> exact .refl _
  | succ n ih =>
    obtain ⟨l,h,p⟩ := ih
    refine ⟨more l,clean h,?_⟩
    intro b
    exact select (fun i j k x y z => bit n (b ^^ (i && j && k)) x.tail y.tail z.tail)
      (fun i j k => changeInput List.tail (p _))


import Std

namespace StreamGraph

abbrev Column := Bool × Bool × Bool

def view (i : Nat) (x : Column) : Bool × Bool :=
  if i = 0 then (x.1,x.2.1) else if i = 1 then (x.2.1,x.2.2) else (x.2.2,x.1)

def hit (x : Column) : Nat := if x.1 && x.2.1 && x.2.2 then 1 else 0
def span (x : Column) := 15 - 3 * hit x

/- Public labels 5i,...,5i+4 are L_i, R_i, a_i, b_i, v_(i+1).
The extra entries of L and R are the two internal bridges. -/
def localRow (a : Nat) (bits : Bool × Bool) : List Nat :=
  let i := a / 5
  let l := 5*i
  let prev := 5*((i+2)%3)
  let next := 5*((i+1)%3)
  let (x,y) := bits
  match a % 5 with
  | 0 => [if y then l+2 else l+3] ++ (if i = 0 then [] else [l-4])
  | 1 => [if y then l+3 else l+2] ++ (if i = 2 then [] else [l+5])
  | 2 => [if y then l else l+1, if x then l+3 else prev+4]
  | 3 => [if y then l+1 else l, if x then l+2 else l+4]
  | _ => [if x then prev+4 else l+3, if y then next+4 else next+2]

def inside (x : Column) (a b : Nat) := (localRow a (view (a/5) x)).contains b

/- Canonical disjoint union. Component 0 is the path, and components
1,...,t are triangles. The second coordinate is zero-based. -/
abbrev Place := Nat × Nat
abbrev Valid (p t : Nat) (z : Place) : Prop :=
  (z.1 = 0 ∧ z.2 < p) ∨ (0 < z.1 ∧ z.1 ≤ t ∧ z.2 < 3)

abbrev Link (u v : Place) : Prop :=
  u.1 = v.1 ∧ ((u.1 = 0 ∧ (u.2+1 = v.2 ∨ v.2+1 = u.2)) ∨ (0 < u.1 ∧ u.2 ≠ v.2))

/- Certificate table. Entries are positions of labels, with triangle
positions after the path. No edge is defined from this table. -/
def ranks : Column → List Nat
  | (false, false, false) => [0, 9, 8, 1, 2, 10, 4, 3, 11, 12, 5, 14, 13, 6, 7]
  | (false, false, true) => [0, 5, 6, 1, 2, 4, 10, 3, 9, 8, 11, 14, 13, 12, 7]
  | (false, true, false) => [0, 9, 1, 10, 11, 8, 5, 6, 7, 12, 4, 14, 13, 3, 2]
  | (false, true, true) => [0, 6, 1, 5, 4, 7, 10, 8, 9, 3, 11, 14, 13, 12, 2]
  | (true, false, false) => [0, 3, 2, 1, 11, 4, 9, 10, 5, 6, 8, 14, 7, 13, 12]
  | (true, false, true) => [0, 3, 2, 1, 6, 4, 10, 5, 9, 8, 11, 14, 12, 13, 7]
  | (true, true, false) => [0, 3, 1, 2, 11, 4, 7, 6, 5, 10, 8, 14, 9, 13, 12]
  | (true, true, true) => [0, 3, 1, 2, 12, 4, 7, 5, 6, 13, 8, 11, 9, 10, 14]

def position (x : Column) (a : Nat) : Place :=
  let i := (ranks x)[a]?.getD 0
  if i < span x then (0,i) else (1,i - span x)

abbrev ColumnOK (x : Column) : Prop :=
  12 ≤ span x ∧ span x + 3*hit x = 15 ∧ hit x ≤ 1 ∧
  position x 0 = (0,0) ∧ position x 11 = (0, span x - 1) ∧
  (∀ a ∈ List.range 15, Valid (span x) (hit x) (position x a) ∧
    ∀ b ∈ List.range 15,
      (position x a = position x b → a = b) ∧
      (inside x a b = true ↔ Link (position x a) (position x b))) ∧
  ∀ c ∈ List.range 2, ∀ i ∈ List.range 15,
    Valid (span x) (hit x) (c,i) → ∃ a ∈ List.range 15, position x a = (c,i)

set_option maxHeartbeats 2000000 in
theorem columnOK (x : Column) : ColumnOK x := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> decide +kernel

def size (cs : List Column) (pad : Nat) := 15*cs.length + pad
def path : List Column → Nat → Nat
  | [], pad => pad
  | x::xs, pad => span x + path xs pad

def triangles : List Column → Nat
  | [] => 0
  | x::xs => hit x + triangles xs

def last : List Column → Nat → Nat
  | [], pad => pad-1
  | _::xs, pad => if size xs pad = 0 then 11 else 15 + last xs pad

/- Edge tests are restricted to labels below size. In the two mixed
cases the only edge is R₂ to the next L₀ or the first padding label. -/
def edge : List Column → Nat → Nat → Bool
  | [], a, b => a+1 == b || b+1 == a
  | x::xs, a, b =>
    if a < 15 then
      if b < 15 then inside x a b else a == 11 && b == 15
    else if b < 15 then b == 11 && a == 15 else edge xs (a-15) (b-15)

def shift (p t : Nat) (z : Place) : Place :=
  if z.1 = 0 then (0,p + z.2) else (t + z.1,z.2)

def place : List Column → Nat → Place
  | [], a => (0,a)
  | x::xs, a => if a < 15 then position x a
    else shift (span x) (hit x) (place xs (a-15))

theorem size_cons (x : Column) (xs : List Column) (pad : Nat) :
    size (x::xs) pad = 15 + size xs pad := by simp [size]; omega

theorem lengths (cs : List Column) (pad : Nat) :
    path cs pad + 3*triangles cs = size cs pad ∧
    (0 < size cs pad → 0 < path cs pad) ∧ (cs ≠ [] → 12 ≤ path cs pad) := by
  induction cs with
  | nil => simp [size,path,triangles]
  | cons x xs ih =>
    have ⟨lo,eqn,_⟩ := columnOK x
    rw [size_cons,path,triangles]
    omega

theorem first (cs : List Column) : place cs 0 = (0,0) := by
  cases cs with
  | nil => rfl
  | cons x xs => exact (columnOK x).2.2.2.1

theorem valid {cs : List Column} {pad a : Nat} (h : a < size cs pad) :
    Valid (path cs pad) (triangles cs) (place cs a) := by
  induction cs generalizing a with
  | nil => simpa [place,path,Valid,size] using h
  | cons x xs ih =>
    rw [size_cons] at h
    rw [place,path,triangles]
    split
    · rename_i ha
      have v := ((columnOK x).2.2.2.2.2.1 a (List.mem_range.mpr ha)).1
      unfold Valid at *
      omega
    · have v := ih (a := a-15) (by omega)
      by_cases e : (place xs (a-15)).1 = 0 <;> simp [Valid,shift,e] at v ⊢ <;> omega

theorem onto {cs : List Column} {pad : Nat} {z : Place}
    (h : Valid (path cs pad) (triangles cs) z) :
    ∃ a, a < size cs pad ∧ place cs a = z := by
  obtain ⟨j,i⟩ := z
  induction cs generalizing i j with
  | nil =>
    simp [Valid,path,triangles] at h
    exact ⟨i,by simp [size]; omega,by simp [place]; omega⟩
  | cons x xs ih =>
    rw [size_cons]
    rw [path,triangles] at h
    obtain ⟨_,eqn,small,_,_,_,cover⟩ := columnOK x
    by_cases here : Valid (span x) (hit x) (j,i)
    · simp only [Valid] at here
      obtain ⟨a,ha,ea⟩ := cover j (List.mem_range.mpr (by omega)) i
        (List.mem_range.mpr (by omega)) here
      rw [List.mem_range] at ha
      exact ⟨a,by omega,by rw [place,if_pos ha,ea]⟩
    · simp only [Valid] at here h
      by_cases hj : j = 0
      · obtain ⟨a,ha,ea⟩ := ih (j := 0) (i := i - span x) (by simp [Valid]; omega)
        refine ⟨15+a,by omega,?_⟩
        rw [place, if_neg (by omega), Nat.add_sub_cancel_left, ea]
        simp [shift,hj]; omega
      · obtain ⟨a,ha,ea⟩ := ih (j := j - hit x) (i := i) (by simp only [Valid]; omega)
        refine ⟨15+a,by omega,?_⟩
        rw [place, if_neg (by omega), Nat.add_sub_cancel_left, ea]
        simp [shift,show j - hit x ≠ 0 by omega]; omega


theorem shifted {p t : Nat} {u v : Place} :
    (shift p t u = shift p t v ↔ u = v) ∧ (Link (shift p t u) (shift p t v) ↔ Link u v) := by
  obtain ⟨j,i⟩ := u
  obtain ⟨l,k⟩ := v
  by_cases hj : j = 0 <;> by_cases hl : l = 0 <;>
    simp [shift,Link,hj,hl] <;> omega

theorem separate {p t : Nat} {u v : Place} (h : Valid p t u) :
    u ≠ shift p t v ∧ (Link u (shift p t v) ↔ u = (0,p-1) ∧ v = (0,0)) := by
  obtain ⟨j,i⟩ := u
  obtain ⟨l,k⟩ := v
  by_cases hl : l = 0 <;> simp [Valid,shift,Link,hl] at h ⊢ <;> omega

theorem injective {cs : List Column} {pad a b : Nat} (ha : a < size cs pad)
    (hb : b < size cs pad) (eq : place cs a = place cs b) : a = b := by
  induction cs generalizing a b with
  | nil => simpa [place] using eq
  | cons x xs ih =>
    rw [size_cons] at ha hb
    have ver := (columnOK x).2.2.2.2.2.1
    rw [place,place] at eq
    split at eq <;> split at eq
    · exact ((ver a (List.mem_range.mpr (by omega))).2 b (List.mem_range.mpr (by omega))).1 eq
    · exact False.elim ((separate (ver a (List.mem_range.mpr (by omega))).1).1 eq)
    · exact False.elim ((separate (ver b (List.mem_range.mpr (by omega))).1).1 eq.symm)
    · have := ih (a := a-15) (b := b-15) (by omega) (by omega) (shifted.1.mp eq)
      omega

theorem endpoint {cs : List Column} {pad : Nat} (h : 0 < size cs pad) :
    last cs pad < size cs pad ∧ place cs (last cs pad) = (0,path cs pad-1) := by
  induction cs with
  | nil => simp [size] at h; simp [last,path,place,size]; omega
  | cons x xs ih =>
    obtain ⟨lo,_,_,_,endpt,_⟩ := columnOK x
    rw [last,size_cons,path]
    split
    · have := (lengths xs pad).1
      rw [place, if_pos (by decide), endpt]
      simp; omega
    · obtain ⟨lt,eq⟩ := ih (by omega)
      have pos := (lengths xs pad).2.1 (by omega)
      rw [place,if_neg (by omega),Nat.add_sub_cancel_left,eq]
      simp [shift]; omega

theorem bridge {x : Column} {xs : List Column} {pad a b : Nat}
    (ha : a < 15) (lo : 15 ≤ b) (hb : b < 15 + size xs pad) :
    Link (position x a) (shift (span x) (hit x) (place xs (b-15))) ↔ a = 11 ∧ b = 15 := by
  obtain ⟨_,_,_,_,en,ver,_⟩ := columnOK x
  have row := ver a (List.mem_range.mpr ha)
  rw [(separate row.1).2, ← en, ← first xs]
  constructor
  · rintro ⟨ea,eb⟩
    have : b - 15 = 0 := injective (pad := pad) (by omega) (by omega) eb
    exact ⟨(row.2 11 (by decide)).1 ea,by omega⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem symmetric (u v : Place) : Link u v ↔ Link v u := by
  unfold Link
  omega

theorem exactEdges {cs : List Column} {pad a b : Nat}
    (ha : a < size cs pad) (hb : b < size cs pad) :
    edge cs a b = true ↔ Link (place cs a) (place cs b) := by
  induction cs generalizing a b with
  | nil => simp [edge,place,Link]
  | cons x xs ih =>
    rw [size_cons] at ha hb
    rw [edge,place,place]
    by_cases la : a < 15 <;> by_cases lb : b < 15 <;>
      simp only [la,lb,if_true,if_false,Bool.and_eq_true,beq_iff_eq]
    · exact (((columnOK x).2.2.2.2.2.1 a (List.mem_range.mpr la)).2 b (List.mem_range.mpr lb)).2
    · exact (bridge la (by omega) hb).symm
    · rw [symmetric]
      exact (bridge lb (by omega) ha).symm
    · rw [shifted.2]
      exact ih (by omega) (by omega)

#print axioms columnOK
#print axioms onto
#print axioms injective
#print axioms endpoint
#print axioms exactEdges
end StreamGraph

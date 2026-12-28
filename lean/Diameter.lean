import Std

namespace Diameter

/- Zero-based labels. A flag at i adds the edge from i to i+2.
   All edges between successive labels are present. -/
abbrev Flags := Nat → Bool
def forward (f : Flags) (i j : Nat) : Bool :=
  j == i+1 || (j == i+2 && f i)
def edge (n : Nat) (f : Flags) (i j : Nat) : Bool :=
  i < n && j < n && (forward f i j || forward f j i)

inductive Walk (n : Nat) (f : Flags) : Nat → Nat → Nat → Prop where
  | stop {i} (hi : i < n) : Walk n f i i 0
  | step {i j k d} (e : edge n f i j) (w : Walk n f j k d) : Walk n f i k (d+1)

/-- The maximum of the shortest walk lengths. The empty graph has value zero. -/
def HasDiameter (n : Nat) (f : Flags) (d : Nat) : Prop :=
  (∀ i j, i < n → j < n → ∃ t, t ≤ d ∧ Walk n f i j t) ∧
  (n = 0 ∧ d = 0 ∨ ∃ i j, i < n ∧ j < n ∧ ∀ t, Walk n f i j t → d ≤ t)

variable {n i j k d : Nat} {f : Flags}

theorem edgeFlip (e : edge n f i j) : edge n f j i := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at *
  exact ⟨⟨e.1.2,e.1.1⟩,e.2.symm⟩

theorem Walk.snoc (w : Walk n f i j d) (e : edge n f j k) : Walk n f i k (d+1) := by
  induction w with
  | stop => exact .step e (.stop (by simp [edge] at e; exact e.1.2))
  | step a _ ih => exact .step a (ih e)

theorem Walk.reverse (w : Walk n f i j d) : Walk n f j i d := by
  induction w with
  | stop h => exact .stop h
  | step e _ ih => exact ih.snoc (edgeFlip e)

/- h counts vertices remaining, including the current vertex. The virtual
   label n has height zero. Taking the longest available step drops one. -/
def Local (n : Nat) (f : Flags) (h : Nat → Nat) (i : Nat) : Prop :=
  h (i+1) ≤ h i ∧ h i = (if f i then h (i+2) else h (i+1)) + 1 ∧
    (f i → i+2 < n)

def Valid (n : Nat) (f : Flags) (h : Nat → Nat) : Prop :=
  h n = 0 ∧ ∀ i, i < n → Local n f h i

variable {h : Nat → Nat}

theorem descending (v : Valid n f h) (le : i ≤ j) (hj : j ≤ n) : h j ≤ h i := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans (v.2 k (by omega)).1 (ih (by omega))

theorem oneStep (v : Valid n f h) (hi : i < n) (e : forward f i j) :
    h j ≤ h i ∧ h i ≤ h j + 1 := by
  obtain ⟨mono,eq,room⟩ := v.2 i hi
  simp only [forward,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  cases b : f i
  · simp [b] at e eq
    subst j
    omega
  · have next : h (i+2) ≤ h (i+1) := (v.2 (i+1) (by have := room b; omega)).1
    simp [b] at e eq
    rcases e with rfl | rfl <;> omega

theorem walkLower (v : Valid n f h) (w : Walk n f i j d) : h i ≤ h j + d := by
  induction w with
  | stop => omega
  | step e _ ih =>
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at e
    rcases e with ⟨⟨a,b⟩,c|c⟩
    · have := oneStep v a c; omega
    · have := oneStep v b c; omega

theorem walkUpper (v : Valid n f h) (le : i ≤ j) (hj : j < n)
    (budget : h i ≤ d+1) : ∃ t, t ≤ d ∧ Walk n f i j t := by
  have pos (a) (ha : a < n) : 1 ≤ h a := by have := (v.2 a ha).2.1; omega
  induction d generalizing i with
  | zero =>
    by_cases eq : i = j
    · subst i; exact ⟨0, Nat.le_refl _, .stop hj⟩
    obtain ⟨_,jump,room⟩ := v.2 i (by omega)
    cases b : f i <;> simp only [b,Bool.false_eq_true,↓reduceIte] at jump
    · have := pos (i+1) (by omega); omega
    · have := pos (i+2) (room b); omega
  | succ d ih =>
    by_cases eq : i = j
    · subst i; exact ⟨0,Nat.zero_le _,.stop hj⟩
    have hi : i < n := by omega
    have first : edge n f i (i+1) := by simp [edge,forward,hi,show i+1<n by omega]
    by_cases adj : j = i+1
    · subst j; exact ⟨1,by omega,.step first (.stop hj)⟩
    have jump := (v.2 i hi).2.1
    cases b : f i <;> simp only [b,Bool.false_eq_true,↓reduceIte] at jump
    · obtain ⟨t,ht,w⟩ := ih (i := i+1) (by omega) (by omega)
      exact ⟨t+1,by omega,.step first w⟩
    · obtain ⟨t,ht,w⟩ := ih (i := i+2) (by omega) (by omega)
      have e : edge n f i (i+2) := by simp [edge,forward,hi,b,show i+2<n by omega]
      exact ⟨t+1,by omega,.step e w⟩

theorem diameterOfValid (v : Valid n f h) : HasDiameter n f (h 0 - 1) := by
  constructor
  · intro i j hi hj
    rcases Nat.le_total i j with le | le
    · exact walkUpper v le hj (by have := descending v (Nat.zero_le i) (by omega); omega)
    · obtain ⟨t,ht,w⟩ := walkUpper (d := h 0 - 1) v le hi
        (by have := descending v (Nat.zero_le j) (by omega); omega)
      exact ⟨t,ht,w.reverse⟩
  · by_cases hn : n = 0
    · left; subst n; simp [v.1]
    right
    refine ⟨0,n-1,by omega,by omega,?_⟩
    intro t w
    have bound := walkLower v w
    obtain ⟨_,last,room⟩ := v.2 (n-1) (by omega)
    rw [if_neg (by intro b; have := room b; omega),show n-1+1=n by omega,v.1] at last
    omega

/- A block is added to the left of the graph already built. -/
def block (u v : Bool) (f : Flags) : Flags
  | 0 => !u
  | 1 => !v
  | 2 => false
  | 3 => false
  | i+4 => f i

def heights (u v : Bool) (h : Nat → Nat) : Nat → Nat
  | 0 => (if u && v then 4 else 3) + h 0
  | 1 => (if v then 3 else 2) + h 0
  | 2 => 2 + h 0
  | 3 => 1 + h 0
  | i+4 => h i

theorem addBlock (u v : Bool) (ok : Valid n f h) :
    Valid (n+4) (block u v f) (heights u v h) := by
  refine ⟨ok.1,?_⟩
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 =>
    cases u <;> cases v <;> simp [Local,block,heights] <;> omega
  | i+4 =>
    obtain ⟨a,b,c⟩ := ok.2 i (by omega)
    exact ⟨a,b,fun e => Nat.add_lt_add_right (c e) 4⟩

def hits : Nat → List Bool → List Bool → Nat
  | 0,_,_ => 0
  | m+1,x,y => (if x.headD false && y.headD false then 1 else 0) + hits m x.tail y.tail

def flags : Nat → List Bool → List Bool → Flags
  | 0,_,_ => fun _ => false
  | m+1,x,y =>
    let a := x.headD false
    let b := y.headD false
    block a b (block (!a) false (block false (!b) (flags m x.tail y.tail)))

theorem certificate (m r : Nat) (x y : List Bool) :
    ∃ h, Valid (12*m+r) (flags m x y) h ∧ h 0 = 9*m+r+hits m x y := by
  induction m generalizing x y with
  | zero =>
    refine ⟨fun i => r-i,?_⟩
    simp [Valid,Local,flags,hits]
    intros; omega
  | succ m ih =>
    obtain ⟨h,ok,start⟩ := ih x.tail y.tail
    let a := x.headD false
    let b := y.headD false
    rw [show 12*(m+1)+r = 12*m+r+4+4+4 by omega]
    refine ⟨_,addBlock a b (addBlock (!a) false (addBlock false (!b) ok)),?_⟩
    simp only [heights,hits,a,b,start]
    simp only [Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    split <;> omega

theorem formula (m r : Nat) (x y : List Bool) :
    HasDiameter (12*m+r) (flags m x y) (9*m+r+hits m x y-1) := by
  obtain ⟨h,ok,e⟩ := certificate m r x y
  rw [← e]; exact diameterOfValid ok

theorem unique {a b : Nat} (aD : HasDiameter n f a) (bD : HasDiameter n f b) : a = b := by
  have le {u v : Nat} (hu : HasDiameter n f u) (hv : HasDiameter n f v) : u ≤ v := by
    rcases hu.2 with ⟨_,rfl⟩|⟨i,j,hi,hj,lower⟩
    · omega
    obtain ⟨t,ht,w⟩ := hv.1 i j hi hj
    exact Nat.le_trans (lower t w) ht
  exact Nat.le_antisymm (le aD bD) (le bD aD)

theorem decides {m r : Nat} {x y : List Bool} (hd : HasDiameter (12*m+r) (flags m x y) d) :
    d - (9*m+r-1) = hits m x y ∧
    (9*m+r-1 < d ↔ 0 < hits m x y) ∧
    (d - (9*m+r-1)) % 2 = hits m x y % 2 := by
  have eq := unique hd (formula m r x y)
  cases m
  · simp [hits] at eq ⊢; omega
  · omega

#print axioms formula
#print axioms decides
end Diameter

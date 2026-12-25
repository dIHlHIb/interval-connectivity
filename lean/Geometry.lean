import Columns

namespace StreamGraph

/- A walk can only use public labels. -/
inductive Reach (cs : List Column) (pad : Nat) : Nat → Nat → Prop
  | refl {a} : a < size cs pad → Reach cs pad a a
  | step {a b} : a < size cs pad → b < size cs pad → edge cs a b = true → Reach cs pad a b
  | trans {a b c} : Reach cs pad a b → Reach cs pad b c → Reach cs pad a c

def Connected (cs : List Column) (pad : Nat) : Prop :=
  ∀ a b, a < size cs pad → b < size cs pad → Reach cs pad a b

/- A numbering of the equivalence classes, with no gaps or repetitions. -/
def ComponentCount (cs : List Column) (pad k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ a, a < size cs pad → f a < k) ∧
    (∀ i, i < k → ∃ a, a < size cs pad ∧ f a = i) ∧
    ∀ a b, a < size cs pad → b < size cs pad → (Reach cs pad a b ↔ f a = f b)

variable {cs : List Column} {pad a b : Nat}

theorem reverseWalk (w : Reach cs pad a b) : Reach cs pad b a := by
  induction w with
  | refl h => exact .refl h
  | step ha hb he =>
    exact .step hb ha ((exactEdges hb ha).mpr ((symmetric _ _).mp ((exactEdges ha hb).mp he)))
  | trans _ _ ih jh => exact .trans jh ih

theorem along {i : Nat} (ha : a < size cs pad) (eq : place cs a = (0,i)) :
    Reach cs pad 0 a := by
  induction i generalizing a with
  | zero =>
    have e := injective ha (show 0 < size cs pad by omega) (eq.trans (first cs).symm)
    subst a
    exact .refl ha
  | succ i ih =>
    have va := valid ha
    rw [eq] at va
    obtain ⟨b,hb,eb⟩ := onto (cs := cs) (pad := pad) (z := (0,i))
      (by simp [Valid] at va ⊢; omega)
    apply Reach.trans (ih hb eb)
    exact .step hb ha ((exactEdges hb ha).mpr (by simp [Link,eb,eq]))

theorem sameComponent (ha : a < size cs pad) (hb : b < size cs pad) :
    Reach cs pad a b ↔ (place cs a).1 = (place cs b).1 := by
  constructor
  · intro w
    clear ha hb
    induction w with
    | refl => rfl
    | step h k e => exact ((exactEdges h k).mp e).1
    | trans _ _ ih jh => exact ih.trans jh
  · intro same
    by_cases pathCase : (place cs a).1 = 0
    · have e : (place cs b).1 = 0 := same.symm.trans pathCase
      exact .trans (reverseWalk (along (i := (place cs a).2) ha (by rw [← pathCase])))
        (along (i := (place cs b).2) hb (by rw [← e]))
    · by_cases eq : (place cs a).2 = (place cs b).2
      · obtain rfl := injective ha hb (Prod.ext same eq)
        exact .refl ha
      · exact .step ha hb ((exactEdges ha hb).mpr ⟨same,.inr ⟨by omega,eq⟩⟩)

theorem components (pos : 0 < size cs pad) :
    ComponentCount cs pad (triangles cs + 1) := by
  refine ⟨fun a => (place cs a).1, ?_, ?_, fun _ _ h k => sameComponent h k⟩
  · intro a h
    have := valid h
    unfold Valid at this
    change (place cs a).1 < _
    omega
  · intro i hi
    have p := (lengths cs pad).2.1 pos
    obtain ⟨a,ha,e⟩ := onto (cs := cs) (pad := pad) (z := (i,0))
      (by simp only [Valid]; omega)
    exact ⟨a,ha,by simp [e]⟩

theorem connectedIff : Connected cs pad ↔ triangles cs = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨a,ha,eq⟩ := onto (cs := cs) (pad := pad) (z := (1,0)) (by simp [Valid]; omega)
    have zero : 0 < size cs pad := by omega
    have := (sameComponent zero ha).mp (h 0 a zero ha)
    simp [first,eq] at this
  · intro none a b ha hb
    apply (sameComponent ha hb).mpr
    have va := valid ha
    have vb := valid hb
    unfold Valid at va vb
    omega

/- Closed intervals [s/4,(s+4)/4]. The comparison uses integer
numerators, retaining ties at both ends. -/
def start (p : Nat) (u : Place) :=
  if u.1 = 0 then 3*u.2 else 3*p + 10*u.1 + u.2

def UnitModel (cs : List Column) (pad : Nat) : Prop :=
  ∃ s : Nat → Nat, ∀ a b, a < size cs pad → b < size cs pad →
    (edge cs a b = true ↔ a ≠ b ∧ s a ≤ s b + 4 ∧ s b ≤ s a + 4)

theorem overlap {p t : Nat} {u v : Place} (hu : Valid p t u) (hv : Valid p t v) :
    Link u v ↔ u ≠ v ∧ start p u ≤ start p v + 4 ∧ start p v ≤ start p u + 4 := by
  obtain ⟨j,i⟩ := u
  obtain ⟨l,k⟩ := v
  by_cases hj : j = 0 <;> by_cases hl : l = 0 <;>
    simp [Valid,Link,start,hj,hl] at hu hv ⊢ <;> omega

theorem intervals (cs : List Column) (pad : Nat) : UnitModel cs pad := by
  refine ⟨fun a => start (path cs pad) (place cs a), ?_⟩
  intro a b ha hb
  rw [exactEdges ha hb, overlap (valid ha) (valid hb)]
  have eq : place cs a = place cs b ↔ a = b :=
    ⟨injective ha hb, fun e => congrArg (place cs) e⟩
  simp only [ne_eq,eq]

#print axioms sameComponent
#print axioms components
#print axioms connectedIff
#print axioms intervals
end StreamGraph

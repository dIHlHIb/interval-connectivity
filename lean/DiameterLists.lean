import Diameter

namespace Diameter

abbrev Bits := List Bool
abbrev Row := Nat × List Nat

/-- Alice owns even core vertices. Bob also owns every padding vertex. -/
def alice (m i : Nat) := decide (i < 12*m ∧ i%2 = 0)

theorem flagLocal (m : Nat) (x y x' y' : Bits) (i : Nat)
    (a : i+2 < 12*m → i%2 = 0 → x = x')
    (b : i+2 < 12*m → i%2 = 1 → y = y') :
    flags m x y i = flags m x' y' i := by
  induction m generalizing i x y x' y' with
  | zero => rfl
  | succ m ih =>
    match i with
    | 0 | 4 =>
      have e := a (by omega) rfl
      subst x'; rfl
    | 1 | 9 =>
      have e := b (by omega) rfl
      subst y'; rfl
    | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 => rfl
    | i+12 =>
      exact ih _ _ _ _ i (fun h k => congrArg List.tail (a (by omega) (by omega)))
        (fun h k => congrArg List.tail (b (by omega) (by omega)))

theorem sameRow (m r : Nat) (x y x' y' : Bits) (i : Nat)
    (a : alice m i → x = x') (b : alice m i = false → y = y') :
    edge (12*m+r) (flags m x y) i = edge (12*m+r) (flags m x' y') i := by
  simp [alice] at a b
  have e := flagLocal m x y x' y' i (by intros; apply a <;> omega)
    (by intros; apply b; intros; omega)
  funext j
  by_cases t : i = j+2
  · have e' := flagLocal m x y x' y' j (by intros; apply a <;> omega)
      (by intros; apply b; intros; omega)
    simp only [edge,forward,e,e']
  · simp [edge,forward,show (i == j+2) = false by simp [t],e]

def labels (m r : Nat) (side : Bool) :=
  (List.range (12*m+r)).filter (if side then alice m else fun i => !alice m i)

def rows (m r : Nat) (x y : Bits) (side : Bool) : List Row :=
  let n := 12*m+r
  (labels m r side).map fun i => (i,(List.range n).filter (edge n (flags m x y) i))

def stream (m r : Nat) (x y : Bits) : List Row :=
  rows m r x y true ++ rows m r x y false

theorem splitStream (m r : Nat) (x y : Bits) :
    stream m r x y = rows m r x [] true ++ rows m r [] y false := by
  unfold stream rows
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp [labels] at hi
    rw [sameRow m r x y x [] i (fun _ => rfl) (by simp [hi.2])]
  · apply List.map_congr_left
    intro i hi
    simp [labels] at hi
    rw [sameRow m r x y [] y i (by simp [hi.2]) (fun _ => rfl)]

theorem completeLists (m r : Nat) (x y : Bits) :
    (stream m r x y).Perm
      ((List.range (12*m+r)).map fun i =>
        (i,(List.range (12*m+r)).filter (edge (12*m+r) (flags m x y) i))) := by
  unfold stream rows labels
  simp only [Bool.false_eq_true,↓reduceIte,← List.map_append]
  apply List.Perm.map
  exact List.filter_append_perm _ _

#print axioms splitStream
#print axioms completeLists
end Diameter

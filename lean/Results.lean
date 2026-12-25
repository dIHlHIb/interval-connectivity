import Geometry
import Batches

namespace StreamGraph

/- For a fixed public length n use exactly the quotient and remainder.
The two endpoint labels are independent of all the input strings. -/
theorem publicLast (cs : List Column) (pad : Nat) (h : cs ≠ []) :
    last cs pad = if pad = 0 then 15*cs.length-4 else size cs pad-1 := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs
      simp [last,size]
      split <;> omega
    · have len : 0 < xs.length := by cases xs <;> simp_all
      have nz : size xs pad ≠ 0 := by unfold size; omega
      rw [last,if_neg nz,ih e,size_cons,List.length_cons]
      unfold size
      split <;> omega

theorem reduction {cs : List Column} {n : Nat} (big : 15 ≤ n) (m : cs.length = n / 15) :
    size cs (n%15) = n ∧
    path cs (n%15) = n - 3 * triangles cs ∧ 12 ≤ path cs (n%15) ∧
    UnitModel cs (n%15) ∧ ComponentCount cs (n%15) (triangles cs + 1) ∧
    (Connected cs (n%15) ↔ triangles cs = 0) := by
  have ne : cs ≠ [] := by intro e; rw [e,List.length_nil] at m; omega
  have count : size cs (n%15) = n := by unfold size; omega
  obtain ⟨total,_,lower⟩ := lengths cs (n%15)
  exact ⟨count,by omega,lower ne,intervals _ _,components (by omega),connectedIff⟩

/- In a unique-intersection instance these are the only two cases. -/
theorem alternatives {cs : List Column} {n : Nat} (big : 15 ≤ n)
    (m : cs.length = n / 15) (unique : triangles cs ≤ 1) :
    (triangles cs = 0 ∧ path cs (n%15) = n ∧ Connected cs (n%15)) ∨
    (triangles cs = 1 ∧ path cs (n%15) = n-3 ∧ ¬Connected cs (n%15)) := by
  have h := (reduction big m).2.1
  rw [connectedIff]
  omega

theorem parity (cs : List Column) :
    (triangles cs + 1) % 2 = 1 - triangles cs % 2 := by omega

/- Cost of sending the state after each batch and then the answer. -/
theorem cost {S : Nat} (step : Step S) (init : State S) (cs : List Column) (pad p : Nat) :
    (protocol step init cs pad p).2.length * S + 1 = 3*p*S+1 := by
  rw [(simulation step init cs pad p).2]

/- Equality of the entire outcome list for any finite list of public
coin choices, including multiplicities. Each run may have its own
transitions, initial state and readout. -/
structure Run (S : Nat) where
  transition : Step S
  initial : State S
  readout : State S → Bool

def answers {S : Nat} (coins : List (Run S)) (input : List Row) (p : Nat) :=
  coins.map fun r => r.readout (passes r.transition r.initial input p)

def replies {S : Nat} (coins : List (Run S)) (cs : List Column) (pad p : Nat) :=
  coins.map fun r => r.readout (protocol r.transition r.initial cs pad p).1

theorem outcomes {S : Nat} (coins : List (Run S)) (cs : List Column) (pad p : Nat) :
    replies coins cs pad p = answers coins (stream cs pad) p := by
  apply List.map_congr_left
  intro r _
  rw [(simulation r.transition r.initial cs pad p).1]

def errorThird (xs : List Bool) (target : Bool) : Prop :=
  0 < xs.length ∧ 3 * (xs.filter (fun x => x != target)).length ≤ xs.length

theorem disjointness {S : Nat} (coins : List (Run S)) {cs : List Column} {pad p : Nat}
    {answer : Bool} (correct : answer = true ↔ Connected cs pad)
    (err : errorThird (answers coins (stream cs pad) p) answer) :
    errorThird (replies coins cs pad p) (decide (triangles cs = 0)) := by
  rw [outcomes]
  rw [connectedIff] at correct
  have e : answer = decide (triangles cs = 0) := Bool.eq_iff_iff.mpr (by simpa using correct)
  exact e ▸ err

theorem innerProduct {S : Nat} (coins : List (Run S)) {cs : List Column} {pad p : Nat}
    (err : errorThird (answers coins (stream cs pad) p) (decide ((triangles cs+1)%2 = 1))) :
    errorThird ((replies coins cs pad p).map Bool.not) (decide (triangles cs%2 = 1)) := by
  have flip : decide ((triangles cs+1)%2 = 1) = !(decide (triangles cs%2 = 1)) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [outcomes]
  rw [flip] at err
  have len (xs : List Bool) (b : Bool) :
      ((xs.map Bool.not).filter (fun x => x != b)).length =
        (xs.filter (fun x => x != !b)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> cases b <;> simp [List.filter] at ih ⊢ <;> omega
  unfold errorThird at *
  rw [List.length_map,len]
  exact err

/- Arithmetic transfer, conditional on the corresponding communication
lower bound in integer form. For p,S positive, 3pS+1 ≤ 4pS. -/
theorem transfer {A p S n r : Nat} (hn : 15 ≤ n) (hp : 0 < p) (hs : 0 < S)
    (comm : n/15 ≤ A * (3*p*S+1)^r) :
    n ≤ 30*A * (4*(p*S))^r := by
  have pos := Nat.mul_pos hp hs
  have le : 3*p*S+1 ≤ 4*(p*S) := by rw [Nat.mul_assoc]; omega
  have bound := Nat.le_trans comm (Nat.mul_le_mul_left A (Nat.pow_le_pow_left le r))
  rw [Nat.mul_assoc]
  omega

def sample : List Column := [(false,true,false),(true,true,true)]
example : size sample 14 = 44 ∧ triangles sample = 1 ∧ path sample 14 = 41 := by decide +kernel
example : ¬Connected sample 14 := by rw [connectedIff]; decide +kernel
example : Connected [(false,false,false)] 0 := by rw [connectedIff]; decide +kernel
example : 44 ≤ 30*1 * (4*(1*1))^2 :=
  transfer (by decide) (by decide) (by decide) (by decide)

def fixedRun : Run 1 := ⟨fun _ s _ => s, 0, fun _ => false⟩
example : errorThird (replies [fixedRun] sample 14 1) (decide (triangles sample = 0)) :=
  disjointness [fixedRun] (answer := false) (by rw [connectedIff]; decide +kernel)
    (by unfold errorThird; decide +kernel)

#print axioms publicLast
#print axioms reduction
#print axioms alternatives
#print axioms parity
#print axioms cost
#print axioms outcomes
#print axioms disjointness
#print axioms innerProduct
#print axioms transfer
end StreamGraph

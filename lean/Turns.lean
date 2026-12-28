import Expense

namespace Encoding
open StreamGraph Discrepancy
variable {S : Nat}

theorem turns (r : Conversation S) (w : Net) (p k : Nat)
    (after : State S → Game) (valid : ∀ v, Plan S k (after v)) :
    Plan S (3*p+k) (fun x y z =>
      after (exchange r (w.map (read x y z)) p) x y z) := by
  induction p generalizing k after with
  | zero => simpa [exchange] using valid r.start
  | succ p ih =>
    let msg0 := fun (s : State S) (x y z : Bits) => r.turn p 0 s ((w.map (read x y z)).map (view 0))
    let msg1 := fun (s : State S) (x y z : Bits) => r.turn p 1 s ((w.map (read x y z)).map (view 1))
    let msg2 := fun (s : State S) (x y z : Bits) => r.turn p 2 s ((w.map (read x y z)).map (view 2))
    have last (v : State S) : Plan S (k+1)
        (fun x y z => after (msg2 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg2 v x y z).val == i) := by
        refine ⟨yes,yes,fun z x => (msg2 v x [] z).val == i,?_⟩
        intro x y z
        simp only [msg2,List.map_map,yes,Bool.true_and] <;> rfl
      simpa only [restoreVal] using
        (Plan.send (msg2 v) (fun i => after (restore i)) legal (fun _ => valid _))
    let lastGame := fun v x y z => after (msg2 v x y z) x y z
    have mid (v : State S) : Plan S (k+2)
        (fun x y z => lastGame (msg1 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg1 v x y z).val == i) := by
        refine ⟨yes,fun y z => (msg1 v [] y z).val == i,yes,?_⟩
        intro x y z
        simp only [msg1,List.map_map,yes,Bool.true_and,Bool.and_true] <;> rfl
      simpa only [restoreVal] using
        (Plan.send (msg1 v) (fun i => lastGame (restore i)) legal (fun _ => last _))
    let midGame := fun v x y z => lastGame (msg1 v x y z) x y z
    have start (v : State S) : Plan S (k+3)
        (fun x y z => midGame (msg0 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg0 v x y z).val == i) := by
        refine ⟨fun x y => (msg0 v x y []).val == i,yes,yes,?_⟩
        intro x y z
        simp only [msg0,List.map_map,yes,Bool.and_true] <;> rfl
      simpa only [restoreVal] using
        (Plan.send (msg0 v) (fun i => midGame (restore i)) legal (fun _ => mid _))
    rw [show 3*(p+1)+k = 3*p+(k+3) by omega]
    simp only [exchange]
    exact ih _ _ start


def raw (r : Conversation S) (p : Nat) (l : List Column) : Int :=
  sign (!(r.answer (exchange r l p)))

def dot (m : Nat) (u : Weight) :=
  allSum m (fun x y z => u x y z * chi x y z)

def tiny (v B : Int) := -B ≤ v ∧ v ≤ B

theorem single (r : Conversation S) (p : Nat) (w : Net) {L n : Nat}
    (room : 24*(L+2) ≤ n) :
    tiny (((2^(L+2):Nat):Int)*dot n (fun x y z => raw r p (w.map (read x y z))))
      (((2^(3*p*S):Nat):Int)*space n) := by
  let f := fun x y z => r.answer (exchange r (w.map (read x y z)) p)
  have pos (a : Bool → Bool) : Plan S (3*p) (fun x y z => a (f x y z)) :=
    turns r w p 0 (fun v _ _ _ => a (r.answer v)) (fun _ => .answer _)
  have hi (a : Bool → Bool) := planBound (pos a) universal room
  have upper := hi Bool.not
  have lower := hi id
  unfold value at lower upper
  simp only [mask,everyone,if_true,Int.one_mul,id] at lower upper
  refine ⟨?_,upper⟩
  have e : dot n (fun x y z => raw r p (w.map (read x y z))) =
      -1 * allSum n (fun x y z => sign (f x y z) * chi x y z) := by
    rw [← allLeft]
    have s (b : Bool) : sign (!b) = -1*sign b := by cases b <;> decide
    simp only [dot,raw,s,Int.mul_assoc,f]
  rw [e,Int.neg_one_mul,Int.mul_neg]
  omega

end Encoding

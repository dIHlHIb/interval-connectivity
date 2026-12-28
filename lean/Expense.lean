import Codes

namespace Encoding
open StreamGraph Discrepancy Differences

theorem action (a b : Bool) (u v : Int) :
    sign a * (if false ^^ b then v else u) - sign a * (if true ^^ b then v else u) =
    sign (b ^^ a) * (u-v) := by
  cases a <;> cases b <;> simp [sign] <;> omega

theorem difference {l : List Column} {n : Nat} (g : ∀ b, Codes l (bit n b))
    {G : List Column → Int} (p : regular G) (h M j : Nat) (r : Bits → Bits)
    {a : Nat} {w : Net} {t : Bits → Bits → Bits → Nat}
    (hw : More l a w t) (cap : a+h*j = M) :
    Expense G (M*(4+l.length)) j (fun x y z =>
      sign (coeff (n*j) (r x) (r y) (r z)) *
      diff (fun i => G (shape l M i)) h j (t x y z)) := by
  induction j generalizing a w t r with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at cap
    subst a
    have len := (hw [] [] []).2.length_eq
    rw [List.length_map,sizeShape _ (hw [] [] []).1] at len
    have eq : (fun x y z => G (w.map (read x y z))) =
        (fun x y z => G (shape l M (t x y z))) :=
      funext fun x => funext fun y => funext fun z => p _ _ (hw x y z).2
    have u := Expense.basic (G:=G) w len
    rw [eq] at u
    simpa only [Nat.mul_zero,coeff,diff,show sign false = 1 from rfl,Int.one_mul] using u
  | succ j ih =>
    let r' := fun x => (r x).drop n
    have one (b : Bool) :
        Expense G (M*(4+l.length)) j (fun x y z =>
          sign (coeff (n*j) (r' x) (r' y) (r' z)) *
          (if b ^^ coeff n (r x) (r y) (r z) then
            diff (fun i => G (shape l M i)) h j (t x y z+h)
           else diff (fun i => G (shape l M i)) h j (t x y z))) := by
      obtain ⟨v,hv⟩ := addBlock hw (changeInput r (g b)) h
      rw [Nat.mul_succ] at cap
      have u := ih r' hv (by omega)
      simpa only [bit_eq,apply_ite (diff _ _ _)] using u
    have u := Expense.sub (one false) (one true)
    simp only [action,r'] at u
    simp only [Nat.mul_succ,Nat.add_comm (n*j) n,splitBit n (n*j),diff]
    exact u

theorem test {l : List Column} {n : Nat} (g : ∀ b, Codes l (bit n b))
    {G : List Column → Int} (p : regular G) {h M j : Nat} (room : h*j ≤ M) :
    Expense G (M*(4+l.length)) j (fun x y z =>
      sign (coeff (n*j) x y z) * diff (fun i => G (shape l M i)) h j 0) := by
  let s := shape l (M-h*j) 0
  have w : More l (M-h*j) (s.map plain) (fun _ _ _ => 0) := by
    intro x y z
    refine ⟨Nat.zero_le _,?_⟩
    rw [List.map_map,show (read x y z ∘ plain) = id from rfl,List.map_id]
  exact difference g p h M j id w (by omega)

#print axioms test
end Encoding

import Squares

namespace Differences

theorem adjacent {i d : Nat} (hi : i < d) : ∃ t, fac (d+1) = (i+1)*(i+2)*t := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : i = d
    · subst i
      refine ⟨fac d,?_⟩
      rw [fs (d+1),fs d]; ac_rfl
    obtain ⟨t,ht⟩ := ih (by omega)
    refine ⟨(d+2)*t,?_⟩
    rw [fs (d+1),ht]; ac_rfl

def budget (A B i : Nat) := (A-A/(i+1))*B

theorem increment {i d : Nat} (hi : i < d) (B : Nat) :
    ∃ t, fac (d+1) = (i+1)*(i+2)*t ∧
      budget (fac (d+1)) B (i+1) = t*B + budget (fac (d+1)) B i := by
  obtain ⟨t,e⟩ := adjacent hi
  refine ⟨t,e,?_⟩
  unfold budget
  have a : fac (d+1)/(i+1) = (i+2)*t := by
    rw [e,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  have b : fac (d+1)/(i+2) = (i+1)*t := by
    rw [e,Nat.mul_comm (i+1),Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  rw [a,b,← Nat.add_mul]
  have h := Nat.div_le_self (fac (d+1)) (i+1)
  rw [a,show (i+2)*t = (i+1)*t+t by rw [Nat.succ_mul (i+1)]] at h
  rw [show (i+2)*t = (i+1)*t+t by rw [Nat.succ_mul (i+1)]]
  congr 1; omega

theorem endpoint {p : Seq} {d B : Nat} (hp : Poly (d+1) p)
    (h : ∀ x, x ≤ 64*d^2 → (p x).natAbs ≤ B) :
    8*(p 1-p 0).natAbs ≤ B := by
  rw [Poly] at hp
  obtain ⟨q,hq,e⟩ := hp 0
  have v (x : Nat) : p x - p 0 = x*q x := by simpa using e x
  rw [v,Int.ofNat_one,Int.one_mul]
  let A := fac (d+1)
  have goal (i : Nat) (hi : i < d) :
      8*A*(q (square i)).natAbs*(basis square i d 1).natAbs +
        budget A B i*(basis square i d (square i)).natAbs ≤
        budget A B (i+1)*(basis square i d (square i)).natAbs := by
    have u := Nat.le_trans (Int.natAbs_sub_le (p (square i)) (p 0))
      (Nat.add_le_add (h _ (by
        rw [square,Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi)))
        (h _ (Nat.zero_le _)))
    rw [v,Int.natAbs_mul,Int.natAbs_ofNat,square] at u
    obtain ⟨t,ht,inc⟩ := increment hi B
    unfold A
    rw [inc,Nat.add_mul (t*B)]
    apply Nat.add_le_add_right
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ratioSquare hi))
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [ht]
    have w : 16*((i+1)*(i+2))*(q (square i)).natAbs ≤ B := by
      have a := Nat.mul_le_mul_right (q (square i)).natAbs
        (Nat.mul_le_mul_left (i+1) (show i+2 ≤ 2*(i+1) by omega))
      rw [Nat.mul_left_comm (i+1) 2,Nat.mul_assoc 2] at a
      rw [Nat.mul_assoc 64] at u
      rw [Nat.mul_assoc 16]; unfold square at *; omega
    have y := Nat.mul_le_mul_left t w
    rw [show (16:Nat)=8*2 from rfl] at y
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using y
  have result := interpolate apartSquare 1 (8*A) (budget A B) hq goal
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A from fp _)
  rw [← Nat.mul_assoc,Nat.mul_comm A 8]
  exact Nat.le_trans result (Nat.mul_le_mul_right B (Nat.sub_le _ _))

#print axioms endpoint
end Differences

import Residual

namespace Differences

variable {f p q : Seq} {D F n d h m B : Nat}

def Close (E B D : Nat) (v a : Int) :=
  E*(v-D*a).natAbs ≤ D*B

def Near (E B D F : Nat) (v w : Int) :=
  E*((F:Int)*v-D*w).natAbs ≤ D*(F*B)

theorem exchangeNear {E : Nat} {v w : Int} (u : Near E B D F v w) :
    Near E B F D w v := by
  unfold Near
  rw [← Int.natAbs_neg,Int.neg_sub,Nat.mul_left_comm F]
  exact u

theorem restrictNear {E T : Nat} {v w : Int} (u : Near E B D F v w) (le : T ≤ E) :
    Near T B D F v w := Nat.le_trans (Nat.mul_le_mul_right _ le) u

theorem chain {E : Nat} {v w a : Int} (hf : 0 < F)
    (u : Near (2*E) B D F v w) (t : Close (2*E) B F w a) : Close E B D v a := by
  unfold Close at *
  unfold Near at u
  have e : (F:Int)*(v-D*a) = (F*v-D*w) + D*(w-F*a) := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_left_comm (F:Int) (D:Int)]; omega
  apply Nat.le_of_mul_le_mul_left _ hf
  rw [Nat.mul_left_comm F E,← Int.natAbs_ofNat F,← Int.natAbs_mul,e]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
  rw [Nat.mul_add,Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat,Nat.mul_left_comm E D,
    Nat.mul_left_comm F D]
  have y := Nat.mul_le_mul_left D t
  rw [Nat.mul_assoc 2,Nat.mul_left_comm D 2] at y
  rw [Nat.mul_assoc 2] at u
  omega

theorem compareGrid {k : Nat} (hk : 0 < k) (hn : d ≤ n) (small : n ≤ 2*d)
    (flat : Flat f m d B) (inM : h*(2*d) ≤ m)
    (hp : Poly (d+1) p) (he : Matches f h d D p)
    (hq : Poly (n+1) q) (hf : Matches f k n F q) (x : Nat) (hx : x ≤ k*n)
    (sub : ∀ i, i ≤ n → ∃ j, j ≤ 2*d ∧ k*i = h*j) :
    Near (2^(10*d)) B D F (p x) (q x) := by
  let r := fun t => (F:Int)*p t-D*q t
  have hr : Poly (n+1) r := ((hp.weaken (show d+1 ≤ n+1 by omega)).scale F).sub (hq.scale D)
  have ok (i : Nat) (hi : i ≤ n) :
      2^(32*d)*(r (k*i)).natAbs ≤ F*(2^(2*d)*(D*B)) := by
    unfold r
    rw [hf i hi,Int.mul_left_comm (D:Int) (F:Int),← Int.mul_sub,Int.natAbs_mul,
      Int.natAbs_ofNat,Nat.mul_left_comm _ F]
    obtain ⟨j,hj,e⟩ := sub i hi
    rw [e]
    exact Nat.mul_le_mul_left _ (fineSamples hp he flat inM _ hj)
  have u := uniformGrid hk hr hx ok
  have e : 2^(4*n)*(F*(2^(2*d)*(D*B))) = 2^(4*n+2*d)*(D*(F*B)) := by
    rw [Nat.pow_add]; ac_rfl
  rw [e] at u
  unfold Near
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*n+2*d))
  rw [← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (show 4*n+2*d+10*d ≤ 32*d by omega))) u

end Differences

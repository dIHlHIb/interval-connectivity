import Factors

namespace Differences

def grid (h i : Nat) := h*i

theorem spaced {h : Nat} (hh : 0 < h) : Apart (grid h) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left hh e

def num (i n : Nat) := if i < n then n-1 else n

theorem miss (n : Nat) : num n (n+1) = num n n := by simp [num]

theorem inc {i n : Nat} (ne : i ≠ n) : num i (n+1) = num i n + 1 := by
  unfold num; split <;> split <;> omega

theorem numEq {i d : Nat} (h : i ≤ d) : num i (d+1) = d := by
  simp [num,Nat.lt_succ_of_le h]

theorem census (h i n : Nat) :
    (basis (grid h) i n (grid h i)).natAbs = h^num i n * bar i n := by
  induction n with
  | zero => simp [basis,num,bar]
  | succ n ih =>
    rw [basis,bar]
    by_cases e : i = n
    · subst i; simp only [if_true,miss,ih]
    · rw [if_neg e,if_neg e,inc e,Nat.pow_succ,Int.natAbs_mul,ih]
      change gap (h*i) (h*n)*_ = _
      rw [scaling]; ac_rfl

theorem limited {x h d : Nat} (hx : x ≤ h*d) (i n : Nat) (hn : n ≤ d+1) :
    (basis (grid h) i n x).natAbs ≤ (h*d)^num i n := by
  induction n with
  | zero => simp [basis,num]
  | succ n ih =>
    rw [basis]
    split
    · rename_i e; subst i; rw [miss]; exact ih (by omega)
    · rename_i e
      rw [inc e,Nat.pow_succ,Nat.mul_comm _ (h*d),Int.natAbs_mul]
      apply Nat.mul_le_mul _ (ih (by omega))
      change gap x (h*n) ≤ h*d
      have := Nat.mul_le_mul_left h (show n ≤ d by omega)
      by_cases b : x ≤ h*n
      · rw [gapRight b]; omega
      · rw [gapLeft (by omega)]; omega

theorem ratio {h i d x : Nat} (hx : x ≤ h*d) (hi : i ≤ d) :
    (basis (grid h) i (d+1) x).natAbs ≤
      2^(3*d)*(basis (grid h) i (d+1) (grid h i)).natAbs := by
  apply Nat.le_trans (limited hx i _ (Nat.le_refl _))
  rw [census,numEq hi,barEq _ _ hi,Nat.mul_pow]
  have t := splitFac i (d-i)
  rw [Nat.add_sub_of_le hi] at t
  have e := Nat.le_trans (powFac d) (Nat.mul_le_mul_left (2^(d+d)) t)
  rw [← Nat.mul_assoc,← Nat.pow_add,show d+d+d=3*d by omega] at e
  rw [Nat.mul_left_comm (2^(3*d))]
  exact Nat.mul_le_mul_left _ e

theorem uniformGrid {h d x E B : Nat} {p : Seq} (hh : 0 < h)
    (hp : Poly (d+1) p) (hx : x ≤ h*d)
    (ok : ∀ i, i ≤ d → E*(p (h*i)).natAbs ≤ B) :
    E*(p x).natAbs ≤ 2^(4*d)*B := by
  let R := fun i => i*(B*2^(3*d))
  apply Nat.le_trans (interpolate (spaced hh) x E R hp ?_)
  · unfold R
    have t := Nat.mul_le_mul_right (B*2^(3*d)) (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
    rw [show 4*d = d+3*d by omega,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^(3*d))]
    exact t
  intro i hi
  unfold R
  rw [Nat.succ_mul i,Nat.add_mul _ (B*_),Nat.add_comm]
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc B]
  exact Nat.mul_le_mul (ok i (by omega)) (ratio hx (by omega))

end Differences

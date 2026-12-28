import Interpolation

namespace Differences

def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

theorem fs (n : Nat) : fac (n+1) = (n+1)*fac n := rfl

theorem fp (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem splitFac (i j : Nat) : fac (i+j) ≤ 2^(i+j)*(fac i * fac j) := by
  have aux (n : Nat) (a b : Nat) (e : n = a+b) : fac n ≤ 2^n*(fac a * fac b) := by
    induction n generalizing a b with
    | zero => obtain rfl : a = 0 := (by omega)
              obtain rfl : b = 0 := by omega
              decide
    | succ n ih =>
      rw [fac,Nat.pow_succ]
      by_cases h : a ≤ b
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
        rw [fs (b)]
        have t := Nat.mul_le_mul (show n+1 ≤ 2*(b+1) by omega) (ih a b (by omega))
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
        rw [fs (a)]
        have t := Nat.mul_le_mul (show n+1 ≤ 2*(a+1) by omega) (ih a b (by omega))
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t
  exact aux _ _ _ rfl

theorem convexFac (n k : Nat) (h : k ≤ n) : fac n*fac n ≤ fac (n+k)*fac (n-k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    apply Nat.le_trans (ih (by omega))
    rw [show n-k = n-(k+1)+1 by omega,fs (n-(k+1)),← Nat.add_assoc n k 1,fs (n+k)]
    have t := Nat.mul_le_mul_right (fac (n+k)*fac (n-(k+1))) (show n-(k+1)+1 ≤ n+k+1 by omega)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t

theorem powFac (n : Nat) : n^n ≤ 2^(n+n)*fac n := by
  have aux (k : Nat) : n^k*fac n ≤ fac (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_comm _ n,Nat.mul_assoc,← Nat.add_assoc n k 1,fs (n+k)]
      exact Nat.mul_le_mul (by omega) ih
  apply Nat.le_of_mul_le_mul_right _ (fp n)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (aux n) (splitFac _ _)

def gap (i j : Nat) := ((i:Int)-j).natAbs

theorem gapLeft {i j : Nat} (h : j ≤ i) : gap i j = i-j := by
  unfold gap; rw [← Int.ofNat_sub h,Int.natAbs_ofNat]

theorem gapRight {i j : Nat} (h : i ≤ j) : gap i j = j-i := by
  unfold gap; rw [← Int.natAbs_neg,Int.neg_sub,← Int.ofNat_sub h,Int.natAbs_ofNat]

def bar (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if i = n then bar i n else gap i n * bar i n

theorem descending (i n : Nat) (h : n ≤ i) : bar i n * fac (i-n) = fac i := by
  induction n with
  | zero => simp [bar]
  | succ n ih =>
    rw [bar,if_neg (by omega),gapLeft (by omega)]
    have e := ih (by omega)
    rw [show i-n = i-(n+1)+1 by omega,fac,← show i-n = i-(n+1)+1 by omega] at e
    rw [Nat.mul_comm (i-n),Nat.mul_assoc]; exact e

theorem barEq (i d : Nat) (hi : i ≤ d) : bar i (d+1) = fac i*fac (d-i) := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := by omega
    decide
  | succ d ih =>
    rw [bar]
    split
    · rename_i e; subst i
      simp only [Nat.sub_self,show fac 0 = 1 from rfl,Nat.mul_one]
      simpa only [Nat.sub_self,show fac 0 = 1 from rfl,Nat.mul_one] using descending (d+1) (d+1) (Nat.le_refl _)
    · rw [gapRight (by omega),ih (by omega),show d+1-i=d-i+1 by omega,fs (d-i)]
      ac_rfl

theorem scaling (h x y : Nat) : gap (h*x) (h*y) = h*gap x y := by
  unfold gap
  rw [Int.ofNat_mul,Int.ofNat_mul,← Int.mul_sub,Int.natAbs_mul,Int.natAbs_ofNat]

end Differences

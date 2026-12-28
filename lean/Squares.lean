import Grid

namespace Differences

def square (i : Nat) := 64*((i+1)*(i+1))

theorem sqPos (i : Nat) : 0 < square i :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

theorem apartSquare : Apart square := by
  intro i j h
  have s : (i+1)*(i+1)=(j+1)*(j+1) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) h
  have aux (i j : Nat) (h : i < j) : (i+1)*(i+1) < (j+1)*(j+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show i+1 < j+1 by omega) (show 0 < i+1 by omega))
      (Nat.mul_le_mul_right (j+1) (by omega))
  by_cases a : i < j
  · have := aux i j a; omega
  by_cases b : j < i
  · have := aux j i b; omega
  omega

theorem distance (i n : Nat) :
    gap (square i) (square n) = 64*gap i n*(i+1+n+1) := by
  unfold square
  rw [scaling]
  have e : ((i+1:Nat):Int)*((i+1:Nat):Int)-((n+1:Nat):Int)*((n+1:Nat):Int) =
      ((i:Int)-n)*((i+1+n+1:Nat):Int) := by
    simp only [Int.ofNat_add,Int.ofNat_one,Int.sub_mul,Int.add_mul,Int.mul_add,
      Int.one_mul,Int.mul_one,Int.mul_comm (n:Int) (i:Int)]
    omega
  unfold gap
  rw [Int.ofNat_mul,Int.ofNat_mul,e,Int.natAbs_mul,Int.natAbs_ofNat,Nat.mul_assoc]

theorem denom (i n : Nat) :
    (basis square i n (square i)).natAbs * fac (i+1) *
      (if i < n then 64*(i+1+i+1) else 1) =
      64^n * bar i n * fac (i+1+n) := by
  induction n with
  | zero => simp [basis,bar]
  | succ n ih =>
    rw [basis,bar,Nat.pow_succ,← Nat.add_assoc (i+1),fs (i+1+n)]
    have t := congrArg (fun z => 64*(i+1+n+1)*z) ih
    dsimp only at t
    by_cases e : i = n
    · subst i
      simp only [if_true,if_false,Nat.lt_succ_self,Nat.lt_irrefl,Nat.mul_one] at t ⊢
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
    · rw [if_neg e,if_neg e,Int.natAbs_mul,
        show ((square i:Int)-square n).natAbs = _ from distance i n]
      simp only [show (i < n+1) ↔ (i < n) by omega]
      have u := congrArg (fun z => gap i n*z) t
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using u

theorem numerator (i n : Nat) :
    (basis square i n 1).natAbs * (if i < n then square i else 1) ≤
      64^n * (fac n * fac n) := by
  induction n with
  | zero => simp [basis,fac]
  | succ n ih =>
    rw [basis,Nat.pow_succ,fs n]
    have t := Nat.mul_le_mul_left (square n) ih
    by_cases e : i = n
    · subst i
      simp only [if_true,if_false,Nat.lt_succ_self,Nat.lt_irrefl,Nat.mul_one] at t ⊢
      simpa only [square,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
    · rw [if_neg e,Int.natAbs_mul,Nat.mul_assoc]
      simp only [show (i < n+1) ↔ (i < n) by omega]
      have a : ((1:Int)-square n).natAbs ≤ square n := by have := sqPos n; omega
      apply Nat.le_trans (Nat.mul_le_mul_right _ a)
      simpa only [square,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t

theorem ratioSquare {i d : Nat} (hi : i < d) :
    (basis square i d 1).natAbs ≤ 2*(basis square i d (square i)).natAbs := by
  have b : bar i d = fac i*fac (d-(i+1)) := by
    cases d with
    | zero => omega
    | succ n => rw [barEq _ _ (by omega),Nat.add_sub_add_right]
  have a := numerator i d
  rw [if_pos hi] at a
  have c := denom i d
  rw [if_pos hi,b,fs i,Nat.add_comm (i+1) d,show i+1+i+1=2*(i+1) by omega] at c
  have e : 2*(basis square i d (square i)).natAbs * square i * fac i =
      64^d * (fac (d+(i+1)) * fac (d-(i+1))) * fac i := by
    simpa only [square,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using c
  apply Nat.le_of_mul_le_mul_right _ (sqPos i)
  apply Nat.le_of_mul_le_mul_right _ (fp i)
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.le_trans a (Nat.mul_le_mul_left _ (convexFac d (i+1) hi)))

end Differences

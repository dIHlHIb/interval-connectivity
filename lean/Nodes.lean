import Degree

namespace Differences

def Apart (a : Nat → Nat) := ∀ i j, a i = a j → i = j

def basis (a : Nat → Nat) (i : Nat) : Nat → Seq
  | 0, _ => 1
  | n+1, x => if i = n then basis a i n x
      else ((x:Int)-a n)*basis a i n x

variable {a : Nat → Nat} {n k i j : Nat} {p : Seq}

theorem degree (a : Nat → Nat) (i n : Nat) :
    Poly (if i < n then n else n+1) (basis a i n) := by
  induction n with
  | zero => exact Poly.const _
  | succ n ih =>
    by_cases e : i = n
    · subst i
      simpa only [show basis a n (n+1) = basis a n n by funext x; simp [basis],
        if_pos (Nat.lt_succ_self n),if_neg (Nat.lt_irrefl n)] using ih
    · have h : basis a i (n+1) =
          (fun x : Nat => ((x:Int)-a n)*basis a i n x) := by funext x; simp [basis,e]
      rw [h,show (if i < n+1 then n+1 else n+1+1) =
          (if i < n then n else n+1)+1 by split <;> split <;> omega]
      exact ih.linear _

theorem degreeAt (a : Nat → Nat) (h : i < n) : Poly n (basis a i n) := by
  simpa only [if_pos h] using degree a i n

theorem selfPos (ha : Apart a) (i n : Nat) : 0 < (basis a i n (a i)).natAbs := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [basis]
    split
    · exact ih
    · rename_i h
      rw [Int.natAbs_mul]
      exact Nat.mul_pos (Int.natAbs_pos.mpr (by have : a i ≠ a n := fun e => h (ha _ _ e); omega)) ih

theorem other (a : Nat → Nat) (hj : j < n) (ne : i ≠ j) : basis a i n (a j) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = j
    · subst n; simp [basis,ne]
    · rw [basis,ih (by omega)]
      simp

theorem roots (ha : Apart a) (hp : Poly n p) (h : ∀ j, j < n → p (a j) = 0) :
    ∀ x, p x = 0 := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Poly] at hp
    obtain ⟨q,hq,eq⟩ := hp (a n)
    have hn := h n (by omega)
    have he (x : Nat) : p x = ((x:Int)-a n)*q x := by simpa only [hn,Int.sub_zero] using eq x
    have v (j : Nat) (hj : j < n) : q (a j) = 0 := by
      have e := he (a j)
      rw [h _ (by omega),eq_comm,Int.mul_eq_zero] at e
      exact e.resolve_left (by have : a j ≠ a n := fun e => (Nat.ne_of_lt hj) (ha _ _ e); omega)
    intro x
    rw [he,ih hq v,Int.mul_zero]

/- A common positive denominator keeps the interpolant integral. -/
theorem fit (ha : Apart a) (f : Seq) (n : Nat) :
    ∃ (D : Nat) (p : Seq), 0 < D ∧ Poly n p ∧ ∀ i, i < n → p (a i) = D*f (a i) := by
  induction n with
  | zero => exact ⟨1,_,by decide,Poly.zero _,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨D,q,hd,hq,h⟩ := ih
    let b := basis a n (n+1)
    let c := b (a n)
    have hc : 0 < c.natAbs := selfPos ha n (n+1)
    have ec : ((c.natAbs*c.natAbs:Nat):Int) = c*c := by
      rw [← Int.natAbs_mul,Int.natAbs_of_nonneg (Discrepancy.nonnegative _)]
    let w := q (a n)-D*f (a n)
    refine ⟨c.natAbs*c.natAbs*D,_,Nat.mul_pos (Nat.mul_pos hc hc) hd,
      ((hq.raise.scale c).sub ((degreeAt a (Nat.lt_succ_self n)).scale w)).scale c,?_⟩
    intro i hi
    rw [Int.ofNat_mul,ec]
    by_cases e : n = i
    · subst i
      change c*(c*q (a n) - w*c) = _
      unfold w
      rw [Int.mul_comm (q _ - _) c,← Int.mul_sub]
      rw [show q (a n) - (q (a n) - D*f (a n)) = D*f (a n) by omega]
      simp only [Int.mul_assoc]
    · rw [other _ hi e,Int.mul_zero,Int.sub_zero,h i (by omega)]
      simp only [Int.mul_assoc]

end Differences

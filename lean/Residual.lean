import Endpoint

namespace Differences

variable {f p : Seq} {d h m B : Nat}

def Flat (f : Seq) (m d B : Nat) :=
  ∀ h j : Nat, d ≤ j → h*j ≤ m → 2^(32*j)*(diff f h j 0).natAbs ≤ B

def Matches (f : Seq) (h d D : Nat) (p : Seq) :=
  ∀ i, i ≤ d → p (h*i) = D*f (h*i)

theorem diffZero {g : Seq} (e : ∀ i, i ≤ d → g (h*i) = 0)
    (j i : Nat) (hi : i+j ≤ d) : diff g h j (h*i) = 0 := by
  induction j generalizing i with
  | zero => exact e _ hi
  | succ j ih =>
    rw [diff,ih i (by omega),← Nat.mul_succ,ih (i+1) (by omega),Int.sub_self]

theorem residual (p f : Seq) (D : Nat) (h j x : Nat) :
    diff (fun t => p t - D*f t) h j x = diff p h j x - D*diff f h j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [diff,ih,ih,diff.eq_2 p,diff.eq_2 f,Int.mul_sub]; omega

theorem propagate {g : Seq} {E C N : Nat}
    (u : ∀ j, j ≤ N → E*(diff g h j 0).natAbs ≤ C)
    (i j : Nat) (hij : i+j ≤ N) :
    E*(diff g h j (h*i)).natAbs ≤ 2^i*C := by
  induction i generalizing j with
  | zero => simpa using u j (by omega)
  | succ i ih =>
    have eq : diff g h j (h*(i+1)) = diff g h j (h*i) - diff g h (j+1) (h*i) := by
      rw [Nat.mul_succ,diff.eq_2 g h]; omega
    rw [eq]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
    rw [Nat.mul_add,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    have a := ih j (by omega)
    have b := ih (j+1) (by omega)
    omega

theorem fineSamples {D : Nat} (hp : Poly (d+1) p) (e : Matches f h d D p)
    (flat : Flat f m d B) (room : h*(2*d) ≤ m) (i : Nat) (hi : i ≤ 2*d) :
    2^(32*d)*(p (h*i)-D*f (h*i)).natAbs ≤ 2^(2*d)*(D*B) := by
  let g := fun t => p t - D*f t
  have u (j : Nat) (hj : j ≤ 2*d) : 2^(32*d)*(diff g h j 0).natAbs ≤ D*B := by
    by_cases jd : j ≤ d
    · have w (i : Nat) (hi : i ≤ d) : g (h*i) = 0 := by
        unfold g; rw [e i hi,Int.sub_self]
      have z := diffZero w j 0 (by omega)
      rw [Nat.mul_zero] at z
      rw [z]; simp
    · have t := flat h j (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ hj) room)
      unfold g
      rw [residual,hp.vanish h (by omega),Int.zero_sub,Int.natAbs_neg,Int.natAbs_mul,
        Int.natAbs_ofNat,Nat.mul_left_comm _ D]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (show 32*d ≤ 32*j by omega))) t
  have b := propagate u i 0 (by omega)
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))

end Differences

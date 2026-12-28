import Nodes

namespace Differences

variable {a : Nat → Nat} {n k : Nat} {p : Seq}

/- Eliminate one sample at a time. R is a running budget for the
absolute contributions of the interpolation terms. -/
theorem terms (ha : Apart a) (x E : Nat) (R : Nat → Nat)
    (hp : Poly n p) (hk : k ≤ n)
    (samples : ∀ i, i < k →
      E*(p (a i)).natAbs*(basis a i n x).natAbs +
        R i*(basis a i n (a i)).natAbs ≤ R (i+1)*(basis a i n (a i)).natAbs)
    (zeros : ∀ i, k ≤ i → i < n → p (a i) = 0) :
    E*(p x).natAbs ≤ R k := by
  induction k generalizing p R with
  | zero =>
    rw [roots ha hp (fun i => zeros i (Nat.zero_le _)) x]
    simp
  | succ k ih =>
    let b := basis a k n
    let c := b (a k)
    let v := p (a k)
    let q := fun t => c*p t - v*b t
    have hq : Poly n q := (hp.scale c).sub ((degreeAt a hk).scale v)
    have kill (i : Nat) (hi : i < n) (ne : k ≠ i) : q (a i) = c*p (a i) := by
      unfold q b
      rw [other _ hi ne,Int.mul_zero,Int.sub_zero]
    have z (i : Nat) (h : k ≤ i) (hi : i < n) : q (a i) = 0 := by
      by_cases e : k = i
      · subst i; change c*v - v*c = 0; rw [Int.mul_comm]; omega
      · rw [kill i hi e,zeros _ (by omega) hi,Int.mul_zero]
    have sub := ih (fun i => R i*c.natAbs) hq (by omega) (by
      intro i hi
      rw [kill i (by omega) (by omega),Int.natAbs_mul]
      have t := Nat.mul_le_mul_right c.natAbs (samples i (by omega))
      rw [Nat.add_mul] at t
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t) z
    have eq : c*p x = q x + v*b x := by unfold q; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < c.natAbs from selfPos ha _ _)
    rw [Nat.mul_assoc,Nat.mul_comm (p x).natAbs,← Int.natAbs_mul,eq]
    apply Nat.le_trans (Nat.mul_le_mul_left E (Int.natAbs_add_le _ _))
    rw [Nat.mul_add,Int.natAbs_mul,← Nat.mul_assoc,Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_left sub _) (samples k (by omega))

theorem interpolate (ha : Apart a) (x E : Nat) (R : Nat → Nat)
    (hp : Poly n p)
    (samples : ∀ i, i < n →
      E*(p (a i)).natAbs*(basis a i n x).natAbs +
        R i*(basis a i n (a i)).natAbs ≤ R (i+1)*(basis a i n (a i)).natAbs) :
    E*(p x).natAbs ≤ R n :=
  terms ha x E R hp (Nat.le_refl _) samples (by intro i hi hj; omega)

end Differences

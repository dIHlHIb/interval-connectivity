import Halving

namespace Differences

variable {f p q : Seq} {D F d h m B : Nat}

theorem refineGrid (hh : 0 < h) (hd : 0 < d)
    (flat : Flat f m d B) (room : h*(2*d) ≤ m)
    (hp : Poly (d+1) p) (he : Matches f (h*2) d D p)
    (hq : Poly (2*d+1) q) (hf : Matches f h (2*d) F q) (pos : 0 < F)
    (x : Nat) (hx : x ≤ h*(2*d)) (near : Close (2^(5*(2*d))) B F (q x) (f x)) :
    Close (2^(5*d)) B D (p x) (f x) := by
  obtain ⟨A,r,ha,hr,g⟩ := fit (spaced hh) f (d+1)
  have e : Matches f h d A r := fun i hi => g i (by omega)
  have u := compareGrid hh (show d ≤ 2*d by omega) (Nat.le_refl _)
    flat room hr e hq hf x hx (fun i hi => ⟨i,hi,rfl⟩)
  have b := compareGrid (Nat.mul_pos hh (by decide : 0 < 2)) (Nat.le_refl _)
    (show d ≤ 2*d by omega) flat room hr e hp he x (by rw [Nat.mul_assoc]; exact hx)
    (fun i hi => ⟨2*i,by omega,Nat.mul_assoc _ _ _⟩)
  have t : 2*(2*2^(5*d)) ≤ 2^(10*d) := by
    rw [← Nat.mul_assoc,show (2:Nat)*2 = 2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 5*(2*d)=10*d by omega] at near
  have a : Close (2*(2*2^(5*d))) B F (q x) (f x) :=
    Nat.le_trans (Nat.mul_le_mul_right _ t) near
  have y := chain pos (restrictNear u t) a
  exact chain ha (restrictNear (exchangeNear b) (by omega)) y

theorem approximate (k d : Nat) (hd : 0 < d)
    (flat : Flat f m d B) (room : 2^k*d ≤ m) :
    ∃ (D : Nat) (p : Seq), 0 < D ∧ Poly (d+1) p ∧ Matches f (2^k) d D p ∧
      ∀ x, x ≤ 2^k*d → Close (2^(5*d)) B D (p x) (f x) := by
  induction k generalizing d with
  | zero =>
    obtain ⟨D,p,pos,hp,e⟩ := fit (spaced (Nat.two_pow_pos 0)) f (d+1)
    refine ⟨D,p,pos,hp,(fun i hi => e i (by omega)),?_⟩
    simp only [grid,Nat.pow_zero,Nat.one_mul] at *
    intro x hx
    rw [Close,e x (by omega)]
    simp
  | succ k ih =>
    have big : Flat f m (2*d) B := fun h j hj => flat h j (by omega)
    rw [Nat.pow_succ,Nat.mul_assoc] at room
    obtain ⟨F,q,pos,hq,hf,u⟩ := ih (2*d) (by omega) big room
    obtain ⟨D,p,v,hp,e⟩ := fit (spaced (Nat.two_pow_pos (k+1))) f (d+1)
    refine ⟨D,p,v,hp,(fun i hi => e i (by omega)),?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    intro x hx
    apply refineGrid (Nat.two_pow_pos k) hd flat room hp _ hq hf pos x hx (u x hx)
    rw [← Nat.pow_succ]
    exact fun i hi => e i (by omega)

theorem dyadic (n : Nat) (h : 0 < n) : ∃ k : Nat, n ≤ 2^k ∧ 2^k ≤ 2*n := by
  have aux (k : Nat) (e : n ≤ 2^k) : ∃ j : Nat, n ≤ 2^j ∧ 2^j ≤ 2*n := by
    induction k with
    | zero => exact ⟨0,e,by simp; omega⟩
    | succ k ih =>
      by_cases a : n ≤ 2^k
      · exact ih a
      · exact ⟨k+1,e,by rw [Nat.pow_succ]; omega⟩
  exact aux n (Nat.le_of_lt Nat.lt_two_pow_self)

#print axioms approximate
end Differences

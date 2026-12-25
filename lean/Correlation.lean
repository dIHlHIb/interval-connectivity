import Cube

namespace Discrepancy

def sq (x : Int) := x*x
def eighth (x : Int) := sq (sq (sq x))

theorem sqMul (a b : Int) : sq (a*b) = sq a * sq b := by unfold sq; ac_rfl

theorem squareLe {x y : Int} (h : 0 ≤ x) (le : x ≤ y) : sq x ≤ sq y :=
  Int.mul_le_mul le le h (by omega)

theorem upper {x y : Int} (pos : 0 ≤ y) (h : sq x ≤ sq y) : x ≤ y := by
  apply Int.le_of_not_gt
  intro bad
  have ht := Int.mul_lt_mul_of_pos_left bad (show 0 < x by omega)
  have hu := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) pos
  unfold sq at h; omega

theorem eighthMul (a b : Int) : eighth (a*b) = eighth a * eighth b := by
  simp only [eighth,sqMul]

theorem cast8 (n : Nat) : eighth n = ((n^8 : Nat) : Int) := by
  simp only [eighth,sq]
  rw [show n^8 = (n*n*(n*n))*(n*n*(n*n)) by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl]
  simp only [Int.ofNat_mul]

theorem combine {a b c : Int} {n v : Nat}
    (h : sq a ≤ (n:Int)*n*b)
    (k : sq b ≤ ((n:Int)*n*n)*c)
    (l : sq c ≤ ((n:Int)*n*(n*n))*v) :
    eighth a ≤ ((n^18*v : Nat) : Int) := by
  have h' := squareLe (nonnegative a) h
  rw [sqMul ((n:Int)*n) b] at h'
  have h₂ := Int.le_trans h' (Int.mul_le_mul_of_nonneg_left k (nonnegative _))
  have k' := squareLe (nonnegative (sq a)) h₂
  rw [sqMul (sq ((n:Int)*n)) _,sqMul ((n:Int)*n*n)] at k'
  have h₃ := Int.le_trans k' (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left l (nonnegative _)) (nonnegative _))
  unfold eighth
  apply Int.le_trans h₃
  apply (show ∀ u v : Int, u = v → u ≤ v by intro u v e; rw [e]; exact Int.le_refl _)
  simp only [sq,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Int.ofNat_mul]
  ac_rfl

abbrev Test := Bits → Bits → Bool

def corr (m : Nat) (f g h : Test) :=
  score (words m) (words m) (words m) f g h chi

/- Bound the eighth power by N^18 times the unnormalized sign cube. -/
theorem correlation (m : Nat) (f g h : Test) :
    eighth (corr m f g h) ≤ (((2^m)^18*48^m : Nat) : Int) := by
  let l := words m
  let zx := fun (zz : Bits × Bits) (x : Bits) => h zz.1 x && h zz.2 x
  let yz := fun (y : Bits) (zz : Bits × Bits) => g y zz.1 && g y zz.2
  let yz' := fun (yy zz : Bits × Bits) => yz yy.1 zz && yz yy.2 zz
  have h₁ := eliminate l l l f g h chi
  have h₂ := eliminate (pairs m) l l zx yes yz (double chi)
  have h₃ := eliminate (pairs m) (pairs m) l yz' yes yes (double (double chi))
  have el : l.length = 2^m := wordLen _
  have ep : (pairs m).length = 2^m * 2^m := by simp [pairs,productLength,wordLen]
  have ec : score (pairs m) (pairs m) (pairs m) yes yes yes
      (double (double (double chi))) = ((48^m : Nat) : Int) :=
    (trivialMasks _ _ _ _).trans (cubeEval m)
  rw [el] at h₁
  rw [el,ep,Int.ofNat_mul] at h₂
  rw [ep,Int.ofNat_mul] at h₃
  exact combine h₁ h₂ (by rw [← ec]; exact h₃)

/- 2 times 48^3 is less than 64^3. Use groups of three positions
for each required factor of two. -/
theorem decay (r m : Nat) (room : 3*r ≤ m) : 2^r * 48^m ≤ 64^m := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

def space (m : Nat) : Nat := (2^m)^3

theorem arithmetic {m bits : Nat} (room : 24*(bits+2) ≤ m) :
    (2^(bits+2))^8 * ((2^m)^18 * 48^m) ≤ (space m)^8 := by
  have lo : (2^(bits+2))^8 * 48^m ≤ (2^m)^6 := by
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm m 6,Nat.pow_mul 2 6]
    exact decay _ _ (by omega)
  have h := Nat.mul_le_mul_left ((2^m)^18) lo
  rw [← Nat.pow_add] at h
  rw [Nat.mul_left_comm,space,← Nat.pow_mul (2^m) 3 8]
  exact h

theorem discrepancy {m bits : Nat} (room : 24*(bits+2) ≤ m) (f g h : Test) (b : Bool) :
    ((2^(bits+2) : Nat) : Int) * (sign b * corr m f g h) ≤ space m := by
  have signed : eighth (sign b * corr m f g h) = eighth (corr m f g h) := by
    rw [eighthMul,show eighth (sign b) = 1 by cases b <;> decide,Int.one_mul]
  apply upper (by omega)
  apply upper (nonnegative _)
  apply upper (nonnegative _)
  change eighth _ ≤ eighth (space m)
  rw [eighthMul,signed,cast8,cast8]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (correlation m f g h) (by omega))
  rw [← Int.ofNat_mul]
  exact Int.ofNat_le.mpr (arithmetic room)

#print axioms correlation
#print axioms discrepancy
end Discrepancy

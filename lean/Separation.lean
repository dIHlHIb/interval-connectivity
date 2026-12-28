import Approximate

namespace Differences

theorem separation : Separation := by
  refine ⟨128,?_⟩
  intro f m d B hd pos bound large condition
  have flat : Flat f m d B.natAbs := by
    intro h j ge le
    have t := condition h j ge le
    have b : (((2^(32*j):Nat):Int)*diff f h j 0).natAbs ≤ B.natAbs := by
      dsimp only at t
      omega
    rw [Int.natAbs_mul,Int.natAbs_ofNat] at b
    exact b
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨k,lo,hi⟩ := dyadic (64*d) (by omega)
  have room : 2^k*d ≤ m := by
    have e := Nat.mul_le_mul_right d hi
    rw [← Nat.mul_assoc 2, Nat.mul_assoc (2*64),← Nat.pow_two] at e
    exact Nat.le_trans e big
  obtain ⟨D,p,hD,hp,_,hc⟩ := approximate k d hd flat room
  have inside : 64*d^2 ≤ 2^k*d := by
    rw [Nat.pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d lo
  let W := D*B.natAbs
  have small (x : Nat) (hx : x ≤ 64*d^2) :
      32*(p x-D*f x).natAbs ≤ W := by
    have u := hc x (Nat.le_trans hx inside)
    have z : 32 ≤ 2^(5*d) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 5 ≤ 5*d by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right _ z) u
  have size (x : Nat) (hx : x ≤ 64*d^2) : (p x).natAbs ≤ 2*W := by
    have a := bound x (Nat.le_trans (Nat.le_trans hx inside) room)
    have b := Nat.mul_le_mul_left D (show (f x).natAbs ≤ B.natAbs by omega)
    have t := Int.natAbs_add_le (p x-D*f x) (D*f x)
    rw [Int.sub_add_cancel,Int.natAbs_mul,Int.natAbs_ofNat] at t
    have u := small x hx
    unfold W at *
    omega
  have n := endpoint hp size
  have a := small 0 (Nat.zero_le _)
  have b := small 1 (by have : 0 < d^2 := Nat.pow_pos hd; omega)
  have t := Int.mul_le_mul_of_nonneg_left large (show (0:Int) ≤ D by omega)
  rw [Int.mul_left_comm _ 2,Int.mul_left_comm _ 3,Int.mul_sub] at t
  have e : (W:Int) = D*B := by
    unfold W
    rw [Int.ofNat_mul,Int.natAbs_of_nonneg (by omega)]
  have u : 0 < W := Nat.mul_pos hD (by omega)
  omega

#print axioms separation
end Differences

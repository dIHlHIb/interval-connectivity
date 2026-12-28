import DiameterReader

namespace Diameter
open Discrepancy

variable {A : Type} {S m r p : Nat}

/-- The same nonempty uniform coin list for every input, with repetitions
    allowed. The target is computed from a graph-theoretic diameter. -/
def Solves [DecidableEq A] (coins : List (Reader S A)) (m r p : Nat)
    (target : Nat → A) : Prop :=
  coins ≠ [] ∧ ∀ x y : Bits, x.length = m → y.length = m → ∀ d,
    HasDiameter (12*m+r) (flags m x y) d →
    3 * (coins.filter (fun q => decide (result m r p q x y ≠ target d))).length ≤ coins.length

def predict (m r p : Nat) (decode : A → Bool) (q : Reader S A) : Game :=
  fun x y => decode (result m r p q x y) != oddBit (9*m+r-1)

def pay (m r p : Nat) (decode : A → Bool) (q : Reader S A) : Weight :=
  fun x y => phase m x y * sign (predict m r p decode q x y)

theorem correctSign {d : Nat} {x y : Bits} (hd : HasDiameter (12*m+r) (flags m x y) d) :
    (oddBit d != oddBit (9*m+r-1)) = oddBit (hits m x y) := by
  have e := unique hd (formula m r x y)
  have add : d = 9*m+r-1 + hits m x y := by
    cases m
    · simp [hits] at e ⊢; omega
    · omega
  unfold oddBit
  by_cases a : d%2 = 1 <;> by_cases b : (9*m+r-1)%2 = 1
  · have z : hits m x y % 2 ≠ 1 := by omega
    simp [a,b,z]
  · have z : hits m x y % 2 = 1 := by omega
    simp [a,b,z]
  · have z : hits m x y % 2 = 1 := by omega
    simp [a,b,z]
  · have z : hits m x y % 2 ≠ 1 := by omega
    simp [a,b,z]

theorem scoreErrors {B : Type} (l : List B) (err : B → Bool) (f : B → Int)
    (good : ∀ q, err q = false → f q = 1) (bad : ∀ q, -1 ≤ f q) :
    (l.length : Int) - 2*((l.filter err).length : Int) ≤ total l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons q qs ih =>
    cases e : err q <;> simp only [List.filter,e,Bool.false_eq_true,↓reduceIte,
      List.length_cons,Int.ofNat_succ,total]
    · have := good q e; omega
    · have := bad q; omega

variable [DecidableEq A] {coins : List (Reader S A)} {target : Nat → A}

theorem pointwise (ok : Solves coins m r p target)
    (decode : A → Bool) (recover : ∀ d, decode (target d) = oddBit d)
    {x y : Bits} (hx : x.length = m) (hy : y.length = m) :
    (coins.length : Int) ≤ 3*total coins (fun q => pay m r p decode q x y) := by
  let d := 9*m+r+hits m x y-1
  have hd : HasDiameter (12*m+r) (flags m x y) d := formula m r x y
  have err := ok.2 x y hx hy d hd
  have lo := scoreErrors coins (fun q => decide (result m r p q x y ≠ target d))
    (fun q => pay m r p decode q x y) (by
      intro q h
      simp at h
      simp only [pay,predict,h,recover,correctSign hd,phase]
      cases oddBit (hits m x y) <;> decide) (by
      intro q
      dsimp only [pay,phase]
      cases oddBit (hits m x y) <;> cases predict m r p decode q x y <;> decide)
  omega

theorem memory (hp : 0 < p) (ok : Solves coins m r p target)
    (decode : A → Bool) (recover : ∀ d, decode (target d) = oddBit d) :
    m ≤ (2*p-1)*S+3 := by
  apply Nat.le_of_not_gt
  intro large
  have room : (2*p-1)*S+4 ≤ m := by omega
  let w := pay (S := S) m r p decode
  have lo : sumPairs m (fun _ _ => (coins.length : Int)) ≤
      sumPairs m (fun x y => 3*total coins (fun q => w q x y)) := by
    apply mono; intro x hx
    apply mono; intro y hy
    exact pointwise ok decode recover (wordSize hx) (wordSize hy)
  have hi : total coins (fun q => 4*sumPairs m (w q)) ≤
      total coins (fun _ => (((2^m)*(2^m) : Nat) : Int)) := by
    apply mono; intro q _
    have plan : Plan S (2*p-1) (predict m r p decode q) :=
      simulation q m r hp (fun a => decode a != oddBit (9*m+r-1))
    simpa only [gain,full,show mask true = 1 from rfl,Int.one_mul] using smallGain plan room
  have scale (v : Weight) :
      sumPairs m (fun x y => 3*v x y) = 3*sumPairs m v := by
    simp only [sumPairs,totalLeft]
  rw [sumConst,scale,sumSwap] at lo
  rw [totalLeft,totalConst,Int.mul_comm (coins.length : Int)] at hi
  have len : 0 < coins.length := List.length_pos_iff.mpr ok.1
  have sz := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)
  have pos := Int.mul_pos (Int.ofNat_lt.mpr sz) (Int.ofNat_lt.mpr len)
  omega

theorem parityBits {l : List (Reader S Bool)} (hp : 0 < p) (ok : Solves l m r p oddBit) :
    m ≤ (2*p-1)*S+3 := memory hp ok id (fun _ => rfl)

theorem exactBits {l : List (Reader S Nat)} (hp : 0 < p) (ok : Solves l m r p id) :
    m ≤ (2*p-1)*S+3 := memory hp ok oddBit (fun _ => rfl)

theorem linear {n : Nat} (big : 94 ≤ n) (hp : 0 < p)
    (ok : Solves coins (n/12) (n%12) p target)
    (decode : A → Bool) (recover : ∀ d, decode (target d) = oddBit d) :
    n ≤ 48*p*S := by
  have h := memory hp ok decode recover
  have le := Nat.mul_le_mul_right S (show 2*p-1 ≤ 2*p by omega)
  rw [Nat.mul_assoc] at le
  rw [Nat.mul_assoc]
  omega

#print axioms memory
#print axioms parityBits
#print axioms exactBits
#print axioms linear
end Diameter

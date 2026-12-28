import Walsh

namespace Diameter
open Discrepancy

abbrev State (S : Nat) := Fin (2^S)
abbrev Message (S : Nat) := Bits → Bits → State S
def branch {S : Nat} (c : Game) (msg : Message S) (i : Nat) : Game :=
  fun x y => c x y && (msg x y).val == i

def full : Game := fun _ _ => true

variable {m S k : Nat} {c u : Game}

theorem rectBranch (hc : Rect c) {msg : Message S} {i : Nat}
    (test : Rect (fun x y => (msg x y).val == i)) : Rect (branch c msg i) := by
  obtain ⟨a,b,h⟩ := hc
  obtain ⟨s,t,e⟩ := test
  refine ⟨fun x => a x && s x,fun y => b y && t y,?_⟩
  intro x y
  simp only [branch,h,e]
  ac_rfl

theorem sumSwap {A : Type} (m : Nat) (l : List A) (v : A → Weight) :
    sumPairs m (fun x y => total l (fun a => v a x y)) =
    total l (fun a => sumPairs m (v a)) := by
  unfold sumPairs
  simp only [interchange (words m) l]

theorem sumConst (m : Nat) (a : Int) :
    sumPairs m (fun _ _ => a) = (((2^m)*(2^m) : Nat) : Int)*a := by
  simp only [sumPairs,totalConst,wordLen,Int.ofNat_mul,Int.mul_assoc]

/-- Partition a weighted sum by the next state, including unreachable states. -/
theorem partition (m : Nat) (c : Game) (msg : Message S) (w : Nat → Weight) :
    sumPairs m (fun x y => mask (c x y) * w (msg x y).val x y) =
    total (List.range (2^S)) (fun i =>
      sumPairs m (fun x y => mask (branch c msg i x y) * w i x y)) := by
  rw [← sumSwap]
  congr 1
  funext x y
  let v := fun i => mask (c x y) * w i x y
  refine (chooseOne (msg x y).isLt v).symm.trans ?_
  apply congrTotal; intro i _
  by_cases e : (msg x y).val = i <;> simp [branch,mask,v,e]

theorem areas (m : Nat) (c : Game) (msg : Message S) :
    area m c = total (List.range (2^S)) (fun i => area m (branch c msg i)) := by
  simpa only [area,Int.mul_one] using partition m c msg (fun _ _ _ => 1)

theorem gains (m : Nat) (c : Game) (msg : Message S) (child : Nat → Game) :
    gain m c (fun x y => child (msg x y).val x y) =
    total (List.range (2^S)) (fun i => gain m (branch c msg i) (child i)) :=
  partition m c msg (fun i x y => phase m x y * sign (child i x y))

/-- At a fixed transcript each message test must factor into a row test
    and a column test. The final local readout is free. -/
inductive Plan (S : Nat) : Nat → Game → Prop
  | finish (out : Bits → Bool) : Plan S 0 (fun _ y => out y)
  | send {k} (msg : Message S) (child : Nat → Game)
      (legal : ∀ i, Rect (fun x y => (msg x y).val == i))
      (rest : ∀ i, Plan S k (child i)) :
      Plan S (k+1) (fun x y => child (msg x y).val x y)

theorem count (p : Plan S k u) (hc : Rect c) (m : Nat) :
    gain m c u * gain m c u ≤ ((2^(k*S) : Nat) : Int) * (((2^m : Nat) : Int) * area m c) := by
  induction p generalizing c with
  | finish out =>
    simpa only [Nat.zero_mul,Nat.pow_zero,Int.ofNat_one,Int.one_mul]
      using leaf hc m out
  | @send k msg child legal rest ih =>
    rw [gains]
    apply Int.le_trans (cauchy _ _)
    have lim := mono (xs := List.range (2^S))
      (fun i _ => ih i (rectBranch hc (legal i)))
    rw [totalLeft,totalLeft,← areas] at lim
    rw [List.length_range,Nat.succ_mul,Nat.add_comm (k*S),Nat.pow_add,Int.ofNat_mul,
      Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left lim (Int.ofNat_le.mpr (Nat.zero_le (2^S)))

theorem smallGain (p : Plan S k u) (room : k*S+4 ≤ m) :
    4 * gain m full u ≤ (((2^m)*(2^m) : Nat) : Int) := by
  have h := count p (c := full) ⟨fun _ => true,fun _ => true,fun _ _ => rfl⟩ m
  have e : area m full = (((2^m)*(2^m) : Nat) : Int) := by
    simp only [area,full,show mask true = 1 from rfl,sumConst,Int.mul_one]
  rw [e] at h
  have pow : 16 * 2^(k*S) ≤ 2^m := by
    rw [Nat.mul_comm,show 16 = 2^4 from rfl,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) room
  apply upper (by omega)
  rw [sqMul]
  have step := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ sq 4 by decide)
  apply Int.le_trans step
  rw [← Int.mul_assoc,← Int.mul_assoc]
  unfold sq
  apply Int.mul_le_mul_of_nonneg_right _ (by omega)
  rw [Int.ofNat_mul]
  apply Int.mul_le_mul_of_nonneg_right _ (by omega)
  have cast := Int.ofNat_le.mpr pow
  rw [Int.ofNat_mul] at cast
  exact cast

#print axioms count
#print axioms smallGain
end Diameter

import DiameterLists
import Protocol

namespace Diameter
open Discrepancy

def oddBit (n : Nat) := decide (n%2 = 1)
def phase (m : Nat) (x y : Bits) := sign (oddBit (hits m x y))

theorem phaseStep (m : Nat) (a b : Bool) (x y : Bits) :
    phase (m+1) (a::x) (b::y) = sign (a && b) * phase m x y := by
  simp only [phase,hits,List.headD_cons,List.tail_cons]
  cases a <;> cases b <;> simp [oddBit,sign] <;> split <;> split <;> omega

def transform (m : Nat) (g : Bits → Int) (x : Bits) :=
  total (words m) (fun y => phase m x y * g y)

theorem transformStep (m : Nat) (a : Bool) (g : Bits → Int) (x : Bits) :
    transform (m+1) g (a::x) =
      transform m (fun y => g (false::y)) x +
      sign a * transform m (fun y => g (true::y)) x := by
  simp only [transform,words,totalAppend,totalMap,phaseStep,Bool.and_false,
    Bool.and_true,show sign false = 1 from rfl,Int.one_mul,Int.mul_assoc,totalLeft]

theorem butterfly (u v : Int) :
    (u+v)*(u+v) + (u-v)*(u-v) = 2*(u*u+v*v) := by
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub]
  omega

/-- Orthogonality of the inner product signs, in sum-of-squares form. -/
theorem parseval (m : Nat) (g : Bits → Int) :
    total (words m) (fun x => transform m g x * transform m g x) =
      ((2^m : Nat) : Int) * total (words m) (fun y => g y * g y) := by
  induction m generalizing g with
  | zero => simp [transform,words,total,phase,hits,oddBit,sign]
  | succ m ih =>
    let l := fun y => g (false::y)
    let r := fun y => g (true::y)
    have step (x : Bits) :
        transform (m+1) g (false::x) * transform (m+1) g (false::x) +
        transform (m+1) g (true::x) * transform (m+1) g (true::x) =
        2 * (transform m l x * transform m l x + transform m r x * transform m r x) := by
      simp only [transformStep,show sign false = 1 from rfl,show sign true = -1 from rfl,
        Int.one_mul,Int.neg_mul,← Int.sub_eq_add_neg]
      exact butterfly _ _
    simp only [words,totalAppend,totalMap]
    rw [← totalAdd]
    simp only [step,totalLeft,totalAdd,ih,l,r,Nat.pow_succ,Int.ofNat_mul]
    rw [← Int.mul_add,← Int.mul_assoc,Int.mul_comm 2]
    rfl

theorem selectTotal (xs : List Bits) (a : Bits → Bool) (f : Bits → Int) :
    total xs (fun x => mask (a x)*f x) = total (xs.filter a) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases b : a x <;> simp [total,mask,b,List.filter,← ih]

theorem mass (xs : List Bits) (a : Bits → Bool) :
    total xs (fun x => mask (a x)) = ((xs.filter a).length : Int) := by
  simpa [totalConst] using selectTotal xs a (fun _ => 1)

theorem selectedSquares (xs : List Bits) (a : Bits → Bool) (f : Bits → Int) :
    total (xs.filter a) (fun x => f x * f x) ≤ total xs (fun x => f x * f x) := by
  rw [← selectTotal]
  apply mono; intro x _
  cases a x <;> simp [mask,nonnegative]

abbrev Game := Bits → Bits → Bool
abbrev Weight := Bits → Bits → Int
def sumPairs (m : Nat) (w : Weight) :=
  total (words m) (fun x => total (words m) (w x))
def area (m : Nat) (c : Game) := sumPairs m (fun x y => mask (c x y))
def gain (m : Nat) (c u : Game) :=
  sumPairs m (fun x y => mask (c x y) * (phase m x y * sign (u x y)))

def Rect (c : Game) := ∃ a b : Bits → Bool, ∀ x y, c x y = (a x && b y)

/-- In a leaf Bob may still use his whole input. His output sign is
    absorbed in the column weights, so no answer bit needs to be sent. -/
theorem leaf {c : Game} (hc : Rect c) (m : Nat) (out : Bits → Bool) :
    let z := gain m c (fun _ y => out y)
    z*z ≤ ((2^m : Nat) : Int) * area m c := by
  obtain ⟨a,b,h⟩ := hc
  let g := fun y => mask (b y) * sign (out y)
  have norm : total (words m) (fun y => g y * g y) = ((words m).filter b).length := by
    rw [← mass]
    apply congrTotal; intro y _
    dsimp only [g]
    cases b y <;> cases out y <;> decide
  have size : area m c = (((words m).filter a).length : Int) * ((words m).filter b).length := by
    simp only [area,sumPairs,h,maskAnd,totalLeft,totalRight,mass]
  have eq : gain m c (fun _ y => out y) = total ((words m).filter a) (transform m g) := by
    rw [← selectTotal]
    apply congrTotal; intro x _
    unfold transform
    rw [← totalLeft]
    apply congrTotal; intro y _
    simp only [h,maskAnd,g]
    ac_rfl
  dsimp only
  rw [eq,size]
  apply Int.le_trans (cauchy _ _)
  have bound := selectedSquares (words m) a (transform m g)
  rw [parseval,norm] at bound
  rw [Int.mul_left_comm ((2^m : Nat) : Int)]
  exact Int.mul_le_mul_of_nonneg_left bound (by omega)

#print axioms parseval
#print axioms leaf
end Diameter

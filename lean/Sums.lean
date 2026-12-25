import Std

namespace Discrepancy

/- Integer counting measure, including multiplicities. -/
def total {A : Type} (xs : List A) (f : A → Int) : Int :=
  match xs with
  | [] => 0
  | x::ys => f x + total ys f

variable {A B : Type}

theorem congrTotal {xs : List A} {f g : A → Int} (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [total,total,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem mono {xs : List A} {f g : A → Int} (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    exact Int.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem totalAdd (xs : List A) (f g : A → Int) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [total,ih]; omega

theorem totalSub (xs : List A) (f g : A → Int) :
    total xs (fun a => f a - g a) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [total,ih]; omega

theorem totalConst (xs : List A) (v : Int) :
    total xs (fun _ => v) = (xs.length : Int)*v := by
  induction xs with
  | nil => simp [total]
  | cons a l ih => simp only [total,ih,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]; omega

theorem totalLeft (xs : List A) (v : Int) (f : A → Int) :
    total xs (fun a => v * f a) = v * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a l ih => simp only [total,ih,Int.mul_add]

theorem totalRight (xs : List A) (v : Int) (f : A → Int) :
    total xs (fun a => f a * v) = total xs f * v := by
  induction xs with
  | nil => simp [total]
  | cons a l ih => simp only [total,ih,Int.add_mul]

theorem interchange (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total,totalConst]
  | cons a l ih => simp only [total,ih,totalAdd]

theorem totalAppend (xs ys : List A) (f : A → Int) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a l ih => simp only [List.cons_append,total,ih]; omega

theorem totalMap (xs : List A) (g : A → B) (f : B → Int) :
    total (xs.map g) f = total xs (fun a => f (g a)) := by
  induction xs <;> simp_all [total]

def product (xs : List A) (ys : List B) := xs.flatMap (fun a => ys.map (Prod.mk a))

theorem productLength (xs : List A) (ys : List B) :
    (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [product]
  | cons a l ih => simp [product] at ih ⊢; rw [ih,Nat.succ_mul]; omega

theorem totalProduct (xs : List A) (ys : List B) (f : A × B → Int) :
    total (product xs ys) f = total xs (fun a => total ys (fun b => f (a,b))) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    unfold product at ih ⊢
    rw [List.flatMap_cons,totalAppend,totalMap,ih]
    rfl

theorem squareSum (xs : List A) (f : A → Int) :
    total xs f * total xs f = total (product xs xs) (fun p => f p.1 * f p.2) := by
  rw [totalProduct]
  simp only [totalLeft,totalRight]

theorem nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa [Int.neg_mul,Int.mul_neg] using this

/- Pairwise squared differences, avoiding division even for an empty list. -/
theorem cauchy (xs : List A) (f : A → Int) :
    total xs f * total xs f ≤ (xs.length : Int) * total xs (fun x => f x * f x) := by
  have h : total xs (fun _ => (0 : Int)) ≤
      total xs (fun x => total xs (fun y =>
        (f x-f y)*(f x-f y))) := by
    apply mono
    intro x _
    rw [← show total xs (fun _ => (0:Int)) = 0 by simp [totalConst]]
    exact mono (fun _ _ => nonnegative _)
  have aux (x y : Int) : (x-y)*(x-y) = x*x - x*y - y*x + y*y := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]; omega
  simp only [aux,totalAdd,totalSub,totalConst,totalLeft,totalRight,Int.mul_zero] at h
  omega

def mask (p : Bool) : Int := if p then 1 else 0

theorem masked (xs : List A) (b : A → Bool) (f : A → Int) :
    let s := total xs (fun x => mask (b x) * f x)
    s*s ≤ (xs.length : Int) * total xs (fun x => f x*f x) := by
  apply Int.le_trans (cauchy _ _)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  apply mono
  intro x _
  cases b x <;> simp [mask,nonnegative]

end Discrepancy

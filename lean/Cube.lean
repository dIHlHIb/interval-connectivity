import Sums

namespace Discrepancy

variable {A B C : Type}

def yes {X Y : Type} (_ : X) (_ : Y) := true

def score (xs : List A) (ys : List B) (zs : List C) (f : A → B → Bool)
    (g : B → C → Bool) (h : C → A → Bool) (w : A → B → C → Int) :=
  total (product xs ys) fun p => mask (f p.1 p.2) *
    total zs (fun z => mask (g p.2 z) * mask (h z p.1) * w p.1 p.2 z)

def double (w : A → B → C → Int) (p : C × C) (x : A) (y : B) :=
  w x y p.1 * w x y p.2

theorem maskAnd (a b : Bool) : mask (a && b) = mask a * mask b := by
  cases a <;> cases b <;> decide

/- One Cauchy step removes the xy mask and duplicates z. Rotate the
variables so that the next step removes the mask on the next pair. -/
theorem eliminate (xs : List A) (ys : List B) (zs : List C) (f : A → B → Bool)
    (g : B → C → Bool) (h : C → A → Bool) (w : A → B → C → Int) :
    score xs ys zs f g h w * score xs ys zs f g h w ≤
      ((xs.length:Int)*ys.length) * score (product zs zs) xs ys
        (fun p x => h p.1 x && h p.2 x) yes (fun y p => g y p.1 && g y p.2) (double w) := by
  unfold score
  apply Int.le_trans (masked _ _ _)
  rw [productLength,Int.ofNat_mul]
  apply (show ∀ u v : Int, u = v → u ≤ v by intro u v e; rw [e]; exact Int.le_refl _)
  congr 1
  simp only [squareSum]
  rw [interchange]
  rw [totalProduct (product zs zs) xs]
  apply congrTotal
  intro p _
  rw [totalProduct]
  apply congrTotal
  intro x _
  rw [← totalLeft]
  apply congrTotal
  intro y _
  simp only [yes,show mask true = 1 from rfl,maskAnd,Int.one_mul,double]
  ac_rfl

abbrev Bits := List Bool

def alphabet : List Bool := [false,true]

def words : Nat → List Bits
  | 0 => [[]]
  | m+1 => (words m).map (false :: ·) ++ (words m).map (true :: ·)

theorem wordLen (m : Nat) : (words m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

theorem wordSize {m : Nat} {x : Bits} (h : x ∈ words m) : x.length = m := by
  induction m generalizing x with
  | zero => simp [words] at h; simp [h]
  | succ m ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> simp [ih ha]

def sign (b : Bool) : Int := if b then -1 else 1

def chi : Bits → Bits → Bits → Int
  | a::x,b::y,c::z => sign (a && b && c) * chi x y z
  | _,_,_ => 1

def volume (xs : List A) (ys : List B) (zs : List C) (w : A → B → C → Int) :=
  total xs fun x => total ys fun y => total zs (w x y)

def pairs (m : Nat) := product (words m) (words m)
def cube (m : Nat) := volume (pairs m) (pairs m) (pairs m) (double (double (double chi)))

def prepend (b : Bool × Bool) (v : Bits × Bits) := (b.1::v.1,b.2::v.2)
def heads := product alphabet alphabet

theorem splitPairs (m : Nat) (f : Bits × Bits → Int) :
    total (pairs (m+1)) f =
      total heads (fun b => total (pairs m) (fun v => f (prepend b v))) := by
  simp only [pairs,heads,alphabet,totalProduct,words,totalAppend,totalMap,total,prepend,
    totalAdd,Int.add_zero]
  ac_rfl

def atom (x y z : Bool) := sign (x && y && z)
def corners := double (double (double atom))

theorem oneCube : volume heads heads heads corners = 48 := by decide +kernel

theorem cubeFactor (a b c : Bool × Bool) (x y z : Bits × Bits) :
    double (double (double chi)) (prepend a x) (prepend b y) (prepend c z) =
    corners a b c * double (double (double chi)) x y z := by
  simp only [double,prepend,corners,atom,chi]
  ac_rfl


theorem cubeEval (m : Nat) : cube m = ((48^m : Nat) : Int) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have step : cube (m+1) = volume heads heads heads corners * cube m := by
      unfold cube volume
      simp only [splitPairs,cubeFactor,totalLeft,totalRight]
    rw [step,oneCube,ih,Nat.pow_succ,Int.ofNat_mul,Int.mul_comm]
    rfl

theorem trivialMasks (xs : List A) (ys : List B) (zs : List C) (w : A → B → C → Int) :
    score xs ys zs yes yes yes w = volume xs ys zs w := by
  simp only [score,totalProduct,yes,show mask true = 1 from rfl,Int.one_mul,volume]

end Discrepancy

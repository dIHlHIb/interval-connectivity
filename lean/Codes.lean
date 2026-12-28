import Switch

namespace Encoding
open StreamGraph Discrepancy Differences

variable {α β : Type}

def copies (l : List α) : Nat → List α
  | 0 => []
  | k+1 => l ++ copies l k

theorem copyLen (l : List α) (n : Nat) :
    (copies l n).length = n*l.length := by
  induction n <;> simp_all [copies,Nat.succ_mul,Nat.add_comm]

theorem copyMap (g : α → β) (l : List α) (n : Nat) :
    (copies l n).map g = copies (l.map g) n := by
  induction n <;> simp_all [copies]

theorem copyPerm {l r : List α} (e : l.Perm r) (n : Nat) :
    (copies l n).Perm (copies r n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact e.append ih

theorem copyAdd (l : List α) (a b : Nat) :
    copies l (a+b) = copies l a ++ copies l b := by
  induction a <;> simp_all [copies,Nat.succ_add]

def shape (l : List Column) (n r : Nat) :=
  copies (core true ++ l) r ++ copies (core false ++ l) (n-r)

theorem sizeShape (l : List Column) {n r : Nat} (hr : r ≤ n) :
    (shape l n r).length = n*(4+l.length) := by
  simp only [shape,List.length_append,copyLen,show (core true).length = 4 from rfl,
    show (core false).length = 4 from rfl,← Nat.add_mul,Nat.add_sub_of_le hr]

theorem hitsShape (l : List Column) (hl : triangles l = 0) (n r : Nat) :
    triangles (shape l n r) = r := by
  have aux (s : List Column) (k : Nat) : triangles (copies s k) = k*triangles s := by
    induction k <;> simp_all [copies,triangles,join,Nat.succ_mul,Nat.add_comm]
  simp [shape,join,aux,hl,show triangles (core true) = 1 from rfl,
    show triangles (core false) = 0 from rfl]

theorem combineShapes (l : List Column) {n r : Nat} (hr : r ≤ n) (h : Nat) (b : Bool) :
    (shape l n r ++ copies (core b ++ l) h).Perm
      (shape l (n+h) (if b then r+h else r)) := by
  cases b
  · simp only [shape,Bool.false_eq_true,if_false,
      show n+h-r=n-r+h by omega,copyAdd,List.append_assoc]
    exact .refl _
  · simp only [shape,if_true,show n+h-(r+h)=n-r by omega,copyAdd,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

def More (l : List Column) (a : Nat) (w : Net) (t : Bits → Bits → Bits → Nat) :=
  ∀ x y z, t x y z ≤ a ∧ (w.map (read x y z)).Perm (shape l a (t x y z))

variable {l : List Column} {a : Nat} {w : Net} {t : Bits → Bits → Bits → Nat}

theorem addBlock (hw : More l a w t) {f : Game} (p : Codes l f) (h : Nat) :
    ∃ v, More l (a+h) v (fun x y z => if f x y z then t x y z+h else t x y z) := by
  obtain ⟨u,e⟩ := p
  refine ⟨w ++ copies u h,?_⟩
  intro x y z
  obtain ⟨ht,eq⟩ := hw x y z
  rw [List.map_append,copyMap]
  exact ⟨by dsimp only; split <;> omega,(eq.append (copyPerm (e x y z) h)).trans
    (combineShapes _ ht _ _)⟩

def regular (G : List Column → Int) := ∀ l r, List.Perm l r → G l = G r

inductive Expense (G : List Column → Int) (m : Nat) : Nat → Weight → Prop
  | basic (ws : Net) (len : ws.length = m) :
      Expense G m 0 (fun x y z => G (ws.map (read x y z)))
  | sub {j : Nat} {u v : Weight} (hu : Expense G m j u) (hv : Expense G m j v) :
      Expense G m (j+1) (fun x y z => u x y z - v x y z)

def coeff : Nat → Game
  | 0,_,_,_ => false
  | n+1,x,y,z => (head x && head y && head z) ^^ coeff n x.tail y.tail z.tail

theorem bit_eq (n : Nat) (b : Bool) (x y z : Bits) :
    bit n b x y z = (b ^^ coeff n x y z) := by
  induction n generalizing b x y z with
  | zero => simp [bit,coeff]
  | succ n ih => rw [bit,ih,coeff,Bool.xor_assoc]

theorem splitBit (n k : Nat) (x y z : Bits) :
    coeff (n+k) x y z = (coeff n x y z ^^ coeff k (x.drop n) (y.drop n) (z.drop n)) := by
  induction n generalizing x y z with
  | zero => simp [coeff]
  | succ n ih =>
    rw [Nat.succ_add,coeff,ih,coeff,Bool.xor_assoc]
    simp only [← List.drop_one,List.drop_drop,Nat.add_comm 1]

theorem chi_eq {x y z : Bits} {n : Nat} (hx : x.length = n)
    (hy : y.length = n) (hz : z.length = n) :
    chi x y z = sign (coeff n x y z) := by
  induction n generalizing x y z with
  | zero =>
    simp only [List.length_eq_zero_iff] at hx hy hz
    subst x; subst y; subst z; rfl
  | succ n ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
    cases y with
    | nil => contradiction
    | cons b y =>
    cases z with
    | nil => contradiction
    | cons c z =>
    simp only [List.length_cons,Nat.succ.injEq] at hx hy hz
    rw [chi,ih hx hy hz,coeff]
    simp only [head,List.headD_cons,List.tail_cons]
    cases a && b && c <;> cases coeff n x y z <;> decide

end Encoding

import Correlation

namespace Discrepancy

abbrev Game := Bits → Bits → Bits → Bool
abbrev Weight := Bits → Bits → Bits → Int

def allSum (m : Nat) (w : Weight) := volume (words m) (words m) (words m) w

theorem allLeft (m : Nat) (a : Int) (w : Weight) :
    allSum m (fun x y z => a * w x y z) = a * allSum m w := by
  simp only [allSum,volume,totalLeft]

theorem allMono {m : Nat} {w v : Weight}
    (h : ∀ x y z, x.length = m → y.length = m → z.length = m → w x y z ≤ v x y z) :
    allSum m w ≤ allSum m v := by
  apply mono; intro x hx
  apply mono; intro y hy
  apply mono; intro z hz
  exact h x y z (wordSize hx) (wordSize hy) (wordSize hz)

theorem allConst (m : Nat) (a : Int) : allSum m (fun _ _ _ => a) = (space m : Int)*a := by
  simp only [allSum,volume,totalConst,wordLen,space,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,
    Int.ofNat_mul,Int.mul_assoc]

theorem allTotal {A : Type} (m : Nat) (l : List A) (v : A → Weight) :
    allSum m (fun x y z => total l (fun a => v a x y z)) = total l (fun a => allSum m (v a)) := by
  unfold allSum volume
  simp only [interchange (words m) l]

/- A transcript condition is an intersection of three pair tests.
Each individual message is determined by one such pair for any fixed
preceding transcript. -/
def Cylinder (r : Game) := ∃ f g h : Test, ∀ x y z, r x y z = (f x y && g y z && h z x)

def restrict (r t : Game) : Game := fun x y z => r x y z && t x y z
def everyone : Game := fun _ _ _ => true

theorem universal : Cylinder everyone := ⟨yes,yes,yes,fun _ _ _ => rfl⟩

theorem Cylinder.meet {r t : Game} (hr : Cylinder r) (ht : Cylinder t) :
    Cylinder (restrict r t) := by
  obtain ⟨a,b,c,p⟩ := hr
  obtain ⟨d,e,f,q⟩ := ht
  refine ⟨fun x y => a x y && d x y, fun y z => b y z && e y z,
    fun z x => c z x && f z x,?_⟩
  intro x y z
  rw [restrict,p,q]
  dsimp only
  ac_rfl

def value (r u : Game) : Weight :=
  fun x y z => mask (r x y z) * (sign (u x y z) * chi x y z)

theorem leafScore {r : Game} (hr : Cylinder r) (b : Bool) (m : Nat) :
    ∃ f g h, allSum m (value r (fun _ _ _ => b)) = sign b * corr m f g h := by
  obtain ⟨f,g,h,p⟩ := hr
  refine ⟨f,g,h,?_⟩
  unfold allSum volume corr score
  rw [totalProduct,← totalLeft]
  apply congrTotal; intro x _
  rw [← totalLeft]
  apply congrTotal; intro y _
  rw [← totalLeft,← totalLeft]
  apply congrTotal; intro z _
  simp only [value,p,maskAnd]
  ac_rfl

/- A public decision tree sending one S-bit message per node.
Children outside the range of possible messages are irrelevant. -/
inductive Plan (S : Nat) : Nat → Game → Prop
  | answer (b : Bool) : Plan S 0 (fun _ _ _ => b)
  | send {k} (msg : Bits → Bits → Bits → Fin (2^S)) (child : Nat → Game)
      (legal : ∀ i, Cylinder (fun x y z => (msg x y z).val == i))
      (rest : ∀ i, Plan S k (child i)) :
      Plan S (k+1) (fun x y z => child (msg x y z).val x y z)

theorem chooseOne {i n : Nat} (hi : i < n) (v : Nat → Int) :
    total (List.range n) (fun j => if i = j then v j else 0) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,totalAppend,total,total]
    by_cases eq : i = n
    · subst i
      have e : total (List.range n) (fun j => if n = j then v j else 0) =
          total (List.range n) (fun _ => 0) := by
        apply congrTotal
        intro j hj
        rw [List.mem_range] at hj
        rw [if_neg (by omega)]
      rw [e,totalConst,if_pos rfl]
      omega
    · rw [if_neg eq,ih (by omega)]
      omega

theorem branchSum {S : Nat} (m : Nat) (r : Game)
    (msg : Bits → Bits → Bits → Fin (2^S)) (child : Nat → Game) :
    allSum m (value r (fun x y z => child (msg x y z).val x y z)) =
    total (List.range (2^S)) (fun i => allSum m
      (value (restrict r (fun x y z => (msg x y z).val == i)) (child i))) := by
  rw [← allTotal]
  congr 1
  funext x y z
  let v := fun i => value r (child i) x y z
  refine (chooseOne (msg x y z).isLt v).symm.trans ?_
  apply congrTotal
  intro i _
  by_cases e : (msg x y z).val = i <;> simp [e,v,value,restrict,mask]

theorem planBound {S k m L : Nat} {u r : Game} (t : Plan S k u) (hr : Cylinder r)
    (room : 24*(L+2) ≤ m) :
    ((2^(L+2) : Nat) : Int) * allSum m (value r u) ≤
      ((2^(k*S) : Nat) : Int) * space m := by
  induction t generalizing r with
  | answer b =>
    obtain ⟨f,g,h,e⟩ := leafScore hr b m
    rw [e,Nat.zero_mul,Nat.pow_zero,Int.ofNat_one,Int.one_mul]
    exact discrepancy room f g h b
  | @send k msg child legal rest ih =>
    rw [branchSum,← totalLeft]
    have upperSum := mono (xs := List.range (2^S)) (fun i _ =>
      ih i (hr.meet (legal i)))
    rw [totalConst,List.length_range] at upperSum
    rw [Nat.succ_mul,Nat.add_comm (k*S) S,Nat.pow_add 2 S (k*S),Int.ofNat_mul,Int.mul_assoc]
    exact upperSum

theorem quarter {S k m : Nat} {u : Game} (t : Plan S k u) (room : 24*(k*S+2) ≤ m) :
    4 * allSum m (fun x y z => sign (u x y z) * chi x y z) ≤ space m := by
  have h := planBound t universal room
  rw [Nat.pow_add,Int.ofNat_mul,Int.mul_assoc] at h
  have eval : value everyone u = fun x y z => sign (u x y z) * chi x y z := by
    funext x y z; simp [value,everyone,mask]
  rw [eval] at h
  exact Int.le_of_mul_le_mul_left h (by have := Nat.two_pow_pos (k*S); omega)

#print axioms quarter
end Discrepancy

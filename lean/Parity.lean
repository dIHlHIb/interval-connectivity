import Protocol
import Results

namespace StreamGraph

open Discrepancy

/- Use the three independent input strings as columns. Missing bits
outside the domain of the sum are immaterial. -/
def columns : Nat → Bits → Bits → Bits → List Column
  | 0,_,_,_ => []
  | m+1,x,y,z => (x.headD false,y.headD false,z.headD false) ::
      columns m x.tail y.tail z.tail

theorem lengthColumns (m : Nat) (x y z : Bits) : (columns m x y z).length = m := by
  induction m generalizing x y z <;> simp_all [columns]

theorem observations (m : Nat) (x y z : Bits) :
    (columns m x y z).map (view 0) = (columns m x y []).map (view 0) ∧
    (columns m x y z).map (view 1) = (columns m [] y z).map (view 1) ∧
    (columns m x y z).map (view 2) = (columns m x [] z).map (view 2) := by
  induction m generalizing x y z with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih x.tail y.tail z.tail
    simp only [columns,List.map_cons,List.tail_nil,a,b,c]
    exact ⟨rfl,rfl,rfl⟩

def gip (cs : List Column) := decide (triangles cs % 2 = 1)

theorem signHit (v : Bool) (t : Nat) :
    sign v * sign (decide (t%2 = 1)) = sign (decide (((if v then 1 else 0)+t)%2 = 1)) := by
  cases v
  · simp [sign]
  · by_cases h : t%2 = 1
    · have ne : (1+t)%2 ≠ 1 := by omega
      simp [sign,h,ne]
    · have e : (1+t)%2 = 1 := by omega
      simp [sign,h,e]

theorem signColumns {m : Nat} {x y z : Bits}
    (hx : x.length = m) (hy : y.length = m) (hz : z.length = m) :
    chi x y z = sign (gip (columns m x y z)) := by
  induction m generalizing x y z with
  | zero =>
    simp only [List.length_eq_zero_iff] at hx hy hz
    subst x; subst y; subst z; rfl
  | succ m ih =>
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
    rw [chi,ih hx hy hz]
    simp only [columns,List.headD_cons,List.tail_cons,gip,triangles,hit]
    exact signHit _ _

variable {S : Nat}

def restore (i : Nat) : State S :=
  if h : i < 2^S then ⟨i,h⟩ else ⟨0,Nat.two_pow_pos S⟩

theorem restoreVal (v : State S) : restore v.val = v := by
  simp [restore,v.isLt]

/- Start the proof from a continuation after the final state. Each
additional pass inserts exactly three public messages before it. -/
theorem passPlan (step : Step S) (init : State S) (pad m p k : Nat)
    (after : State S → Game) (valid : ∀ v, Plan S k (after v)) :
    Plan S (3*p+k) (fun x y z =>
      after (passes step init (stream (columns m x y z) pad) p) x y z) := by
  induction p generalizing k after with
  | zero => simpa [passes] using valid init
  | succ p ih =>
    let msg0 := fun (s : State S) (x y z : Bits) => (rows (columns m x y z) pad 0).foldl (step p) s
    let msg1 := fun (s : State S) (x y z : Bits) => (rows (columns m x y z) pad 1).foldl (step p) s
    let msg2 := fun (s : State S) (x y z : Bits) => (rows (columns m x y z) pad 2).foldl (step p) s
    have last (v : State S) : Plan S (k+1)
        (fun x y z => after (msg2 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg2 v x y z).val == i) := by
        refine ⟨yes,yes,fun z x => (msg2 v x [] z).val == i,?_⟩
        intro x y z
        simp only [msg2,rows,(observations m x y z).2.2,yes,Bool.true_and]
      simpa only [restoreVal] using
        (Plan.send (msg2 v) (fun i => after (restore i)) legal (fun _ => valid _))
    let lastGame := fun v x y z => after (msg2 v x y z) x y z
    have mid (v : State S) : Plan S (k+2)
        (fun x y z => lastGame (msg1 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg1 v x y z).val == i) := by
        refine ⟨yes,fun y z => (msg1 v [] y z).val == i,yes,?_⟩
        intro x y z
        simp only [msg1,rows,(observations m x y z).2.1,yes,Bool.true_and,Bool.and_true]
      simpa only [restoreVal] using
        (Plan.send (msg1 v) (fun i => lastGame (restore i)) legal (fun _ => last _))
    let midGame := fun v x y z => lastGame (msg1 v x y z) x y z
    have start (v : State S) : Plan S (k+3)
        (fun x y z => midGame (msg0 v x y z) x y z) := by
      have legal (i : Nat) : Cylinder (fun x y z => (msg0 v x y z).val == i) := by
        refine ⟨fun x y => (msg0 v x y []).val == i,yes,yes,?_⟩
        intro x y z
        simp only [msg0,rows,(observations m x y z).1,yes,Bool.and_true]
      simpa only [restoreVal] using
        (Plan.send (msg0 v) (fun i => midGame (restore i)) legal (fun _ => mid _))
    rw [show 3*(p+1)+k = 3*p+(k+3) by omega]
    simp only [passes,stream,List.foldl_append]
    exact ih _ _ start


/- Each correct answer contributes +1, each wrong answer −1. -/
theorem errorScore (xs : List Bool) (b : Bool) :
    total xs (fun x => sign x * sign b) =
      (xs.length : Int) - 2*((xs.filter (fun x => x != b)).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,ih,List.length_cons,Int.ofNat_succ]
    cases x <;> cases b <;> simp [sign,List.filter,Int.ofNat_succ] <;> omega

def prediction (m pad p : Nat) (r : Run S) : Game :=
  fun x y z => !(r.readout (passes r.transition r.initial (stream (columns m x y z) pad) p))

theorem deterministic (m pad p : Nat) (r : Run S) : Plan S (3*p) (prediction m pad p r) :=
  passPlan r.transition r.initial pad m p 0 (fun v _ _ _ => !(r.readout v))
    (fun _ => .answer _)

def gain (m pad p : Nat) (r : Run S) : Weight :=
  fun x y z => sign (prediction m pad p r x y z) * chi x y z

/- Worst-case guarantee on the image of the construction. Each input
is a path and disjoint triangles, with its complete lists in batch order. -/
def ParitySolver (coins : List (Run S)) (m pad p : Nat) :=
  coins ≠ [] ∧ ∀ cs : List Column, cs.length = m →
    errorThird (answers coins (stream cs pad) p) (decide ((triangles cs+1)%2 = 1))

variable {coins : List (Run S)} {m pad p : Nat}

theorem pointwise (ok : ParitySolver coins m pad p) {x y z : Bits}
    (hx : x.length = m) (hy : y.length = m) (hz : z.length = m) :
    (coins.length : Int) ≤ 3*total coins (fun r => gain m pad p r x y z) := by
  let cs := columns m x y z
  have good := innerProduct coins (ok.2 cs (lengthColumns _ _ _ _))
  rw [outcomes] at good
  let xs := (answers coins (stream cs pad) p).map Bool.not
  have score : total coins (fun r => gain m pad p r x y z) =
      total xs (fun b => sign b * sign (gip cs)) := by
    simp only [xs,answers,totalMap,gain,prediction,cs,signColumns hx hy hz]
  have len : xs.length = coins.length := by simp [xs,answers]
  change errorThird xs (gip cs) at good
  unfold errorThird at good
  rw [score,errorScore]
  omega

/- Sum first over inputs, then over fixed public coin choices. The
quarter bound for every decision tree contradicts a third on average. -/
theorem parityBits (ok : ParitySolver coins m pad p) : m < 24*(3*p*S+2) := by
  apply Nat.lt_of_not_ge
  intro room
  have lo : allSum m (fun _ _ _ => (coins.length : Int)) ≤
      allSum m (fun x y z => 3*total coins (fun r => gain m pad p r x y z)) :=
    allMono (fun _ _ _ hx hy hz => pointwise ok hx hy hz)
  rw [allConst,allLeft,allTotal] at lo
  have hi : total coins (fun r => 4*allSum m (gain m pad p r)) ≤
      total coins (fun _ => (space m:Int)) :=
    mono (fun r _ => quarter (deterministic m pad p r) room)
  rw [totalLeft,totalConst,Int.mul_comm (coins.length : Int)] at hi
  have len : 0 < coins.length := by
    have ne := ok.1
    cases coins <;> simp_all
  have sz : 0 < space m := Nat.pow_pos (Nat.two_pow_pos _)
  have pos := Int.mul_pos (show (0:Int) < space m by omega) (show (0:Int) < coins.length by omega)
  omega

theorem parityLower {n : Nat} (big : 1440 ≤ n)
    (ok : ParitySolver coins (n/15) (n%15) p) : n ≤ 2160*p*S := by
  have := parityBits ok
  rw [Nat.mul_assoc 3 p S] at this
  rw [Nat.mul_assoc]
  omega

#print axioms passPlan
#print axioms parityBits
#print axioms parityLower
end StreamGraph

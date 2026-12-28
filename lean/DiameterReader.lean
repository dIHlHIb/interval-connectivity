import TwoParty

namespace Diameter
open Discrepancy

/-- One deterministic reader for each fixed choice of coins. Passes
    start at zero. Only the state persists between rows and passes. -/
structure Reader (S : Nat) (A : Type) where
  init : State S
  step : Nat → State S → Row → State S
  readout : State S → A

variable {S m r p : Nat} {A : Type}

def run (q : Reader S A) (input : List Row) : Nat → State S
  | 0 => q.init
  | j+1 => input.foldl (q.step j) (run q input j)

def result (m r p : Nat) (q : Reader S A) (x y : Bits) :=
  q.readout (run q (stream m r x y) p)

def restore (i : Nat) : State S :=
  if h : i < 2^S then ⟨i,h⟩ else ⟨0,Nat.two_pow_pos S⟩

theorem restoreVal (s : State S) : restore s.val = s := by simp [restore,s.isLt]

theorem aliceSends {k : Nat} (a : Bits → State S) (g : State S → Game)
    (rest : ∀ s, Plan S k (g s)) :
    Plan S (k+1) (fun x y => g (a x) x y) := by
  have test (i : Nat) : Rect (fun x _ => (a x).val == i) :=
    ⟨fun x => (a x).val == i,fun _ => true,by simp⟩
  simpa only [restoreVal] using Plan.send (fun x _ => a x)
    (fun i => g (restore i)) test (fun _ => rest _)

theorem bobSends {k : Nat} (b : Bits → State S) (g : State S → Game)
    (rest : ∀ s, Plan S k (g s)) :
    Plan S (k+1) (fun x y => g (b y) x y) := by
  have test (i : Nat) : Rect (fun _ y => (b y).val == i) :=
    ⟨fun _ => true,fun y => (b y).val == i,by simp⟩
  simpa only [restoreVal] using Plan.send (fun _ y => b y)
    (fun i => g (restore i)) test (fun _ => rest _)

/-- Add two transmissions per complete pass before a continuation. -/
theorem prefixPlan (q : Reader S A) (m r p k : Nat)
    (after : State S → Game) (rest : ∀ s, Plan S k (after s)) :
    Plan S (2*p+k) (fun x y => after (run q (stream m r x y) p) x y) := by
  induction p generalizing k after with
  | zero => simpa [run] using rest q.init
  | succ p ih =>
    let a := fun s x => (rows m r x [] true).foldl (q.step p) s
    let b := fun s y => (rows m r [] y false).foldl (q.step p) s
    let mid := fun s x y => after (b (a s x) y) x y
    have next (s) : Plan S (k+2) (mid s) :=
      aliceSends (a s) (fun t x y => after (b t y) x y) (fun t => bobSends (b t) after rest)
    rw [show 2*(p+1)+k = 2*p+(k+2) by omega]
    have step (x y) : run q (stream m r x y) (p+1) =
        b (a (run q (stream m r x y) p) x) y := by
      rw [run,splitStream,List.foldl_append]
    simp only [step]
    exact ih _ _ next

/-- The last Bob batch is followed immediately by his local answer. -/
theorem simulation (q : Reader S A) (m r : Nat) (hp : 0 < p) (decode : A → Bool) :
    Plan S (2*p-1) (fun x y => decode (result m r p q x y)) := by
  cases p with
  | zero => omega
  | succ j =>
    let a := fun s x => (rows m r x [] true).foldl (q.step j) s
    let out := fun t y => decode (q.readout ((rows m r [] y false).foldl (q.step j) t))
    let last := fun s x y => out (a s x) y
    have plan (s) : Plan S 1 (last s) :=
      aliceSends (a s) (fun t _ y => out t y) (fun t => .finish (out t))
    have step (x y) : decode (result m r (j+1) q x y) =
        last (run q (stream m r x y) j) x y := by
      rw [result,run,splitStream,List.foldl_append]
    rw [show 2*(j+1)-1 = 2*j+1 by omega]
    simp only [step]
    exact prefixPlan q m r j 1 last plan

#print axioms simulation
end Diameter

import Example

namespace StreamGraph

/- The communication statement proved in Unconditional.lean. A deterministic
three-player protocol sends an S-bit message after each turn. The next
player sees a public pass number, the preceding message and only its
own two strings. Restricting a communication lower bound to these
protocols suffices. Public coins select one such deterministic protocol. -/
structure Conversation (S : Nat) where
  start : State S
  turn : Nat → Nat → State S → List (Bool × Bool) → State S
  answer : State S → Bool

variable {S p m pad n A : Nat}

def exchange (r : Conversation S) (cs : List Column) : Nat → State S
  | 0 => r.start
  | k+1 =>
    let a := r.turn k 0 (exchange r cs k) (cs.map (view 0))
    let b := r.turn k 1 a (cs.map (view 1))
    r.turn k 2 b (cs.map (view 2))

def UniqueLower (m A : Nat) : Prop :=
  ∀ (S p : Nat) (public : List (Conversation S)), public ≠ [] →
    (∀ cs : List Column, cs.length = m → triangles cs ≤ 1 →
      errorThird (public.map fun r => r.answer (exchange r cs p)) (decide (triangles cs = 0))) →
    m ≤ A*(3*p*S+1)^2

def convert (pad : Nat) (r : Run S) : Conversation S :=
  ⟨r.initial,fun k i state seen => (batch i pad seen).foldl (r.transition k) state,r.readout⟩

theorem protocolEquality (r : Run S) (cs : List Column) (pad p : Nat) :
    exchange (convert pad r) cs p = passes r.transition r.initial (stream cs pad) p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [exchange,passes,ih,stream,List.foldl_append,List.foldl_append]; rfl

def ConnectivitySolver (coins : List (Run S)) (m pad p : Nat) :=
  coins ≠ [] ∧ ∀ cs : List Column, cs.length = m → triangles cs ≤ 1 →
    ∃ answer : Bool, (answer = true ↔ Connected cs pad) ∧
      errorThird (answers coins (stream cs pad) p) answer

theorem connectivitySpace {coins : List (Run S)} (hn : 15 ≤ n) (hp : 0 < p) (hs : 0 < S)
    (hard : UniqueLower (n/15) A) (ok : ConnectivitySolver coins (n/15) (n%15) p) :
    n ≤ 30*A*(4*(p*S))^2 := by
  apply transfer hn hp hs
  apply hard S p (coins.map (convert (n%15))) (by simp [ok.1])
  intro cs len unique
  obtain ⟨answer,correct,err⟩ := ok.2 cs len unique
  have good := disjointness coins correct err
  rw [outcomes] at good
  simp only [List.map_map,Function.comp_def,protocolEquality]
  exact good

/- The same deterministic algorithm as for parity is a connectivity
algorithm on the promised family, since only hits zero and one occur. -/
theorem connectivityExample (m pad : Nat) :
    ConnectivitySolver [exampleRun] m pad (3*m) := by
  refine ⟨by simp,?_⟩
  intro cs len unique
  refine ⟨_,?_,(solverExample m pad).2 cs len⟩
  rw [connectedIff,decide_eq_true_eq]; omega

example : 15 ≤ 30*1*(4*(3*2))^2 := by
  apply connectivitySpace (n := 15) (A := 1) (p := 3) (S := 2)
    (by decide) (by decide) (by decide) _ (connectivityExample 1 0)
  intro S p _ _ _
  have pos := Nat.pow_pos (n := 2) (show 0 < 3*p*S+1 by omega)
  rw [Nat.one_mul]; exact pos

#print axioms connectivitySpace
#print axioms connectivityExample
end StreamGraph

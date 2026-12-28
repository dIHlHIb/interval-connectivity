import Connectivity

namespace StreamGraph

def CommunicationBound : Prop := ∃ A, ∀ m, UniqueLower m A

def ConnectivityBound : Prop :=
  ∃ C : Nat, ∀ {n p S : Nat} {coins : List (Run S)}, 15 ≤ n → 0 < p → 0 < S →
    ConnectivitySolver coins (n/15) (n%15) p → n ≤ C*(p*S)^2

end StreamGraph

namespace Differences

def diff (f : Nat → Int) (h : Nat) : Nat → Nat → Int
  | 0, r => f r
  | j+1, r => diff f h j r - diff f h j (r+h)

/- A bounded function separating zero and one must have a large
finite difference on some equally spaced grid. -/
def Separation : Prop :=
  ∃ K : Nat, ∀ (f : Nat → Int) (M d : Nat) (B : Int),
    0 < d → 0 < B → (∀ t, t ≤ M → -B ≤ f t ∧ f t ≤ B) →
    2*B ≤ 3*(f 0 - f 1) →
    (∀ h j : Nat, d ≤ j → h*j ≤ M →
      let v := ((2^(32*j) : Nat) : Int)*diff f h j 0;
      -B ≤ v ∧ v ≤ B) → M < K*d^2

end Differences

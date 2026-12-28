# Lean coverage of connectivity

For diameter see [the separate verification notes](diameter/LEAN.md).

Lean proves the connectivity bound Ω(√n / p) and the parity bound Ω(n / p) for finite uniform public coins with repetitions. The [targets](lean/Target.lean) and [final theorems](lean/Unconditional.lean) include the communication lower bound. All constants are absolute. Run `sh check.sh` from the repository root with Python 3 and Lean 4.19.0 on PATH.

Names below belong to `StreamGraph` unless otherwise marked. A `Column` is an ordered triple of Booleans. Labels start at zero. In each group of five the roles are L, R, a, b and the next v, as in the test program. `hit` is the indicator of 111 and `triangles` sums it over columns.

| Claim | Status and Lean result |
|---|---|
| Single column | **PROVED** by `columnOK` with kernel reduction in all eight cases. It checks a table of positions against the local neighbor formulas for every ordered pair, including nonedges. |
| Arbitrarily many columns, plus padding | **PROVED** by `valid`, `onto`, `injective`, `exactEdges` and `lengths`. The public labels are in bijection with the disjoint union of a path and t triangles. `first`, `endpoint` and `publicLast` locate the terminals independently of the bits. |
| Connectivity, parity and geometry | **PROVED** by `sameComponent`, `components`, `connectedIff`, `parity` and `intervals`. Reachability means existence of a walk. `ComponentCount` requires a surjective component numbering whose fibers are exactly the walk classes. Closed intervals have denominator four. |
| Complete lists generated from visible pairs | **PROVED** by `localEdge`, `fullLists`, `listed` and `complete`. Every neighbor list filters the increasing range of labels. The stream is a permutation of the full row list. Padding belongs to player 2. |
| Both decision reductions | **PROVED** by `reduction`, `alternatives`, `disjointness` and `innerProduct`. For n ≥ 15 take exactly n div 15 columns and n mod 15 padding vertices. The parity proof uses the component numbering in `components`. |
| Simulation and error | **PROVED** by `simulation`, `cost` and `outcomes` for transitions with states in Fin (2^S), indexed by pass, and any finite list of fixed-coin runs. The cost counts three messages per pass plus the final output bit. Error at most one third uses the exact integer comparison for a nonempty uniform list with repetitions. |
| Unique disjointness | **PROVED** by `uniqueLower`. There exists A such that `UniqueLower m A` holds for every m. A public list of protocols with p rounds of three S-bit messages and worst-case error at most one third on zero or one hit must satisfy m ≤ A(3pS+1)². Each player sees only the preceding S-bit message and its own two strings. This covers the protocols obtained from streaming; general protocols in which every player sees all earlier messages are not stated here. |
| Connectivity space bound | **PROVED** by `connectivityLower` via `connectivitySpace`, `protocolEquality` and `transfer`. For n ≥ 15 and positive p,S, `ConnectivitySolver` implies n ≤ C(pS)² for an absolute C. It suffices to require correctness on the constructed streams. |
| Parity space bound | **PROVED** for finite public coins by `parityBits` and `parityLower`. For n ≥ 1440, n ≤ 2160pS. No communication lower bound is assumed here. |
| Generalized inner product | **PROVED** in the needed finite form by `Discrepancy.correlation`, `Discrepancy.discrepancy`, `Discrepancy.quarter` and `passPlan`. |
| Passage to arbitrary probability measures and the paper's particular orthogonal-matrix estimate | **NOT covered**. |

## Connectivity argument

The proof uses the finite-difference approach of [Rao and Yehudayoff](https://homes.cs.washington.edu/~anuprao/pubs/DiscrepancyProof.pdf). The details below give a proof for three players within Lean. The size of the constant in the bound has been sacrificed for simplicity.

1. [Switch](lean/Switch.lean) builds a fixed block computing the parity of the three-way inner product on 840 positions, optionally complemented. Every generated column consists of three bits, each computed from its own input alone. The four columns at a leaf are either the even or the odd triples. They have equal pair projections. To select a child using one input bit, zero that coordinate throughout the other child. Its multiset is now independent of the output. Thus an entire block has a fixed filler and four parity columns up to permutation, with exactly zero or one hit.
2. [Shuffle](lean/Shuffle.lean) averages over column permutations, respecting multiplicities. For M whole blocks, pad the remaining positions with zeros. Let f(t) count votes for disjointness minus votes against it, over all permutations and public choices, when t blocks have a hit. If B counts the votes, |f(t)| ≤ B everywhere and f(0) − f(1) ≥ 2B/3. No correctness is needed for t > 1.
3. [Expense](lean/Expense.lean) uses j independent blocks, each repeated h times, with hj ≤ M. Alternating the complements of those blocks gives the order-j step-h difference at zero times the sign of the inner product on 840j positions. This identity holds separately at every input. [Turns](lean/Turns.lean) verifies the pair-view restriction of each message. [Coins](lean/Coins.lean) and [Reduction](lean/Reduction.lean) apply the cylinder correlation bound below to every term. It gives 2^(32j) times the absolute difference at most B whenever j ≥ d = 3pS+2.
4. [Separation](lean/Separation.lean) proves M < 128d² from just these integer inequalities. Otherwise take a dyadic spacing H between 64d and 128d. Compare exact interpolants on successively finer grids of the same interval [0,Hd]. [Residual](lean/Residual.lean) controls an auxiliary interpolant fit to the first half of the fine grid by propagating differences. [Grid](lean/Grid.lean) bounds amplification away from the sample points. [Approximate](lean/Approximate.lean) gives a degree-d polynomial within B/2^(5d) of f at every integer in the interval, with denominators cleared.
5. [Endpoint](lean/Endpoint.lean) estimates the change from zero to one for any such polynomial. Factor out x after subtracting its value at zero and interpolate the quotient at 64i² for 1 ≤ i ≤ d. [Squares](lean/Squares.lean) bounds each absolute interpolation weight at one by two. The reciprocal-square estimates telescope. The resulting change is at most one eighth of a uniform bound on the polynomial over the integer grid. This contradicts the gap in step 2.

The result applies to the stated finite protocol model. Each turn of a `Conversation` has the public turn indices, the preceding state and its pair of strings. Passing from general probability spaces or other algorithm models to finite public lists stays outside the development. The geometry and full-list simulation used in the reduction are the same ones used for parity.

## Parity argument

The target of `ParitySolver` is (t+1) mod 2. This is the parity of the component count for every nonempty constructed graph by `components`. The lower bound only uses inputs with at least 1440 labels.

`ParitySolver` requires a nonempty list of fixed-coin runs chosen uniformly with replacement, and the integer one-third error bound on every stream in the construction at the given column and padding lengths. A run has a public pass index, an initial state, one transition per pass and a final readout. It may act differently on every row and state. This suffices for a lower bound on algorithms that solve the whole promised family in this model.

`Discrepancy.Plan` sends one S-bit state at each node. For any fixed transcript, the next message test is an intersection of three tests on pairs of strings. `passPlan` verifies this for the actual batches. The final answer is a function of the transmitted state. For N = 2^m, three finite Cauchy inequalities bound the eighth power of the unnormalized correlation on one such intersection by N^18 · 48^m. The single-column sign sum is 48 on 64 duplicated triples, checked by the kernel in `Discrepancy.oneCube`. Exact products give the bound at every length. When m ≥ 24(3pS+2), summing over the decision tree gives correlation at most one quarter after normalization. The error guarantee requires at least one third averaged over the coin list. Thus m < 24(3pS+2).

`solverExample` proves the hypotheses jointly attainable for every m and padding length. The deterministic two-bit run uses three passes per column to read the three aᵢ–bᵢ edge indicators. A worked instance takes n = 1440, p = 288 and S = 2.

`connectivityExample` shows the same run works on all inputs with at most one hit. The one-column instance also illustrates the transfer constant.

Examples include a 44-label input with one hit and 14 padding vertices, a connected all-zero column, a fixed run with zero errors on that particular disconnected input, and an instance of the transfer inequality. Negative tests change the vertices lost per triangle, the one-column sign sum and the last answer bit in the cost.

## Verification

Core and Std only. No uses of `native_decide`. The check builds from fresh source copies, prints the dependencies of the main theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. It also rejects three false connectivity or parity variants and a false diameter assertion. No C compilation is required.

Lean code is under MIT and documentation under CC BY 4.0, both by dIHlHIb. See [LICENSE](LICENSE).

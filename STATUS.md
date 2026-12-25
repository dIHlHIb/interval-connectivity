# Lean coverage of the adjacency-list reduction

The connectivity bound Ω(√n / p), the main result, is proved in Lean only under a hypothesis: the communication lower bound for unique disjointness is assumed, not proved. The parity bound Ω(n / p) is proved for finite uniform public coins. The construction and both reductions are proved for every length.

Names below belong to `StreamGraph` unless otherwise marked. A `Column` is an ordered triple of Booleans. Labels start at zero. In each group of five the roles are L, R, a, b and the next v, as in the test program. `hit` is the indicator of 111 and `triangles` sums it over columns.

| Claim | Status and Lean result |
|---|---|
| Single column | **PROVED** by `columnOK` with kernel reduction in all eight cases. It checks a table of positions against the local neighbor formulas for every ordered pair, including nonedges. |
| Arbitrarily many columns, plus padding | **PROVED** by `valid`, `onto`, `injective`, `exactEdges` and `lengths`. The public labels are in bijection with the disjoint union of a path and t triangles. `first`, `endpoint` and `publicLast` locate the terminals independently of the bits. |
| Connectivity, parity and geometry | **PROVED** by `sameComponent`, `components`, `connectedIff`, `parity` and `intervals`. Reachability means existence of a walk. `ComponentCount` requires a surjective component numbering whose fibers are exactly the walk classes. Closed intervals have denominator four. |
| Complete lists generated from visible pairs | **PROVED** by `localEdge`, `fullLists`, `listed` and `complete`. Every neighbor list filters the increasing range of labels. The stream is a permutation of the full row list. Padding belongs to player 2. |
| Both decision reductions | **PROVED** by `reduction`, `alternatives`, `disjointness` and `innerProduct`. For n ≥ 15 take exactly n div 15 columns and n mod 15 padding vertices. The parity proof uses the component numbering in `components`. |
| Simulation and error | **PROVED** by `simulation`, `cost` and `outcomes` for transitions with states in Fin (2^S), indexed by pass, and any finite list of fixed-coin runs. The cost counts three messages per pass plus the final output bit. Error at most one third uses the exact integer comparison for a nonempty uniform list with repetitions. |
| Connectivity space bound | **CONDITIONAL**, by `connectivitySpace`, `protocolEquality` and `transfer`. The precise remaining hypothesis `UniqueLower` assumes m ≤ A(3pS+1)² for protocols that decide unique disjointness. For positive p,S the conclusion is n ≤ 30A(4pS)². Each turn in `Conversation` receives only the preceding state and the two visible strings, plus the public turn indices. The unique-disjointness communication theorem is **NOT covered**. |
| Parity space bound | **PROVED** for finite public coins by `parityBits` and `parityLower`. For n ≥ 1440, n ≤ 2160pS. No communication lower bound is assumed here. |
| Generalized inner product | **PROVED** in the needed finite form by `Discrepancy.correlation`, `Discrepancy.discrepancy`, `Discrepancy.quarter` and `passPlan`. |
| Passage to arbitrary probability measures and the paper's particular orthogonal-matrix estimate | **NOT covered**. |

## Parity argument

The target of `ParitySolver` is (t+1) mod 2. This is the parity of the component count for every nonempty constructed graph by `components`. The lower bound only uses inputs with at least 1440 labels.

`ParitySolver` requires a nonempty list of fixed-coin runs chosen uniformly with replacement, and the integer one-third error bound on every stream in the construction at the given column and padding lengths. A run has a public pass index, an initial state, one transition per pass and a final readout. It may act differently on every row and state. This suffices for a lower bound on algorithms that solve the whole promised family in this model.

`Discrepancy.Plan` sends one S-bit state at each node. For any fixed transcript, the next message test is an intersection of three tests on pairs of strings. `passPlan` verifies this for the actual batches. The final answer is a function of the transmitted state. For N = 2^m, three finite Cauchy inequalities bound the eighth power of the unnormalized correlation on one such intersection by N^18 · 48^m. The single-column sign sum is 48 on 64 duplicated triples, checked by the kernel in `Discrepancy.oneCube`. Exact products give the bound at every length. When m ≥ 24(3pS+2), summing over the decision tree gives correlation at most one quarter after normalization. The error guarantee requires at least one third averaged over the coin list. Thus m < 24(3pS+2).

`solverExample` proves the hypotheses jointly attainable for every m and padding length. The deterministic two-bit run uses three passes per column to read the three aᵢ–bᵢ edge indicators. A worked instance takes n = 1440, p = 288 and S = 2.

`connectivityExample` shows the same run works on all inputs with at most one hit. The one-column instance also exhibits a satisfiable `UniqueLower` hypothesis.

Examples include a 44-label input with one hit and 14 padding vertices, a connected all-zero column, a fixed run with zero errors on that particular disconnected input, and an instance of the transfer inequality. Negative tests change the vertices lost per triangle, the one-column sign sum and the last answer bit in the cost.

## Verification

Core and Std only. No uses of `native_decide`. The check builds from fresh source copies, prints the dependencies of the main theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. It also rejects three false variants of the statements. The optional `LEANQ` variable names a command wrapper and `QUIET_FILE` a pause flag. No C compilation is required.

Lean code under MIT, documentation under CC BY 4.0. These additions and README edits are by dIHlHIb. See [LICENSE](LICENSE).

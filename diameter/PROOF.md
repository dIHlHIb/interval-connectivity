# Exact diameter in adjacency-list streams of unit interval graphs

dIHlHIb

Oostveen and van Leeuwen [1, §7, p. 2924] ask for algorithms or lower bounds for diameter or connectivity on interval graphs in the adjacency-list model. The [companion paper](../paper.pdf) treats connectivity. Here the graph is always connected.

## Result and model

Each pass presents the same adversarial permutation of the vertices, each with its full neighbor list. An edge appears at both ends. The reader knows n and may use the pass index. For fixed randomness, all information retained between rows, including across pass boundaries, fits in S bits. The answer is read from the final state. A proper interval order is a left-endpoint order in a representation by equal-length intervals. Only the labels reveal this order. No coordinates are supplied.

**Theorem.** Let n ≥ 12 and p ≥ 1. Suppose a randomized p-pass reader outputs the exact diameter with probability at least 2/3 on every connected n-vertex unit interval graph of maximum degree at most three with labels 1 through n in proper interval order, for every arrival order. Then

    ⌊n/12⌋ ≤ (2p − 1)S + 3.

The same inequality holds for diameter parity or additive error strictly below 1/2. Testing whether the diameter exceeds a supplied integer needs Ω(n/p) bits as well. A fixed order for each n suffices for these lower bounds.

With the label promise, exact diameter takes **Θ(⌈n/p⌉ + log n)** bits, even allowing arbitrary degrees. We give a simpler upper bound algorithm for degree at most three first.

## Building the input

**One gadget.** Take the path a – y′ – x′ – b. Add a – x′ when u = 0 and y′ – b when v = 0. There is no a – b edge. Either shortcut saves one step, and the two together still save only one.

| u | v | a to b |
|---|---|---|
| 0 | 0 | 2 |
| 0 | 1 | 2 |
| 1 | 0 | 2 |
| 1 | 1 | 3 |

**Chain.** Write n = 12m + r with 0 ≤ r < 12. For x,y ∈ {0,1}ᵐ use three gadgets for each i, in the order

    (xᵢ, yᵢ),   (1 − xᵢ, 0),   (0, 1 − yᵢ).

Add a bridge from each b to the next a. Append r vertices as a path extending the last b. Label all vertices consecutively in path order. Every vertex has at most two path neighbors and one shortcut.

**Intervals.** Use closed intervals of length 20, starting the first at zero. Within a gadget, successive left endpoints have gaps 11 + 5u, 8, 11 + 5v. Every other gap is 18. Consecutive intervals meet. Two steps span 19 or 24 within a gadget, realizing exactly the shortcuts above. Across a bridge or in the tail they span at least 29. Three steps span at least 30. Division by 20 gives unit intervals.

**Why the ends suffice.** In any connected graph in proper interval order, an edge spans a clique. Clamp each label of a shortest end-to-end path to [i,j] for i ≤ j. Every consecutive pair becomes equal or adjacent, since moving the two ends inwards preserves adjacency. Dropping repetitions gives a walk from i to j no longer than the original path. Thus the endpoints realize the diameter.

Each bridge is forced between the ends. Within each triple the cost is 6 + xᵢyᵢ. The 3m − 1 bridges and r extra edges give

    D = 9m − 1 + r + H,       H = Σᵢ xᵢyᵢ.

**Who writes each list.** Alice has x and writes a and x′ in every gadget. Bob has y and writes y′ and b, then the tail. Each prints the fixed path edges incident to their own vertices. Each shortcut depends only on its owner's string and has both ends there. Use increasing labels within each batch and each list. Alice's batch always comes first.

Each player has two shortcuts per triple, giving four additional neighbor entries. The path gives four entries per gadget per player except for the missing predecessor of the first a and the missing successor of the last b before padding. For r > 0 the extra entry at b and the 2r − 1 tail incidences add 2r entries for Bob. Thus the two batches have 6m and 6m + r rows, and 16m − 1 and 16m − 1 + 2r neighbor entries. The order and both total lengths are public.

## Space lower bounds

For a fixed random tape, pass the state from Alice to Bob p times and back p − 1 times. Bob can read the answer locally. The state cost is C = (2p − 1)S. Public randomness can supply fresh coins indexed by pass and position. Any private information about earlier choices needed later belongs in the state.

**Parity.** Subtract the public baseline modulo two to predict H mod 2. Under uniform independent x,y, averaging the worst-case guarantee over inputs and then fixing the coins gives a deterministic predictor with average error at most 1/3. Its sign (positive for even) has correlation at least 1/3 with the matrix M of entries (−1)ᴴ.

Put N = 2ᵐ. Then MᵀM = NI, since for distinct columns flipping a row bit where the columns differ pairs opposite signs. The inputs reaching any fixed state transcript form a rectangle A × B. Initially it is the whole square, and each message from a fixed preceding transcript restricts just the sender's side. Bob's prediction at this leaf can still be a sign s(y). Cauchy–Schwarz bounds the absolute contribution by

    |Σ_{x∈A} Σ_{y∈B} M(x,y)s(y)| ≤ √(|A| N |B|).

Indeed the vector supported on B with entries s(y) has squared norm |B|, multiplied by N under M. The rectangles partition N² pairs, so Cauchy–Schwarz again bounds the total by √(2^C N³). After division by N²,

    1/3 ≤ √(2^C / N),    hence    m ≤ C + log₂ 9 < C + 4.

This counts only state messages. If constant-output rectangles are used instead, splitting on the answer costs one extra bit. Absorbing Bob's sign in the column vector avoids that loss. Exact diameter gives parity, and rounding an estimate within strictly less than 1/2 gives the exact integer.

**Threshold.** D exceeds 9m − 1 + r exactly when the sets intersect. Complementing the answer decides disjointness, which takes Ω(m) randomized communication at error 1/3 [2, 3]. The threshold is public and independent of the strings.

**Final-state size.** Take x all ones and let y have each weight from 0 to m. These m + 1 inputs require different exact answers. For fixed coins at most 2^S of them can be answered correctly because the readout has at most that many values. Averaging gives 2^S ≥ 2(m+1)/3. This supplies Ω(log n) for exact output even at large p.

## Ordered upper bounds

Let R(i) be the largest label in the closed neighborhood of i. The clique property makes R nondecreasing, and connectivity gives R(i) > i for i < n. No walk of t steps from 1 can get past the t-fold iterate of R at 1, by induction. Repeatedly taking that step therefore reaches n in exactly D hops. If rows arrive in label order, follow these hops in one pass using O(log n) bits.

**Degree at most three.** Then R(i) − i ≤ 3 by the clique property. Split the labels into consecutive windows of width ⌈n/p⌉, shortening the last. In each pass store this difference in two bits for every label in the next window. Start at 1 with zero hops. After each pass take all the greedy hops starting in that window until reaching n or leaving the window. A window jumped over needs no action. Inductively, after processing a window the current label is n or lies to its right. This includes single-label windows. Stop after at most min(p,n) passes and ignore any extra passes. The table uses 2⌈n/p⌉ bits and counters take O(log n).

**Arbitrary degrees.** Use one window if p = 1, otherwise at most min(n,⌊p/2⌋) windows of ceiling width. For a window [L,U] of size w, make one pass counting the values min(R(i),U+1) for L ≤ i ≤ U. A histogram suffices because these values are nondecreasing in label order. Encode the w+1 bucket counts as runs of ones separated by w zeros. There are at most w ones, and incrementing a bucket just inserts a one. Rank i−L in the sorted multiset, starting at zero, gives the clipped value for i.

Follow the greedy hops as before. On seeing U+1, make one further pass to read the exact R(i) from the current vertex's row, count that hop and leave the window. This happens at most once per window, and never in the last window. In particular p = 1 works with a single histogram and no recovery pass. The width is O(⌈n/p⌉), and all indices and counters take O(log n) bits. Both algorithms can cap the pass budget at O(n).

The ordered upper bounds rely on the labels. For arbitrary labels, or for unrestricted interval graphs, only the lower bound is obtained here. The reduction also leaves multiplicative approximation and additive error at least 1/2 untreated.

## Attribution and checks

The two-batch method and the earlier tree and split-graph lower bounds are due to Oostveen and van Leeuwen. See [source notes](SOURCES.md) for the distinction between the graph classes and models, and [Lean coverage](LEAN.md) for the exact verification boundary. Run `sh check.sh` from the repository root.

AI systems produced the note, proofs and programs. No human has reviewed them. [Licenses](../LICENSE) are MIT for code and CC BY 4.0 for text.

1. J. J. Oostveen and E. J. van Leeuwen. [Parameterized Complexity of Streaming Diameter and Connectivity Problems](https://doi.org/10.1007/s00453-024-01246-z). Algorithmica 86(9), 2885–2928 (2024).
2. B. Kalyanasundaram and G. Schnitger. [The Probabilistic Communication Complexity of Set Intersection](https://doi.org/10.1137/0405044). SIAM J. Discrete Math. 5(4), 545–557 (1992).
3. A. A. Razborov. [On the distributional complexity of disjointness](https://doi.org/10.1016/0304-3975%2892%2990260-M). Theor. Comput. Sci. 106(2), 385–390 (1992).

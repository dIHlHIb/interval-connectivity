# What Lean checks for diameter

All results below are in namespace `Diameter`. Run `sh check.sh` from the repository root with Lean 4.19.0. The modules use Lean and Std, including the finite sums and bit strings in the connectivity development. The script builds from sources with one worker, rejects warnings and checks the axiom lists against `propext`, `Classical.choice` and `Quot.sound`.

## Graph and input

[Diameter.lean](../lean/Diameter.lean) numbers vertices from zero. The Boolean `edge` is the symmetric path plus an edge from i to i+2 when `flags` allows it. Each call to `block` adds exactly four vertices at the front. `hits` counts positions with two true bits among the first m entries, defaulting absent bits to false. For strings of length m this is their ordinary intersection size.

* `Walk n f i j t` uses exactly t edges. `HasDiameter` requires walks of length at most d for every pair and a pair admitting no shorter walk. The empty graph is assigned zero.
* `certificate` builds heights counting the remaining vertices on a greedy route, including its starting vertex. `walkLower` bounds the drop along any walk. `walkUpper` constructs a walk to each target, truncating the last hop when needed. `formula` proves diameter 9m + r + hits − 1 for every m, r and both strings. Subtraction on naturals saturates at zero. `decides` recovers the intersection count, nonemptiness and parity from any actual diameter.
* [DiameterLists.lean](../lean/DiameterLists.lean) proves `completeLists`, a permutation of the full row enumeration by label. `splitStream` proves that the first batch can use an empty second string and the second an empty first string. Each row filters all labels using the edge predicate.

## Memory

[Walsh.lean](../lean/Walsh.lean) proves `parseval` by splitting the two leading bits and adding two squares. `leaf` bounds the squared signed sum on a rectangle by 2^m times its area, allowing Bob a local output. [TwoParty.lean](../lean/TwoParty.lean) proves `count` for k state messages by adding child areas and applying Cauchy–Schwarz. `smallGain` gives correlation at most 1/4 whenever m ≥ kS + 4.

[DiameterReader.lean](../lean/DiameterReader.lean) folds a pass-indexed deterministic transition over the same list in every pass. Its state is in Fin (2^S), including at initialization. `simulation` realizes the reader as a plan with 2p − 1 messages for p ≥ 1. Bob applies the final readout locally.

[DiameterSpace.lean](../lean/DiameterSpace.lean) defines `Solves` using a nonempty uniform list of fixed readers, allowing repetitions. For every pair of length-m strings and every diameter satisfying the walk definition, at most a third of the readers may return the wrong value on the constructed stream. This is a necessary guarantee for success on every promised input. `memory` sums over coins and inputs in opposite orders. The lower bound of 1/3 contradicts `smallGain`. In particular,

* `parityBits` and `exactBits` give m ≤ (2p − 1)S + 3 for every r.
* `linear` gives n ≤ 48pS for n ≥ 94, m = n div 12, r = n mod 12, for any output target from which parity can be recovered.

## By hand and by finite tests

The coordinate representation, order, degree and volume counts, the passage to general randomness, rounding, the disjointness communication theorem, the extra logarithmic exact-output bound, both ordered algorithms and the asymptotic interpretation are outside the formalization. The proof of the memory inequality uses no external communication theorem. The connectivity theorems have their own Lean development, described in [STATUS.md](../STATUS.md).

[coordinates.py](coordinates.py) builds neighbors only from coordinates and propagates sets of reachable vertices from every source. It checks all 1,008 graphs for m = 1, 2, 3 and r = 0 through 11. [check.py](check.py) independently constructs both batches, compares all edges with interval intersections, checks 5,460 unpadded pairs through m = 6 and all-pairs distances through m = 4, and tests all 1,008 padded cases including p = n and n+1. It also tests 168 small bounded-degree orders and rejects four corrupted streams. [ordered.py](ordered.py) compares the packed histogram algorithm against all-pairs distances on 2,056 connected proper interval orders through n = 9, in two arrival orders with p = 1 through 2n + 1.

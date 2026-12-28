# Connectivity and diameter in adjacency-list streams of unit interval graphs

dIHlHIb

Each pass presents every vertex with its full neighbor list in the same arbitrary order. The algorithm sees both ends of every edge. No interval coordinates are supplied. [Oostveen and van Leeuwen, §7, p. 2924](https://research-portal.uu.nl/ws/files/239104719/s00453-024-01246-z.pdf#page=41) ask for algorithms or lower bounds for these problems on interval graphs. Both lower bounds below hold on unit interval graphs with error at most 1/3 on each input.

## Diameter

The [diameter note](diameter/PROOF.md) proves **Ω(n/p) bits** for exact diameter in p passes, even on connected graphs of maximum degree three with labels in proper interval order. Parity and testing against a supplied threshold each have the same lower bound. A fixed permutation of the lists suffices.

For connected unit interval graphs **with that label order**, the simple two-bit table uses the degree bound as well. A second algorithm uses a unary histogram and drops the degree restriction. Both take O(⌈n/p⌉ + log n) bits. For exact output from the final state this is tight for every p. If the lists themselves arrive in increasing label order with these labels, one pass and O(log n) bits suffice. The arbitrary-label case retains the lower bound.

[Lean coverage for diameter](diameter/LEAN.md) includes the walk proof, the two batches, and the exact and parity memory bounds for finite uniform public coins. The geometry, threshold communication argument and upper algorithms are covered by hand.

## Connectivity

The [paper](paper.pdf) and [TeX source](paper.tex) prove **Ω(√n/p) bits** with no geometric order given. The alternatives are a path and a shorter path plus one triangle. [Kallaugher et al.](https://doi.org/10.1145/3294052.3319706) already encode a three-way intersection as a triangle. Here all remaining vertices form a single path. On the wider family allowing any number of triangles, component-count parity needs Ω(n/p) bits. The exact space for connectivity remains open here.

The [connectivity Lean development](STATUS.md) proves both space lower bounds for finite uniform public coins, including repeated outcomes. [StreamGraph.connectivityLower](lean/Unconditional.lean) proves n ≤ C(pS)² for an absolute constant C, with S the number of bits. Its proof includes a randomized three-party communication lower bound for zero versus one intersection, for the protocols that arise from streaming: the players speak in a fixed cycle, and each sees only the preceding S-bit message and its own two strings. Lean does not state the bound for general protocols, where every player sees all earlier messages; the paper cites Sherstov for that. The Lean development uses the same construction as the paper and its own finite proof of this restricted communication bound.

## Check everything

From this directory, with Python 3.8 or newer, a POSIX shell and **Lean 4.19.0** already on PATH, run

```sh
sh check.sh
```

The command runs the Python tests, builds all Lean modules one at a time in a fresh directory, audits the printed axiom dependencies and checks that four false changes are rejected. It needs no network or external packages. Success ends in `PASS`. It does not typeset the paper.

The connectivity test covers 14,904 streams, with 9,072, 4,782, 960, 87 and 3 examples for zero through four triangles, respectively. The diameter tests include 5,460 unpadded pairs, 1,008 combinations of pairs and padding with an independent all-pairs check, and two ordered algorithms.

## Authorship, review and licensing

The sole author is dIHlHIb. AI systems produced the proofs, programs and text and performed the checks. There has been no human review. No claim of priority is made. See the [source notes](diameter/SOURCES.md) for the limits of the literature search.

Code is under MIT and original text under CC BY 4.0. See [LICENSE](LICENSE).

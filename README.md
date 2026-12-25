# Connectivity in adjacency-list streams of unit interval graphs

GitHub user dIHlHIb

[Oostveen and van Leeuwen](https://arxiv.org/pdf/2207.04872v2#page=36) ask about interval graphs when each vertex arrives with all its neighbors. [Kallaugher et al.](https://doi.org/10.1145/3294052.3319706) already encode a three-way intersection as a triangle. Here the rest of the graph becomes a single path.

The [paper](paper.pdf) proves a space lower bound of Ω(√n / p) bits for p passes with error at most 1/3. The only alternatives are a path and a shorter path plus one triangle. On the wider family allowing any number of triangles, component-count parity requires Ω(n / p) bits.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later. No packages, network or downloads are needed.

```sh
python3 -B check.py
```

The script constructs full lists using only each player's view. It checks degrees, reciprocity, fixed endpoints and every edge and nonedge in a reconstructed equal-length interval model. Across all ordered columns of lengths one through four, padding ranges over 0–14 at lengths one and two, then 0, 1 and 14. Expect 14,904 streams, with counts 9,072, 4,782, 960, 87 and 3 for zero through four triangles respectively.

## Limits

No interval representation or geometric ordering is supplied. The parity result does not imply a linear bound for connectivity. No matching algorithm is given, so the exact space for connectivity stays open. Oostveen and van Leeuwen also ask about diameter, which is not treated here. The program tests the construction on small instances. The [proof](paper.tex) handles arbitrary lengths and uses a published communication lower bound. The literature search was short, and the 2025 Utrecht thesis of J. J. Oostveen could not be accessed, so priority is not claimed.

## Review and licensing

The proofs, programs and text were produced with heavy use of AI systems. Two independent AI reviews re-derived the proofs. The first also revised the text, and the second edited only this file and the citation metadata. No human expert or journal has reviewed this work.

The code is under MIT and the text under CC BY 4.0. See [LICENSE](LICENSE).

## Lean 4.19.0

The connectivity space bound, the main result, is not fully proved in Lean. It is proved there only under one hypothesis, the communication lower bound for unique disjointness that the paper cites from the literature. The parity bound is proved in Lean without such a hypothesis, for a finite list of equally likely public coin choices: at error at most one third, n ≤ 2160pS for every n ≥ 1440, where S is the space in bits and p the number of passes.

For all n ≥ 15 and every input of ⌊n/15⌋ columns, Lean also proves the construction: complete neighbor lists, fixed endpoints, the path and triangle decomposition, a unit interval representation and both decision reductions.

Run `sh check.sh` from this directory with the pinned toolchain. See [STATUS.md](STATUS.md) for the theorem names, assumptions and limits.

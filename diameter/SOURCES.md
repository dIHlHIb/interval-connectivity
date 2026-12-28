# Source checks for diameter

## Which question?

Oostveen and van Leeuwen's [journal version, §7, p. 2924](https://research-portal.uu.nl/ws/files/239104719/s00453-024-01246-z.pdf#page=41) lists four open questions. The second asks for an algorithm or lower bound for diameter or connectivity of interval graphs in the adjacency-list model. It agrees with [arXiv v2, §7, p. 36](https://arxiv.org/pdf/2207.04872v2#page=36). The diameter lower bound here addresses that part even on unit interval graphs. It does not classify the complexity for arbitrary interval graphs.

The university lists J. J. Oostveen's [2025 Utrecht thesis](https://research-portal.uu.nl/en/publications/a-diametral-path-through-streams-and-forbidden-patterns/) ([DOI](https://doi.org/10.33540/2967)). The record and abstract were accessible. The thesis conclusion could not be checked. Searches for follow-up results using the paper title, both streaming models, interval and unit interval graphs, and diameter found no earlier answer for this model and class. This is a limited search. Priority is unverified.

## Nearby results in the source paper

Numbers below follow arXiv v2. The model distinction on [p. 2](https://arxiv.org/pdf/2207.04872v2#page=2) matters. Theorem 37 on [pp. 28–29](https://arxiv.org/pdf/2207.04872v2#page=28) concerns connectivity in vertex arrival, which exposes only earlier neighbors. The method of handing over a streaming state to simulate disjointness is already in Proposition 7.

* [Theorem 21 and Corollary 22, pp. 14–15](https://arxiv.org/pdf/2207.04872v2#page=14) give Windmill and a bounded-degree variant. Bounded depth and bounded degree are separate restrictions. In the original tree two gadgets and the fixed tail give three branches of length at least two at the center. Taking two steps down each produces an induced subdivided claw. In a binary branching replacement one can use the two descending branches leading to gadgets and the route towards the extended tail.
* [Theorem 25, pp. 17–18](https://arxiv.org/pdf/2207.04872v2#page=17) uses split graphs. For three distinct indices i,j,k, vertices a′ᵢ and a′ⱼ can communicate through bₖ, avoiding the closed neighborhood of a′ₖ. The three a′ vertices are independent.

In both cases there are three independent vertices such that each pair can be joined avoiding the closed neighborhood of the third. For the tree use the three tips of the subdivided claw. This is impossible for intervals, since a connected union of intervals joining the two outer intervals must meet the middle one. Thus those particular hard families do not directly give the result here.

## Threshold references

* [SIAM](https://epubs.siam.org/doi/abs/10.1137/0405044) confirms volume 5(4), 545–557 (1992), DOI 10.1137/0405044. The [DBLP entry](https://dblp1.uni-trier.de/rec/journals/siamdm/KalyanasundaramS92.html) gives the spelling Georg Schnitger. The current publisher metadata transposes two letters.
* [Elsevier](https://www.sciencedirect.com/science/article/pii/030439759290260M) confirms volume 106(2), 385–390 (1992), DOI 10.1016/0304-3975(92)90260-M. See also [Razborov's copy](https://people.cs.uchicago.edu/~razborov/files/dis.pdf).

Only the threshold argument invokes the randomized disjointness lower bound.

# Adversarial review of the order bound and the finite residual

**VALID_WITH_SCOPE.** I found no remaining excess assumption in `BL.internal126`. This is a source review by an independent AI agent using the recorded build and axiom reports. I did not compile or run a search. The review does not certify the full target or constitute external human review.

## What is proved

The recorded type of `BL.internal126.{u}` quantifies over an arbitrary finite vertex type with decidable equality and a graph on it. It requires regularity eight and cardinality at least 126. The graph structure encodes symmetry, no loops and natural-valued adjacency at most one. By `BanLinial.lean`, the conclusion asks for a set and its complement, each nonempty with own degree at least four. There is no parity, balance or connectivity condition.

`BL.Graph.orderBound` works on a vertex type in universe zero. Under regularity, order at least 16 and no packing, orders below 27 already satisfy the bound. Otherwise `leastExists` supplies the optimum and `frameExcess` supplies the universal premise of `reduceWidth` reviewed in [the width audit](ADVERSARIAL_WIDTH.md). The resulting bound is 125. The contrapositive gives `packing126`. Numbering by a finite ordinal preserves degrees and transports the packing back to any universe. The equivalence then yields the required partition.

## Attempt 1. Forest, cycles and the adjusted bound

* In `Forest.lean`, `ringExists` minimizes the size of a nonempty induced subgraph of minimum degree two. Each one-vertex deletion is 1-degenerate by minimality and nonempty by simplicity. A low vertex after one such deletion had degree exactly two before deletion. Removing this degree-two vertex and using the nonempty forest edge bound shows that the original degree sum is at most twice the order. The lower degree bound gives equality at every vertex. The proof needs no assumption of connectedness.
* For a ring T of terminals, delete w and call the remainder J. Then \(e(J)=|J|-1\). Each vertex of J sees three exterior vertices. In any subset meeting J, a leaf of the induced part in J has degree at most four after the exterior is included. The opposite side lies in a terminal deletion since J is nonempty. This proves feasibility. Adjoining J to the exterior raises the half-cut by \(|J|-e(J)=1\), reaching the terminal optimum. Vertex w has own degree three in the opposite side, ruling out a core there. The optimal dichotomy and optimal-core lemma justify `ringCore`.
* An exterior vertex x of exterior degree \(d\le3\) therefore sees at least \(4-d\) vertices of J for every omitted w. First this forces at least one neighbour in T. Omitting such a neighbour then forces at least \(5-d\) in T. Thus `forestContact` excludes a ring if \(d+\deg_S(x)\le4\). In `terminal14`, if at most three neighbours are present, remove them all. Otherwise remove four including two in the triangle K. Those two exist by the same forest criterion applied to K and contribute an edge. A nonempty residual forest saves one edge and the deleted pair saves another against the sum of the four degree caps. Hence \(e(S)-|S|\le 4\cdot4-2=14\). If the remainder is empty, the degree cap on at most four vertices suffices without the nonempty forest bound.

## Attempt 2. The critical parity in the least frame

In `terminal13`, S is a subset of active vertices. Put \(M=N(x)\cap S\) and \(R=S-M\). If R is empty then \(|S|\le8\) and the degree cap suffices. Otherwise `lowHits` gives \(|M|\le5\) and independence of R. The component containing a vertex of M also contains each of its neighbours in R by closure of the degree-five layer. Thus `hitIncidence` bounds its degree into R by four even when S meets several components or omits part of a component. The bounds are

\[
2e(S)\le 5|S|,\qquad
2e(S)=\operatorname{arcs}(M,S)+\operatorname{arcs}(M,R)\le9|M|\le45.
\]

The apparent failure at \(|S|=9\) would require an odd degree sum of 45. The lemma `twiceEdges` in `Small.lean` proves evenness by insertion of a vertex, adding twice its degree. Consequently the second upper bound is 44. For \(|S|\ge9\) this is at most \(2|S|+26\), and for smaller sizes the first upper bound suffices. The parity used here is that of an induced degree sum, independent of the order of the ambient graph.

## Attempt 3. Nonterminals and coverage of both wings

In `terminalOr`, deleting a degree-five nonterminal w from a frame H of minimum degree five leaves minimum degree at least four. If the deletion were 4-degenerate it would be feasible and have the same cut as a terminal deletion, contradicting nonterminal status. Thus there is a 5-core T avoiding w. Every terminal lies in T because deleting a terminal leaves a 4-degenerate graph.

For the requested low subset S containing K, `trimLayer` retains \(U=S\cap T\) and discards \(R=S-U\). The retained set contains K and is strictly smaller than S. Every vertex of U uses all its five neighbours inside T. Hence there are no edges from U to R. The exterior together with R is 3-degenerate by disjointness from T. Adding a terminal of K gives a feasible cut with half-cut equal to the optimum plus \(|R|-e(R)\). Optimality gives \(e(R)\le|R|\), so the same excess constant passes through induction. This avoids an assumption about deleting several inactive components simultaneously.

In `frameExcess`, the three terminal vertices each have three contacts outside K within H. Hence K is a triangle. The exterior is nonempty since a terminal has three neighbours there, and it is 3-degenerate by disjointness from a terminal core. If \(|A|+2\) equals the least core order, every terminal deletion is itself a least optimal core, so activity holds exactly where `terminal13` requires it. Otherwise `terminal14` suffices. Subtracting the three triangle edges and three triangle vertices gives the precise excess bound for any low subset of the wing. This discharges the condition previously open in the width audit.

## Residual and trust record

The printed type of `BL.finiteResidual` assumes order at least 16, regularity eight and failure of the partition. It combines `internal16`, `internal126` and `Uniform.residual`. The renumbered graph would be regular and have no packing. Orders 17–26 require failure of every `checkOrder` plan. Orders 27–125 require `ParamGap` or `Uniform.twoCases (n % 2)`. Neither alternative is excluded by this theorem. No inference to `BL.Target` is justified yet.

`LEAN/build.log` records a successful build including Excess. `LEAN/axioms.log` reports only `propext`, `Classical.choice` and `Quot.sound` for both public results, the five forest lemmas and the eight queried graph lemmas from Excess. I checked the declarations and the printed types against `Check.lean`, with supporting interfaces in `BanLinial.lean`, `Active.lean`, `Layer.lean`, `Cycles.lean`, `Small.lean` and `Split.lean`. The earlier width and order-16 audits cover the respective prior steps. This review relies on those recorded builds and does not attest a separate clean rebuild.

SHA-256 of the main reviewed sources, relative to the project root.

```text
f767dfb89b5716e6cc452b7680bdc2ebeb2a2ea97884b1f17222f455b81a6b69  LEAN/Excess.lean
9f177b97ad4bb0087fdf6a3c75b1ee0a49fec5406d11b15493fd11be8062f22c  LEAN/Forest.lean
f00532c88396b9bcf275f7ab86a711acb7f536dad99327dfa59f39e57019c327  LEAN/Layer.lean
8e13eb1aaf77f9529f53103f0221a3d08269ed17d58d7d6cb1018dc4e754b564  LEAN/Small.lean
1176c240902ba3e8ead429e87ccf105208d29bb2abf1eb88e7ec67b0891a8e40  LEAN/Split.lean
```

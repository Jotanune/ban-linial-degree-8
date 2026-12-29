# Adversarial review of the alternative P11 width reduction

**VALID_WITH_SCOPE** for the implication in `BL.Graph.reduceWidth`. **CONDITIONAL** for the unconditional upper bound on the order. I found no defective inference in the alternative reduction. The local excess assumption remains explicit. This is an independent internal AI source review. I did not compile the project, repeat a search or conduct external peer review.

## Scope and trust

I checked `LEAN/Width.lean` and `LEAN/Adjust.lean` against P6, P9 and P11 in `PAPER/supplement.md`, the optimum and size interfaces in `Extremal.lean` and `Small.lean`, and the crossing argument reviewed in `ADVERSARIAL_LEAN16.md`. The hypotheses are an 8-regular graph on a finite type in universe zero, order at least 27, absence of a packing, a least optimal core S and a bound on every frame relative to S. The least core exists by `leastExists`. Numbering is needed for use on an arbitrary universe. There is no parity restriction. This result bounds the order and does not exclude any root of H97.

The recorded answers to the queries in `LEAN/Check.lean` for `peelLoss`, `layerWidth`, `leftWidth`, `transferWidth`, `crossingSum`, `width125`, `terminalSpread`, `dropTerminal`, `adjust` and `reduceWidth` in `LEAN/axioms.log` list only `propext`, `Classical.choice` and `Quot.sound`. No local admission, new axiom or native decision was found in the two sources. The recorded axioms do not discharge hypotheses of the theorem.

## Challenge 1. Which optima survive?

For a terminal v of H, deleting v leaves an optimal core, and v has degree five in H. If w is adjacent to v and also has degree five in H, then H minus w is 4-degenerate by first peeling v, and its exterior is 3-degenerate by first peeling w. Equal degree losses give equal cuts. Hence w also qualifies as a terminal. In the initial right wing the seed terminal comes from the complement of the optimum given by `shiftFour`. The other two follow by adjacency. This does not require the right optimum to have minimum cardinality.

For a vertex w outside K of degree at most four in H, each terminal v in K forces degree at least four in H minus v. Thus w has degree exactly four and no neighbour in K. Dropping w from H minus v preserves cut value. Feasibility follows from heredity on the shrinking side and adjoining one vertex to a 3-degenerate exterior. The enlarged exterior contains v of degree three. The optimal dichotomy therefore makes that exterior 3-degenerate, and the shrinking side is a core by optimality. This establishes all three right terminal optima after the move. The alternative calculation needs the initial left optima and the maintained right optima only. It never assumes minimal cardinality survives a transfer.

For any subset T of the transferred vertices, count the four later neighbours of each vertex of T in the transfer order, including neighbours in the final remainder. These edges are distinct and lost on deleting T. Thus at least \(4|T|\) edges disappear, or \(8|T|\) units of `total`. Equality for the entire moved set alone would not justify this step. The induction in `adjust` proves the subset statement, including the case in which the first removed vertex does not belong to T.

## Challenge 2. Sign of the transfer deficit

Write \(f_A(P)=e(P)+e(P,A-P)\), the edge loss in A. Suppose \(f_A(P)\le3p-d\) for \(p=|P|\). For the degree-five vertices L of P in \(K\cup A\), the assumed excess gives

\[
4|L|-c\le 5|L|-e(L)-e(L,K)=f_A(L)\le3p-d.
\]

The degree sum over P is at least \(6p-|L|\) and equals \(f_A(P)+e(P)+e(P,K)\). Combining these bounds gives \(9p+5d\le4e(P)+4e(P,K)+c\). With zero deficit this yields the left width. The factor of two on internal edges in the Lean expression comes from `total`.

On the right let \(Q\) be a prefix of B, \(U=Q\cap R\), \(T=Q-R\), \(j=|Q|\), \(d=|T|\). The subset loss just proved implies

\[
f_R(U)\le f_B(Q)-f_B(T)\le3|U|-d.
\]

The restricted peeling order on B minus U gives \(e(T)+e(T,B-Q)\le3d\), hence \(e(T,U)\ge d\). Thus \(e(Q)\ge e(U)+d\). Applying the preceding layer estimate in R yields

\[
4e(Q,B-Q)\le12j-4e(U)-4d\le 3j+4e(R,K)+14.
\]

In particular there is no hidden requirement that the right prefix lie in R. The adjusted degrees are taken in \(K\cup R\), while peeling is in B.

## Challenge 3. Sufficiency and exact extent of the missing bound

For any `Frame S K A`, the three terminal vertices all have degree five and three neighbours in A. They therefore form a triangle. Put \(H=K\cup A\). It suffices to bound \(e(Y)-|Y|\) for degree-five subsets Y of H **containing K**. Indeed for \(Y=K\cup L\) this quantity equals \(e(L)+e(L,K)-|L|\). Restricting the estimate to a single connected low component or just the full low layer would require an additional argument.

* If \(|A|+2=|S|\), then for every \(v\in K\), H minus v is a least optimal core by equality of sizes. The exterior vertex v has degree five into that core. This is the P9 frame without minimization of the number of tight vertices. For the active part, the P9 cover of at most five vertices without isolates bounds the number of edges by 22, using the degree cap of five and subtracting the internal cover edges. If the exterior witness sees the whole active part, it has at most six vertices instead. The degree bound handles subsets of size at most nine, and the edge bound handles larger ones. This yields excess at most 13, once inactive components have nonpositive excess on subsets.
* Otherwise the frame inequality forces \(|A|+2>|S|\). The adjusted P11 argument applies without leastness of H minus v. The exterior is 3-degenerate as it is disjoint from a terminal core, and nonempty since a terminal has three neighbours outside H. The half-cut is \(q-1\) by adjoining v to the terminal optimum. These are the required starting properties for the active-cycle argument. Removing up to four active vertices including two in K costs at most five edges per vertex less one for their common edge. A nonempty residual forest saves another unit, giving excess at most 14. An empty residual is covered by simplicity. In both cases an inactive component with at most as many edges as vertices has the same bound on every nonempty subset by extending the subset along edges of the component.

These are mathematical interfaces for the missing Lean proofs. In particular active-cycle control, the active cover in the least case and the inactive-component bounds are not conclusions of `reduceWidth`. The adjusted wing can also attain equality of sizes, in which case the first estimate applies and implies the second.

Finally the two cuts give \(\max(q,9+t)+1\le18+(3t+27)/4\), where t is the sum of prefix lengths. Thus \(t\le59\), \(q\le68\), and by `frameBounds`, \(n+11\le2q\), so \(n\le125\). Replacing both constants by 14 would give only \(t\le60\), \(q\le69\), \(n\le127\) from this calculation. Proving the stated frame estimates suffices for the bound 125. It does not complete the later reductions or prove `BL.Target`.

## Versions reviewed

```text
68a4b3258ddcdccaf9e8ae65726f8dfe5f9d6c64a02584420102aa091e67ae51  LEAN/Width.lean
6dbb755bf293bebca408a362378fa1a6eabbc85c294eff82bf49366e2962bcc8  LEAN/Adjust.lean
f84a9c685ed67fb0e389a9975d69eaaa9eed09baf8d261c5dd58dfa9b92b146a  PAPER/supplement.md
```

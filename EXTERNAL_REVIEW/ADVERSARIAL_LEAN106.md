# Adversarial review of the order-106 proof

**VALID_WITH_SCOPE** for the corrected `BL.internal106` and `BL.residual105`. This is an independent internal source review by an AI agent using recorded output. I did not compile or run searches. This is not external human review.

## Correction to my previous assessment

**FIRST_PRECISE_GAP in the earlier manuscript.** In [the weighted audit](ADVERSARIAL_WEIGHTED.md) I incorrectly endorsed the full argument in the draft of `P12_TERMINALS.md` whose SHA-256 begins `62a23f2f`. I missed the case in which the exterior vertex sees all z selected vertices. The old bounds \(z\le8\) and maximum degree five alone do not imply \(e\le z+10\). For example, removing the edges of an eight-cycle from the complete graph of order eight leaves a simple 5-regular graph with 20 edges and excess 12. This refutes the numerical implication only. It is not a proposed frame in a counterexample. My previous assessment of the conditional implication `width105` is unaffected.

## 1. Empty remainder and borderline arithmetic

The corrected argument in `terminal10` works for every selected active subset S. If S is empty the result is immediate. Otherwise choose a selected vertex y. Its deletion from H leaves a least optimal core with a degree-four vertex by `tightPair`. In the exterior of that deletion the degree of x is at least three. Indeed if it is at most three then `lowJoin` proves equality. Passing back to the exterior of H loses at most one neighbour. Thus x has at least two neighbours outside H and at most six inside H. If the unseen remainder R is empty then \(z=|S|\le6\), so \(2e(S)\le5z\le2z+20\) and the edge cap holds as well.

If R is nonempty, `lowHits` gives exactly five neighbours of x in H and independence of R. Let C be the selected neighbours of x, of size k. For \(k\le4\), the incidence bound gives \(2e(S)\le9k\le36\). This suffices at \(z\ge8\). For \(z\le7\) use the degree cap and evenness of the degree sum. At seven vertices 35 rounds down to 34. For \(k=5\) and \(z\le9\), the mass bound excludes a core in S together with x. Sparsity gives \(e(S)+5\le3(z+1)-6\). For \(z\ge10\), a degree sum below 42 is at most 40, again by evenness.

## 2. Saturated pairs and equality at ten vertices

When k is five, C exhausts the neighbours of x in H. For an edge from C to R, the common active neighbour supplied by `activeTriangle` is seen by x by `lowHits` at the missed endpoint. It therefore belongs to C even if S omits other active vertices. This proves precisely the triangle requirement of `CoverFive`.

A vertex with four neighbours in R has exactly one neighbour in C, which must see all four by the triangle requirement. This partner is also saturated. By `satSeparate` the saturated vertices induce a graph of degree one and have no edges to the other vertices of C. Their number is even. Each contributes nine to the sum of \(d_C+2d_R\), and the rest contribute at most eight. Zero saturated vertices give at most 40. Four leave a singleton unable to have any neighbour in C or R, giving only 36. A sum of at least 42 therefore requires exactly two saturated vertices and equality. Each of the remaining three has two neighbours in C and three in R.

For \(z=10\), the pair has a common four-element neighbourhood D among the five vertices of R. Each remaining vertex of C sees at least two vertices of D. Let E consist of those vertices of D seen by at least one of the three. Each member of E sees two distinct vertices of the three by the triangle requirement and separation, as well as both members of the pair. In \(C\cup E\cup\{x\}\), every vertex of C sees x, at least one neighbour in C and at least two in E. Vertex x sees all five vertices of C. This core has order at most ten, contradicting \(n+6\le3|\mathrm{core}|\). At \(z\ge11\) the edge count 21 already suffices.

## 3. From the minimum frame to the original graph

`frameSharp` obtains an exterior witness from 3-degeneracy. The exterior is nonempty because a triangle terminal has degree five in the frame and eight overall. Every deletion of a terminal of the left frame is a least optimal core by its order. Thus `terminal10` applies to every subset in `sharpLayer`. In `noLarge105` the adjusted right side uses `frameExcess` weakened to 14. The original wings provide the two peeling chains. The adjusted wing supplies the subset transfer inequality. The triangle and the optimum supply the cut price and both core obstructions. These are the inputs of the previously reviewed `width105`.

`BL.internal106` numbers the finite graph, assumes absence of packing only for the contradiction, constructs a least optimal core and applies `noLarge105`. It transfers the packing back and uses the partition equivalence. There is no external frame, sharpness assumption, connectivity or balance condition. The order threshold includes 106 and both parities. The corresponding `BL.residual105` still permits orders 17–26 with no successful plan, and orders 27–105 with a parameter gap or a projected second expansion. Those cases are not excluded here.

## Evidence

`LEAN/build.log` records a successful build including Saturated. The printed types in `LEAN/axioms.log` agree with the source. The only recorded axioms for both public results and the eight queried graph lemmas from Saturated are `propext`, `Classical.choice` and `Quot.sound`. I checked the relevant hypotheses of `lowJoin`, `tightPair`, `activeTriangle` and `mass` in the sources, alongside the prior reviews of the width, excess and interval reductions. The present report supersedes the earlier assessment of the manuscript's empty-remainder case. It does not certify the full target.

SHA-256 of principal sources reviewed.

```text
775fdd90356929ee1084b06d490f82ee2cc487d48d4bd806c6526e24514425cb  LEAN/Saturated.lean
d75dc831b9f0e588c4ffd1821ceb9f9019b7b4b988ad9d4cb0dc0d8432579a32  LEAN/P12_TERMINALS.md
7709a883ca70b9f043d207aa0d1e0d2186e35fa5060b1bf7beb84e1748a3be49  LEAN/Weighted.lean
f767dfb89b5716e6cc452b7680bdc2ebeb2a2ea97884b1f17222f455b81a6b69  LEAN/Excess.lean
53b3c314670c260d8725386c7c7a89cc6f2bb845c2c936fd65b0ac3b25a0da9e  LEAN/NextRows.lean
```

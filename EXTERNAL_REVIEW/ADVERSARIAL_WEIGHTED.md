# Adversarial review of the weighted P12 reduction

**VALID_WITH_SCOPE** for the implication in `BL.Graph.width105`. **CONDITIONAL** for the Lean exclusion of orders 106 and above. This is an independent internal AI source review. I read the recorded build and did not compile or run searches.

## 1. Weighting

Let H be the minimum frame, B its exterior and \(t=3|B|-6-e(B)\). In `inactiveWeight` the discarded set R and B together lie outside a core. Their union is 3-degenerate. Each vertex of R has three neighbours in B, so the sparse edge bound on the union gives \(e(R)\le t\). For nonempty R, \(e(R)\ge |R|\) would contradict `cycleActivation` in `Cycles.lean`. Its hypotheses hold because a retained active vertex of K has no neighbour in R. Thus

\[
(1+t)e(R)\le t+t(|R|-1)=t|R|.
\]

The empty case gives zero on both sides. No division by t is needed. For each nonterminal, `weightedLayer` retains the intersection with a 5-core omitting that vertex. Every vertex of K survives because its deletion leaves a 4-degenerate graph. Each retained low vertex uses all its neighbours in H inside that 5-core. There are no edges between retained and removed low vertices and the induction strictly decreases size. The two terminal caps are charged only once. The result on every low set Y containing K is

\[
(1+t)e(Y)\le21+(|Y|+10)t.
\]

## 2. Crossing inequalities

Write \(a=|A|\), \(b=|B|\), \(m=\operatorname{cut}(S)/2\) for the least optimal core S. Then \(n=a+b+3\), \(a\le b\), \(m=b+7+t\). The last equality uses the cut of B and \(m\ge b+7\) from `frameBounds`, so natural subtraction is exact. Let the left prefix have l low and h higher vertices. The right prefix length j includes all moved vertices in that prefix.

The left incidence estimate gives \(2l+3\le3h+e(K\cup L)\) with L the l low vertices. Substituting the weighted estimate and defining \(x=3h+10-l\) yields \(3h+2\le x(t+2)\). The cast in `lossNumerical` uses that l does not exceed the prefix length. The two widths are at most \(9+l\) and \(9+(3j+14)/4\), respectively. The second follows from `transferWidth` and the nine contacts of B with K.

An independent elimination recovers the hypotheses of `Cross.obstruction`. Let Z and W be the crossing sets and p denote half-cut. Their summed half-cut is at most \(m+41/2+l+3j/4\). Both cost at least m. Sparsity gives \(p(Z)\ge9+h+l+j\). The complementary penalty gives \(p(W)\ge a-h-l+j+5\). Both sides of W have at least four vertices since their common cut is at least \(2m\), each vertex contributes at most eight, and \(b\ge52\) for \(n\ge106\). Consequently

\[
j+4h\le46,\qquad
m\le41/2+l+3j/4,\qquad
a\le31/2+h+2l-j/4.
\]

The first two give \(m\le65-x\), hence \(x+t\le6\). The last two give \(3a+b+t\le60+3h+7l\). Since \(a+b\ge103\) and \(b\le58-x-t\), substitution gives \(42+6x+2t\le16h\). The integer obstruction applies with no parity condition.

## 3. Integration and the proposed terminal argument

The intermediate witnesses in `reduceWidth` in `Adjust.lean` suffice once the sharp estimate is proved. Its conclusion alone exposes only an order bound. Reuse the construction before the call to `width125`.

* The left `Frame` is the record used to obtain `aa`, with `size` proving \(|A|+2=|S|\). Both chains, the complement identity, disjointness, two core obstructions, triangle thinness, nine contacts on B, cut price and right transfer estimates are already supplied at that call.
* Use `frameExcess` from `Excess.lean` on the adjusted frame used for `bb`. Its bound is 13 or 14 and either yields the required 14.
* The missing Lean premise `sharpLayer (K ∪ A) K` requires both \(e(U)\le21\) and \(e(U)\le|U|+10\) for every terminal subset U containing K in the minimum left frame. All terminal deletions there have least order. The existing excess bound 13 is insufficient.

I found the manuscript argument in `LEAN/P12_TERMINALS.md` sufficient for this premise. When k is five the cover C exhausts the neighbours of the exterior witness inside H even for a nonclosed U. Every saturated vertex therefore forces a saturated partner. Two pairs leave a fifth vertex contributing zero. At 21 edges equality forces a single pair and a triangle. At order ten the set C together with the witness and E has minimum degree four and at most ten vertices, contradicting mass. This is a source-level mathematical check. The manuscript does not itself supply a Lean proof or an application of `width105`.

## Evidence

I compared P12 in `PAPER/supplement.md` with the sources above and the preceding width and excess audits. `LEAN/build.log` records a successful build including Weighted. `LEAN/axioms.log` lists only `propext`, `Classical.choice` and `Quot.sound` for `inactiveWeight`, `weightedLayer`, `weightedPrefix`, `lossNumerical` and `width105`. This does not discharge their hypotheses.

SHA-256 of principal sources reviewed.

```text
7709a883ca70b9f043d207aa0d1e0d2186e35fa5060b1bf7beb84e1748a3be49  LEAN/Weighted.lean
8af3b48c40e3ec84c000149f2f307c56192b2576a32dd63d7f95113d3045c043  LEAN/Cross.lean
6dbb755bf293bebca408a362378fa1a6eabbc85c294eff82bf49366e2962bcc8  LEAN/Adjust.lean
f767dfb89b5716e6cc452b7680bdc2ebeb2a2ea97884b1f17222f455b81a6b69  LEAN/Excess.lean
62a23f2f2fe28f21fa2ef72599e5c29c08a778e758cd9020f235df30095a8391  LEAN/P12_TERMINALS.md
```

# Proof obligations and dependency graph

This file describes the Lean proof for finite simple 8-regular graphs of order at least 16. The exact declaration graph is in [dependencies.log](dependencies.log). Each JSON line records a declaration, its module, its kind, the unsafe flag and the constants used in the type and body. [InspectDeps.lean](InspectDeps.lean) extracts this information from the checked environment. Run [audit_closure.py](audit_closure.py) to check reachability and trust boundaries. The schematic arrows below point from a theorem to what it uses.

```text
BL.internal_of_relation ── BL.banLinial : BL.Target
                            └─ Mask.twoRemaining
                               ├─ Mask.toTarget
                               │  ├─ internal16
                               │  ├─ internal106
                               │  └─ Mask.root_cases
                               │     ├─ middleDeficit, leastExists
                               │     ├─ firstLow, nextLow, flatTwo, jumpThree
                               │     └─ Mask.least_root
                               └─ Mask.excluded0 … Mask.excluded6
                                  ├─ Mask.accepted0 … Mask.accepted6
                                  └─ Mask.accept_sound
                                     └─ Mask.visit_sound
                                        ├─ reuse_sound → Refuted.project
                                        ├─ remember_sound, rows_sound
                                        └─ Live.child
                                           ├─ Live.cover
                                           │  ├─ Model.demand
                                           │  ├─ Model.valid
                                           │  └─ Model.step
                                           └─ cover_ok → maskCover_ok

BL.viaCheckpoint : BL.Target
  ├─ residual105 → internal16, internal106 and finiteRows
  ├─ internal17_26 → smallParameters, least_root, profiles 0 and 1
  ├─ Mask.noParamGap → normalParameters, profiles 2 through 6
  └─ Uniform.noRemainingRows
     ├─ rows06_ok, rows07_ok, rows16_ok, rows17_ok
     ├─ toLive5, plainRange, Refuted.project
     └─ profiles 0 and 1
```

The two assemblies share lemmas and the seven certificate theorems. Neither uses the other. The second explicitly closes the three alternatives of the earlier checkpoint. The first removes the need to pass through the old row and order interfaces.

## 1. Statement and global reductions

[BanLinial.lean](BanLinial.lean) defines a natural-valued adjacency function bounded by one, symmetric and zero on the diagonal. Summing a row over a set gives the induced degree there. A core is a nonempty vertex set whose members have at least four neighbors in the set. Packing means two disjoint cores. An internal partition consists of a core and its complement, also a core.

`Graph.equivalence` extends a packing by maximizing the internal degree sum subject to keeping the two cores on opposite sides. A free vertex with at most three neighbors on its side would improve that sum by moving. The converse takes the two classes. Failure of packing implies that in every complementary pair at least one member is 3-degenerate. In particular every subset of the complement of a core is 3-degenerate.

`numberedReg` and `numberedBack` transport regularity and packing through an equivalence with a finite initial segment. This allows the finite state theory to work in universe zero. The public theorem remains universe-polymorphic. [BLStatement.lean](BLStatement.lean) gives a second formulation on any finite type with only a symmetric irreflexive binary relation. It supplies enumeration and equality classically and proves the row-sum identity with the cardinality of a neighbor set.

| Order | Proved result | Evidence |
|---|---|---|
| 16 | `BL.internal16` | [Frontier](Frontier.lean), [Transport16](Transport16.lean), [ElevenProof](ElevenProof.lean). A hypothetical obstruction has an eleven-vertex restriction. The ten-vertex base has four or five low vertices. Both cases are closed by kernel-checked finite tests. |
| 17–105 | `BL.Mask.root_cases` applied to the seven exclusions | [Parameters](Parameters.lean), [BLRoots](BLRoots.lean), [BLResults](BLResults.lean), [BLSeparate](BLSeparate.lean). Both parities are included. |
| 106 and above | `BL.internal106` | [Saturated](Saturated.lean), [Weighted](Weighted.lean), [Cross](Cross.lean). The least optimum supplies the terminal-layer and width hypotheses for `noLarge105`. This branch is independent of the seven native checks. |

## 2. Reducing the middle orders to seven profiles

Write $n=2m+e$ with $e=0$ or $1$. For any set $X$, let $E(X)$ be its edge count and $c(X)$ its cut size. The Lean function `total` is $2E(X)$. Choose a set $M$ with the largest edge count among sets of size $m$. The definition of the nonnegative deficit is

$$E(M)=3m-6-D.$$

Call a side feasible when both it and its complement are 4-degenerate. Under failure of packing choose an optimum maximizing the sum of the two internal degree sums on feasible pairs. Among optimal sides inducing cores take one of smallest cardinality, $S$. These choices use `middleDeficit` and `leastExists`. The latter minimizes among optimal core sides, so it requires no uniqueness of a core or maximum.

[TwoFree](TwoFree.lean), [Incidence](Incidence.lean), [P10Jump](P10Jump.lean) and [Parameters](Parameters.lean) prove the incidence and deficit restrictions used here. In particular

* `firstLow` gives $m\le |S^c|\le m+1$ and $c(S)=2(|S^c|+6+D)$. Put $k=|S^c|-m$.
* `flatTwo` gives a maximum at size $m-2$ with the same deficit. `nextLow` gives either $c(S)\le 2(m+6+D)$ or $61(4+2D)\le 6(m+e+2)+122e$.
* For a maximum $X$ of size $m-3$, `jumpThree` gives either the same deficit with $122D\le 6|X^c|+122e$, or deficit $D-1$ with $1\le D\le e+1$ and $|X^c|\ge 37$ if $D>e$.
* Optimality and the degree-sum identity give $c(Y)\ge 2(m+6+D+k)$ for every feasible $Y$. This is the `price` field of `Mask.Range`.

For $k=0$ use the normal profile when $D\le e$. If $D>e$, the last incidence alternatives and $n\le 105$ imply $m+e\ge 18$ and $D\le e+2$. For $k=1$ the second alternative of `nextLow` is necessary. It implies $D\le e$ throughout the range. If $m+e<39$, it forces $e=1,D=0,m\ge 18$. All implications, including these boundaries, are proved in `root_cases`. Overlap in the sufficient bounds of different profiles is harmless.

| File | Parity e | k | Lower bound on m | Upper bound on D | Visits | Input bytes |
|---|---:|---:|---:|---:|---:|---:|
| p0 | 0 | 0 | 9 | 0 | 497,023 | 48,081,965 |
| p1 | 1 | 0 | 8 | 1 | 282,037 | 12,238,111 |
| p2 | 0 | 0 | 18 | 2 | 299,896 | 36,149,537 |
| p3 | 1 | 0 | 17 | 3 | 66,044 | 4,904,295 |
| p4 | 0 | 1 | 39 | 0 | 1,052,609 | 75,147,527 |
| p5 | 1 | 1 | 38 | 1 | 343,509 | 33,274,263 |
| p6 | 1 | 1 | 18 | 0 | 281,370 | 18,440,878 |

`Limits` stores the floor on $m$, the allowance above $e$ for $D$, and the rank $k$. The profile bound is independent of the subsequent adaptive lower bound on $m$. The root has a marked triangle with three contacts from each mark to each side. Its two size offsets are $1-k,2-e+k$ and its two deficit coordinates are $e,1+2k$. [BLRoots](BLRoots.lean) proves these identities from the triangle on two vertices of $S$ and one of $S^c$.

## 3. Why an accepted stream excludes a mathematical graph

The computable definitions are in [BLMachine.lean](BLMachine.lean), which imports only Init. The following implications use the ordinary Lean axioms for extensionality, choice and quotients.

1. **Realization.** [BLMask](BLMask.lean) and [BLBits](BLBits.lean) interpret the marked vertices by an injection and the unmarked vertices by two disjoint 3-degenerate sets. Adjacencies, contacts, sizes and excesses agree with the graph. Binary masks describe subsets of the current marks. The bit counts are proved to be cardinalities, including the fast path using the population table for bytes.
2. **Necessary inequalities.** [BLBounds](BLBounds.lean) and [BLScreen](BLScreen.lean) derive the lower bound on $m$, upper bounds on excess, the corrections at sizes zero, one and two, and the exclusion of a dense core. [BLPrice](BLPrice.lean) proves the additional cut bound. If a 4-degenerate set has at least $m+k$ vertices, either it is 3-degenerate and the propagation bound applies, or its complement is 3-degenerate and the pair is feasible. The erasure test verifies the necessary degeneracy in each application. The external solver does not get to assert it.
3. **Demands.** [BLDemand](BLDemand.lean) proves that a live state passing the hint tests has a suitable witness in an indicated remainder. A contradiction hint proposes no side, so successful validation of such a hint rules out the state. For a one-sided or two-sided demand the marked part of a candidate low-degree set is protected by explicit contact tests. Consequently the witness is free.
4. **Joined remainders.** For the additional demand, take marked sets $B\subseteq W$ where $B$ is a core and $|W|<2m+e$. The nonempty complement of $W$ lies in the complement of $B$ and is 3-degenerate. A low vertex there has at least five neighbors in $W$. Every mark outside $W$ has at most four neighbors in $W$ by the checked demand. The witness therefore belongs to one of the two free sets. Its degree within that free set together with all marks outside $W$ is at most three. This is `Model.unite`. The two nonemptiness tests apply to the core and to the complement of $W$.
5. **Rows.** [BLStep](BLStep.lean) proves that marking the witness preserves the model. [BLRows](BLRows.lean) gives its row $z,d,Q$, consisting of the free side, its degree there and its neighbors among the marks. All degrees from zero through three are considered. For a true row the selected contacts have positive capacity, $d+|Q|\le 8$, and the low-degree and subset inequalities hold. The extra demand, when present, gives $|Q\cap W|\ge 5$.
6. **Exhaustive intervals.** [BLCover](BLCover.lean) proves that processing an interval containing a valid row retains that row. Clipping takes account of saturated total and low-degree constraints. The lower tests use the largest available intersection, the upper tests the smallest mandatory one. An equality can force bits. A split checks both children and a terminal retained interval is a singleton. `Live.child` links coverage to a live successor. Coverage can retain superfluous rows.
7. **Reuse.** [P10Projection](P10Projection.lean) verifies each explicit map to a stored state, including optional reversal of the two sides. The checker verifies the kept labels, disjoint discarded masks, exact adjacency and contact data, both offsets, and deletion orders witnessing 3-degeneracy after the other marks return to free sets. Neither a hash match nor an external symmetry claim proves reuse.
8. **Composition.** [BLStream](BLStream.lean) proves that the table contains only refuted states. A state can be saved only after all of its children are refuted. Reuse requires an earlier entry and a valid projection. The depth budget decreases along a path. Missing bytes, malformed hints and exhausted depth fail. `accept` starts with an empty table and requires exact end of input. `accept_sound` proves that successful evaluation implies `Refuted` for the supplied profile and root.

[BLResults](BLResults.lean) specializes soundness to the seven Boolean results. The only uses of `native_decide` in the project proof are these concrete checks, one in each `BLCert` module. See [README](README.md) for the trust implications. The C++ programs, diagnostics and historical A61 reports are outside the mathematical premises.

## 4. Closing the earlier residual disjunction

[BLCheckpoint](BLCheckpoint.lean) proves the following more explicit assembly.

* For **17–26**, `smallParameters` forces $D\le e$ and $c(S)=2(m+6+D)$. The first incidence result gives $|S^c|=m$. This yields the normal root of the correct parity. The two normal certificates prove `BL.internal17_26`. It does not extrapolate the special eleven-vertex reduction at order 16.
* For **27–105**, if the parameter gap occurs, [BLSeparate](BLSeparate.lean) applies the five other exclusions. The conclusion `Mask.noParamGap` under failure of packing holds already for 17–105, for every choice quantified in `ParamGap`.
* The other branch has a projected table from one of the four lists in [NextRows](NextRows.lean). The four list lengths are 7, 8, 6 and 7. The certificates `rows06_ok`, `rows07_ok`, `rows16_ok`, `rows17_ok` check all 28 entries by kernel reduction. They compare the two five-mark representations, including twice the edge count on each pair of labels, the two side sizes, the excess at the empty mask and all contacts. `toLive5` transports realization of the old table to the new state. Returning label 3 to the first free set and label 4 to the second gives a verified projection to the already excluded triangle of that parity. The projection is checked even for the entries of degree two. `Uniform.noRemainingRows` excludes this alternative.
* `BL.viaCheckpoint` applies these results to `BL.residual105`. This is a second proof term of the exact target. Neither this route nor the shorter assembly uses a false search return as evidence of exhaustion.

## 5. Relation to the research record

A60 with the corrected P11 remains the canonical mathematical argument. The 96 P10 jobs and both H97 roots of A61 retain their original computational status. The Lean proof establishes the same target using a revised middle-order reduction and seven independently checkable data streams. It does not certify every line of the historical search programs or every numbered statement of A60. The incidence argument, deficit bounds and root split discharge the role of the intermediate restrictions needed through P40. The two normal certificates serve both the small orders and the 28 remaining rows.

The theorem statements contain no open semantic premise. The remaining trust in native evaluation is explicit. Internal adversarial review is documented in [AUDIT_FINAL.md](AUDIT_FINAL.md). No external human review is claimed.


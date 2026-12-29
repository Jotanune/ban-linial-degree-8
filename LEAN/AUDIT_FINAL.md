# F3ah independent audit of the Lean theorem

**Verdict — VALID_WITH_SCOPE**, 27 December 2026. I found no missing case,
additional mathematical hypothesis or invalid proof link in
`BL.banLinial : BL.Target.{u}`. The scope is the whole order range in
[GOAL](README.md#statement), with the native evaluation trust described below.
I am a separate reviewing agent. I did not write the theorem, checker,
generator or certificates. This is an internal audit. External human review
and an audit of the compiler itself remain outside its scope.

## What the theorem says

I inspected the checked declarations and [BanLinial.lean](BanLinial.lean).
`Target` universally quantifies over `V : Type u`, its finite enumeration,
decidable equality and a graph. The only premises after those data are
degree eight at **every** vertex and cardinality at least 16. Natural
adjacency values bounded by one, symmetry and a zero diagonal describe
exactly simple undirected graphs. Taking the indicator of the edge relation
gives the reverse encoding. Summing that indicator over a finite set counts
its neighbors once each.

`internal` requires `core A` and `core Aᶜ`. Each core is nonempty and every
member has at least four neighbors in it. There is no balance, connectedness
or labeling condition. `Graph.equivalence` extends disjoint cores to an
internal partition by maximizing the internal degree sum while keeping
the two cores on opposite sides. Moving a free vertex with at most three
neighbors on its side would strictly improve this sum. The converse takes
the two complementary classes. I also checked [BLStatement.lean](BLStatement.lean)
and the printed type of `BL.internal_of_relation`. It supplies the finite
enumeration and equality classically and states disjointness, coverage,
nonemptiness and both neighbor counts directly for a symmetric, irreflexive
relation on any finite type.

## Coverage and attempted falsification

[BLFinal](BLFinal.lean) applies `twoRemaining` to two proved exclusions.
[BLSeparate](BLSeparate.lean) and [BLResults](BLResults.lean) supply the rest.
[BLRoots](BLRoots.lean) splits at exactly 16 and at 106. The relabeling in
[Frontier](Frontier.lean) uses an equivalence with `Fin (card V)` and
transports both regularity and disjoint cores.

* **16.** `sixteenShape` and `Eleven.real` give an eleven-vertex restriction
  with four or five low vertices in its ten-vertex base. Ordering within
  equal degree classes is justified by `orderedKind`. The two cases use
  `Eleven.no4` and `Eleven.no5`, with branch checks by kernel reduction.
* **106 and above.** `internal106` obtains a least optimal core under failure
  of packing. `noLarge105` in [Saturated](Saturated.lean) supplies the frame
  and sharpness hypotheses to `width105` in [Weighted](Weighted.lean).
  The contradiction uses `Cross.obstruction`. No numerical sharpness
  example or unfinished finite search is a premise.
* **17 through 105.** Write `n = 2m + e`, with `e = 0` or `1`. The
  middle maximum and least optimal core are obtained by existence theorems.
  [Parameters](Parameters.lean) gives `|Sᶜ| = m + k` with `k ∈ {0,1}` and
  `cut S = 2(m+k+6+D)`. Optimality gives the cut bound for **all** feasible
  sets. `least_root` constructs the triangle model, including both
  3-degenerate remainders, their sizes, excesses and contacts.

| Streams | e | k | Lower bound on m | Upper bound on D |
|---|---|---|---|---|
| 0, 1 | 0, 1 respectively | 0 | 9 − e | e |
| 2, 3 | 0, 1 respectively | 0 | 18 − e | e + 2 |
| 4, 5 | 0, 1 respectively | 1 | 39 − e | e |
| 6 | 1 | 1 | 18 | 0 |

For `k = 1`, `nextLow` forces `244 + 122(D−e) ≤ 6(m+e+2)`, so
`D ≤ e`. Below `m+e = 39` this forces `e = 1, D = 0, m ≥ 18`.
For `k = 0, D > e`, `jumpThree` gives either
`122(D−e) ≤ 6(m+e+3)` or `D ≤ e+1` with `m+e+3 ≥ 37`. Both yield
the second row since `m+e ≤ 53`. An independent arithmetic check over
`17 ≤ n ≤ 105`, both ranks and `0 ≤ D ≤ 3m−6` found no uncovered tuple
satisfying these necessary inequalities. The proof uses `root_cases`
directly. The old `residual105` and `noParamGap` are absent from its
dependency path.

## Can an invalid stream close a live state?

I traced [BLMachine](BLMachine.lean) against the following proof obligations.

* `BLBits` relates masked counts to finite sets and twice the edge count
  to the degree sum. `BLBounds`, `BLScreen` and `BLPrice` justify the
  floor, small-set corrections, cap, density, peeling and cut filters.
  `Model.demand` in `BLDemand` handles every hint. In the join case the
  complement is nonempty and its low vertex must have five neighbors in
  the marked block. The test on the remaining marks forces that vertex
  into one of the free sides.
* `Model.step` preserves an actual graph realization, including the new
  adjacency row and both contact counts. `BLRows` and `BLCover` prove
  that any valid witness survives clipping, splits and saturated bounds.
  Both sides and degrees zero through three occur in `lanes`. Thus
  `Live.child` guarantees a live child of any live state after a successful
  expansion, even when the stream proposes pruning the whole interval.
* [P10Projection](P10Projection.lean) proves that a live source realizes
  the cached target under a checked projection. It checks retained
  cardinality, disjoint removals, peeling, the edge table, both sides'
  sizes, excesses and contacts, including a possible side swap.
  [BLStream](BLStream.lean) starts with an empty table and stores a state
  only after all children succeed. Reuse requires an existing entry and
  that projection. This excludes circular reliance on an unfinished node.
* Exhaustion of traversal depth, mask fuel or digit fuel fails. Successful
  acceptance requires the final byte position to equal the UTF-8 length.
  The probe rejects a reference to the empty table and an overlong integer
  by kernel reduction. The separate `MaskSample` build checks include a
  truncated stream and a trailing byte. Soundness follows from
  `visit_sound` for arbitrary input, independently of these spot checks.

## Evidence and trust boundary

I inspected the successful active build, [axiom report](axioms.log) and
[declaration graph](dependencies.log). I ran [AdversaryProbe](AdversaryProbe.lean)
with `lean --stdin` against the active project and checked the result against
a separate traversal of the graph rooted only at `BL.banLinial`. Reproduce
after a build from this directory with `lake env lean AdversaryProbe.lean`.
The clean build is a separate integrator check. I did not rerun A61.

* **9,471 declarations in 347 modules**, including 2,094 declarations in
  62 project modules. All resolved. No unsafe or partial declaration,
  `sorryAx`, project axiom or theorem cycle was found. All nontrivial
  strongly connected components consisted of inductive types and constructors.
* The seven reachable string literals matched `Certificates/p0.bl` through
  `p6.bl`, totaling **228,236,576 bytes**. Each native decision depends on
  its own certificate module, `BLMachine` and Lean's `Init` modules only.
  A source scan found no project compiler override, foreign binding or
  custom elaboration hook in the proof imports. The C++ generator and its
  statistics are outside the proof.
* `#print axioms BL.banLinial` reports `propext`, `Classical.choice`,
  `Quot.sound` and `Lean.ofReduceBool`. Traversing the types of axioms and
  opaque bodies also reaches `Lean.trustCompiler : True` via
  `Lean.ofReduceBool → Lean.reduceBool` in `Init/Core.lean`. This is Lean's
  compiler trust marker. The only direct uses of `Lean.ofReduceBool` are
  the seven `accepted0` through `accepted6` proof auxiliaries. When the
  traversal stops at those seven theorems, only the first three axioms
  remain. The same holds for `Mask.accept_sound`, `Mask.toTarget`,
  `internal16` and `internal106` individually. The seven evaluations rely on correct Lean compilation,
  interpretation and runtime primitives. This audit makes no claim of
  kernel-only evaluation for them.

Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The 77 project source files in the import closure of `BLFinal` and seven
stream files matched between the workspace and the active Linux build.
Their combined SHA-256 is
`410d21fabd21ef912bf3886a75698dafb8caceba1c430d202e7080f5da446f80`.
This hashes the concatenated lines `<lowercase SHA-256>  <relative path>\n`
in path order, with two spaces, forward slashes and LF.
The separate relation bridge has SHA-256
`ca99f15d1d0a9864a09393a3e76bb77c0f882ace7e5a26c525c8b4eb0e497d91`.
Changes to these inputs or to the toolchain require renewed checks of
the affected links.

## F3aj addendum · 27 December 2026

**VALID_WITH_SCOPE** for the three new results in [BLCheckpoint.lean](BLCheckpoint.lean),
SHA-256 `2bf1cf4d5d2becb43105eb98ba3a5dca659ed44fcf85ada2bdce3593c19f4be5`.
I inspected the source, printed Lean report and updated dependency graph without
rebuilding. The native trust boundary above is unchanged.

* **`Uniform.noRemainingRows`.** The four lists in `NextRows` have 7, 8,
  6 and 7 entries. I independently checked all 28 projections. Returning
  mark 3 to the first side and 4 to the second restores the triangle,
  both sizes, contacts and deficits. In both degree-two rows the second
  deficit drops by one on removal and recovers on return. The four
  `rows*_ok` checks use kernel reduction. `toLive5` transports an actual
  realization via the embedding, recovering deficits from empty-set
  excess and adjacency from pair totals, including the diagonal.
  `noFifth` identifies the graph parity before applying the normal root.
  This excludes realizations in the stated `Projects` predicate.
* **`internal17_26`.** Both endpoints are included. `smallParameters`
  and `firstLow` give `D ≤ e` and `|Sᶜ| = m` for the same optimum.
  Relabeling carries the packing back. Both new branch proofs reach
  exactly streams 0 and 1.
* **`viaCheckpoint`.** Of 11,917 declarations in the combined report,
  10,361 are reachable from this proof. `residual105` depends on none of
  the new proofs or the seven streams. The small-order and row branches above
  and `noParamGap` (streams 2–6) exhaust its alternatives. No path reaches
  `banLinial`, `Mask.twoRemaining` or `Mask.toTarget`. I found no cycle
  or uncovered case.

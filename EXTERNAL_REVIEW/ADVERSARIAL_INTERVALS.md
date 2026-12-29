# Adversarial review of interval certificates and the second H97 expansion

**VALID_WITH_SCOPE.** The four interval proofs cover the necessary second expansion after the first symmetry reduction. The 28 listed alternatives are an upper cover, with the parent state part of each alternative. No impossibility of all descendants follows. I reviewed sources and recorded output independently as an AI agent. I did not compile or run searches. This is not external human review.

## 1. Signs and endpoint choices

I compared `intervalNecessary` in `Intervals.lean` against `keep` and `test_spec` in `Reflection.lean` and the updates in `Transfer.lean`. Write \(L\subseteq Q\subseteq U\) for the two endpoints and the actual mask. Every sample constraint is an upper bound. Rejection needs a lower bound on its left side.

| Term depending on Q | Lower bound in the certificate |
|---|---|
| \(+\lvert S\cap Q\rvert\) in the edge test | \(+\lvert S\cap L\rvert\) |
| \(8-d-\lvert Q\rvert+\lvert S\cap Q\rvert\) on the opposite side | \(8-d-\lvert U\rvert+\lvert S\cap L\rvert\) |
| \(-\lvert S\cap Q\rvert\) on the witness side | \(-\lvert S\cap U\rvert\) |

The second bound remains sound when the endpoints cannot simultaneously attain both minima. It can be weaker than \(8-d-\lvert U\setminus S\rvert\). The first test preserves the guard \(|S|\ge2\). The other two retain their respective side and size shifts, even for the empty sample. Arithmetic involving signed terms is over the integers.

For `viable`, a nonempty Q implies a nonempty U. Positive contacts and the blocked upper bound pass to L. The nonnegative lower constraint on \(8-d-|Q|\) passes to L, and the upper constraint passes to U. Reversing these last two endpoints could reject a valid mask. No such reversal occurs.

## 2. Attempts to accept incomplete certificates

* A halt returns false. A fork needs both children to succeed. According to membership of its label in Q, either erasing it from U or inserting it into L preserves the interval containing Q. This works even for a repeated label or a label outside U. Empty or inconsistent intervals off the actual path cannot hide a valid Q.
* A sample must be a subset of the marked set and must violate the relaxed test. A capacity leaf must fail viability. By the previous checks neither can discard a Q satisfying `keep`.
* A retained leaf needs equal endpoints and a successful permission test. Hence Q is exactly the allowed mask. The permissive interface could retain many rows, but it does not refute them. Here `listed` checks membership of the complete triple, including side and degree. A missing allowed triple on a live path cannot pass. An extra listed triple merely weakens the cover.

The relevant theorem is `maskSound`. It proves permission of every actual kept mask, without asserting a converse or that every permitted row is realizable.

## 3. From Projects to 28 pending rows

`intervalStep` requires a fresh label, the size guard and an actual branch verdict. It uses `Mirror.cover` to obtain a projected child of the indexed step. That proof transports the demand to the witness, relabels a child and recovers a row of the original options. Membership in `options` gives the two choices of side, the two candidate degrees 2 and 3, a subset mask and a successful `keep` test. The interval checker starts from the empty lower endpoint and all marked labels as upper endpoint. The same row therefore survives `listedStep` with its projected child. There is no assumption that a table without a valid step is impossible.

I traced the retain leaves against the lists in `NextRows.lean`. The first expansion uses label 3, side false and degree 3. The second uses fresh label 4 and `.rest true`, which enables only side true. The table encodes a mask Q by \(\sum_{i\in Q}2^i\).

| Parity | Parent mask | Degree 2 masks | Degree 3 masks | Count |
|---|---:|---|---|---:|
| Even | 6 | 15 | 6, 7, 11, 13, 14, 15 | 7 |
| Even | 7 | 7 | 3, 5, 6, 7, 11, 13, 14 | 8 |
| Odd | 6 | none | 6, 7, 11, 13, 14, 15 | 6 |
| Odd | 7 | none | 3, 5, 6, 7, 11, 13, 14 | 7 |

Each list is distinct internally. Masks repeated at another degree or parent are separate alternatives. The four checks use `decide +kernel`. The restriction to two parents per parity comes from `Split.firstSplit` and its relabelling of the other two-element masks. `rowsCover` requires parity at most one, as supplied by reduction modulo two.

The printed type of `BL.Uniform.finiteRows` takes a finite graph in any universe, regularity eight, order at least 16 and failure of an internal partition. It preserves the numbered graph's regularity and failure of packing and bounds the order between 17 and 125. For 17–26 every plan would fail `checkOrder`. For 27–125 the conclusion remains a disjunction of `ParamGap` and the projected rows for the corresponding parity. It does not assert that every hypothetical counterexample projects to one of the 28 rows unconditionally. Further exclusions and the other residual obligations remain open.

## Evidence

`LEAN/build.log` records successful builds of Intervals and NextRows. `LEAN/axioms.log` records only `propext`, `Classical.choice` and `Quot.sound` for the four interval soundness steps, four mask checks, `rowsCover` and `finiteRows`. I also checked the hint and guard definitions in `Checker.lean`, the transfer formulas and the previously reviewed `finiteResidual` interface. This is not a fresh rebuild.

SHA-256 of principal sources reviewed.

```text
d139903dfd472333e879f0f2d836330b4aae0ea0ce10e236e95cd51c46568c50  LEAN/Intervals.lean
53b3c314670c260d8725386c7c7a89cc6f2bb845c2c936fd65b0ac3b25a0da9e  LEAN/NextRows.lean
1176c240902ba3e8ead429e87ccf105208d29bb2abf1eb88e7ec67b0891a8e40  LEAN/Split.lean
5b67ff3c16151e817a9eb8edabfb225b1156c1478e44200ca97e55f057b3dd06  LEAN/Mirror.lean
e493be242962fb8e6e20cb71d1b9fcca82d48fa461f175cd77406b69387a2c02  LEAN/Reflection.lean
```

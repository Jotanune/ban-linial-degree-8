# Guide for independent reviewers

**Internal Partitions of 8-Regular Graphs**  
Javier Núñez Gallego-Albertos

The claim is confined to degree eight. For every finite simple 8-regular graph with at least 16 vertices there are two disjoint nonempty vertex sets whose union is the full vertex set, and every vertex has at least four neighbours in the set containing it. No hypothesis restricts the relative sizes of the sets or the connectivity of the graph.

## Mathematical review

Start with the [two-page overview](PAPER/summary.pdf), [article](PAPER/main.pdf) and [full English supplement](PAPER/supplement.pdf). These present the shorter route A61. A reader can review the argument in English without the historical notes.

* Check the extension from two disjoint cores to a partition and the passage to the extremal cut. Check that the use of optimality is limited to the sets for which it has been established.
* Examine the coverage of orders 16–26 by the two P10 regions and the subsequent reductions through P40. Check the strict crossing in P11, the two alternatives for the complementary set and the inequalities used in P12. The [P11 amendment](FINAL_PROOF/P11_CORRECTION.md) supersedes the older crossing argument in both historical routes.
* Check how the residual cases lead to the two parity roots of H97, and how the extension and pruning rules preserve any hypothetical counterexample. See [P10](REPRODUCIBILITY/P10.md) and [H97](REPRODUCIBILITY/H97.md) for the scope of the independent checks.

The original route A60 runs through P90. Its [audit](AUDIT60.md), the [A61 audit](AUDIT61.md), [dependency maps](FINAL_PROOF/ROUTES.md) and frozen sources in `FINAL_PROOF/candidate.zip` are historical evidence. The [replay guide](REPRODUCIBILITY/README.md) covers the 96 P10 jobs and both H97 roots. Those computations are separate from the seven formal certificates.

## Formal review

Read [BLStatement.lean](LEAN/BLStatement.lean) for the relation formulation and [OBLIGATIONS.md](LEAN/OBLIGATIONS.md) for the proof dependencies. Compare [BLFinal.lean](LEAN/BLFinal.lean) and [BLCheckpoint.lean](LEAN/BLCheckpoint.lean). The second proof passes through the residual disjunction. Both proofs use the same seven verified streams. Review [the certificate specification](LEAN/CERTIFICATES.md) and the soundness theorem `BL.Mask.accept_sound`. The external [producer](LEAN/Generator/README.md) and [C++ checker](LEAN/Independent/README.md) are optional cross-checking tools.

Run commands from the directory containing this guide. With Python 3.11 or newer, the following read the delivery and the recorded formal evidence offline.

```bash
python3 -B verify_delivery.py
python3 -B LEAN/verify_evidence.py
```

For a new build, use 64-bit Linux or WSL with Git, elan and Python 3.11 or newer. The reference environment is in [versions.txt](LEAN/versions.txt). Lean is fixed to 4.19.0 and Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [lean-toolchain](LEAN/lean-toolchain) and [lake-manifest.json](LEAN/lake-manifest.json) specify the toolchain and package revisions. The first run requires network access to obtain external dependencies unless these have already been provisioned. The [Lean guide](LEAN/README.md) gives the offline procedure for a pinned cache. Choose a new output directory.

```bash
export LEAN_NUM_THREADS=3
python3 -B LEAN/fresh_build.py --output /tmp/bl-report
```

The wrapper stages project inputs in an empty directory, runs `lake build` and uses `lake env lean` on [Check.lean](LEAN/Check.lean), [InspectDeps.lean](LEAN/InspectDeps.lean) and [AdversaryProbe.lean](LEAN/AdversaryProbe.lean). It checks the input files, analyzes the proof dependencies and compares the three reports byte for byte with [axioms.log](LEAN/axioms.log), [dependencies.log](LEAN/dependencies.log) and [adversary.log](LEAN/Replay/adversary.log). The recorded clean run is in [CleanFull](LEAN/CleanFull).

Expected declarations and direct axiom lists follow.

```text
BL.banLinial : BL.Target
BL.viaCheckpoint : BL.Target
'BL.banLinial' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'BL.viaCheckpoint' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

Each of the seven certificate evaluations uses `native_decide`. This accounts for `Lean.ofReduceBool`. Traversing the body of `Lean.reduceBool` also finds `Lean.trustCompiler`. The proof relies on the Lean compiler, interpreter and runtime in addition to the usual kernel checks. See the [formal audit](LEAN/AUDIT_FINAL.md) for the trust analysis. An interrupted or divergent run calls for inspecting the first failing command and preserving the reports.

## Reporting an issue

Please identify the page, lemma, declaration or certificate at issue, the first inference you cannot justify and any relevant counterexample or command output. For a build issue, include the platform, tool versions and the report that differed. The [AI disclosure](AI_DISCLOSURE.md) and [review status](EXTERNAL_REVIEW/STATUS.md) describe the internal work. No external human validation is claimed.

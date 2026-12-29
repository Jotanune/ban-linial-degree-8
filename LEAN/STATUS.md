# Formal acceptance record

The checked theorem [BL.banLinial](BLFinal.lean) has type `BL.Target.{u}`. The [relation statement](BLStatement.lean) counts neighbors in two nonempty, disjoint classes whose union is the full finite vertex set. The only graph conditions are simplicity, undirectedness, degree eight at every vertex and order at least 16.

```text
MATHEMATICAL_GOAL_MET = TRUE
COMPUTATIONAL_CERTIFICATES_REPRODUCED = TRUE
LEAN_FORMALIZATION_COMPLETE = TRUE
PAPER_READY = TRUE
EXTERNAL_REVIEW_COMPLETED = FALSE
```

The mathematical and paper statuses carry forward the existing internally reviewed proof and English manuscript. The canonical mathematical argument is A60 with the correction to P11. A61 retains the complete prior reproduction of 96 P10 jobs and both H97 roots. The formal certificate streams are separate from those historical computations. The existing paper and the historical external-review archive are separate from this formal distribution.

## Acceptance evidence

* The [clean build](CleanFull/build.log) compiled the short proof, the relation corollary and the [checkpoint assembly](BLCheckpoint.lean) from a new copy containing no local project objects. Only pinned external packages were reused. The [rebuild record](rebuild.log) verifies the package sources, optional dependency cache, toolchain and 109 project inputs and reference files.
* The three inspection reports agree byte for byte with the clean run. Their SHA-256 values are listed below. The [independent agent audit](AUDIT_FINAL.md) covers the exact statement, quantifiers, proof dependencies, interval checks and the second assembly.
* The [separate C++ evaluation](Independent/README.md) consumed all 228,236,576 bytes across seven streams and rejected all 20 negative controls. The theorem does not depend on either the generator or that evaluation.
* The seven calls to `native_decide` add trust in the Lean compiler, interpreter and runtime. [The direct axiom report](axioms.log) lists `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The transitive inspection that opens opaque bodies also finds `Lean.trustCompiler : True`. The reusable soundness proof uses only the three ordinary axioms. No local axiom or open semantic obligation is used.
* This is internal verification. No external human review, submission, contact or publication has occurred.

| Report | SHA-256 |
|---|---|
| `axioms.log` | `ea76b68b43e21d27b03c064cbd859ba3f04a39cc4c438e3008c3be6440e7deba` |
| `dependencies.log` | `eb064408c2dba4d21cd0d6f39b95e3f8f043b8cd8df1f7e84e48a4d39eb2ba47` |
| `Replay/adversary.log` | `58cd6788d48692c3e6b0287a15494a0c93f72e2441391d344c4297000725b1ab` |


## Additional replay

The combined inspection graph has 11,917 distinct declarations. The partition below covers its entire name set.

| Source | Distinct declarations | Additional check |
|---|---:|---|
| Project, excluding certificate modules | 2,758 | [Kernel replay](Replay/modules.log) in 68 module environments |
| Seven certificate modules | 28 | String and Boolean definitions recompiled to IR and theorems replayed without the precompiled project plugin. See the seven per-profile logs in `Replay/`. |
| Mathlib, Batteries, Aesop | 5,382 | [Kernel replay](Replay/libraries.log) in 273 module environments, including a comparison of both local exports of the same generated equation |
| Lean Init | 3,749 | Part of the pinned Lean distribution |

The kernel and interpreter checks are complementary. They do not remove the reliance on native evaluation. [Replay/native.log](Replay/native.log) records the separate rebuild of the machine's shared library and the byte comparisons of its C source, object and dynamic runtime dependencies.

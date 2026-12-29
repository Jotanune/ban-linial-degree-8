# Internal partitions of 8-regular graphs in Lean 4

## Statement

Every finite simple 8-regular graph with at least 16 vertices admits a partition into two nonempty classes such that every vertex has at least four neighbors in its own class. There is no balance or connectivity hypothesis.

[BLFinal.lean](BLFinal.lean) contains the principal proof.

```lean
theorem BL.banLinial : BL.Target.{u}
```

[BanLinial.lean](BanLinial.lean) defines the proposition and graph model. [BLStatement.lean](BLStatement.lean) proves `BL.internal_of_relation` for an arbitrary finite type with a symmetric irreflexive relation. It expresses both internal degree bounds as cardinalities of neighbor sets. [BLCheckpoint.lean](BLCheckpoint.lean) also proves `BL.viaCheckpoint : BL.Target` through the earlier three-way residual disjunction. The two assemblies use the same seven verified streams.

For a mathematical guide and the dependency graph see [OBLIGATIONS.md](OBLIGATIONS.md). [CERTIFICATES.md](CERTIFICATES.md) describes the marked state and the stream format. The [internal adversarial audit](AUDIT_FINAL.md) covers the theorem, its hypotheses, the trust boundary and the second assembly. External human review has not taken place.

## Reproduce the proof

Work in this directory on Linux or WSL with the toolchain selected by `lean-toolchain`. Lean 4.19.0, Lake 5.0.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` were used. All dependency revisions are fixed in `lake-manifest.json`. [versions.txt](versions.txt) records the build tools. The optional [native build record](Replay/native.log) compares the generated C file, shared object and Linux runtime libraries against [runtime.sha256](runtime.sha256). Keep the byte contents of the sources and the seven ASCII files intact. Set the number of threads to suit available RAM. The reference build used three.

To check the supplied distribution locally without a compiler or network connection, run `python3 -B verify_evidence.py`. This checks the recorded evidence and the SHA-256 manifests. It does not rebuild the proof.

With elan, Python 3.11 or newer, Git and network access to the pinned dependencies, run

```bash
export LEAN_NUM_THREADS=3
python3 -B input_hashes.py
python3 -B fresh_build.py --output /tmp/bl-report
```

The output path must be new. The wrapper copies the listed files to an empty temporary directory, gets the required Mathlib cache, checks for pre-existing project objects, executes `lake build` and runs the three inspection files. It compares all three reports byte for byte with this distribution, analyzes the transitive proof closure and rechecks the input hashes.

For the recorded offline procedure, supply a dedicated pinned Lake packages directory with its compiled dependencies. No previously built object from this project is copied.

```bash
python3 -B fresh_build.py --packages /absolute/path/to/.lake/packages \
  --verify-cache --output /tmp/bl-offline-report
```

`--verify-cache` additionally requires the exact recorded external source files, cached dependency objects and toolchain. Their manifests are `sources.sha256`, `cache.sha256` and `toolchain.sha256`. Omit this option if the pinned external packages were compiled separately. The software versions, input hashes, theorem and report checks still apply.

For interactive inspection in an ordinary project checkout with the dependencies available, the underlying Lean commands are

```bash
lake build
lake env lean Check.lean
lake env lean InspectDeps.lean > /tmp/bl-dependencies.jsonl
lake env lean AdversaryProbe.lean
```

The [clean run](rebuild.log) records the source-copy check and report digests. The build log for that run is [CleanFull/build.log](CleanFull/build.log). [axioms.log](axioms.log) includes the theorem types and axiom lists. [dependencies.log](dependencies.log) contains the full declaration graph for both assemblies, the relation corollary and the audited intermediate results. [Replay/adversary.log](Replay/adversary.log) independently traverses the main theorem and compares the embedded strings to the seven files on disk.

The declaration graph can be queried locally. For example, these commands show the path to the compiler trust marker, the use of the five-mark bridge in the checkpoint proof, and the absence of a path from that proof to the main one.

```bash
python3 -B proof_path.py Lean.trustCompiler
python3 -B proof_path.py --root BL.viaCheckpoint BL.Uniform.toLive5 BL.banLinial
```

## Trust boundary

`#print axioms BL.banLinial` reports

```text
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

The soundness theorem `BL.Mask.accept_sound`, the order reduction `BL.Mask.toTarget`, the results at order 16 and above 105, and the 28 individual row projection checks use only the ordinary Lean axioms for propositional extensionality, classical choice and quotient soundness, or subsets of these.

The seven concrete evaluations in `BLCert0.lean` through `BLCert6.lean` use `native_decide`. This adds `Lean.ofReduceBool`. Traversing the type of that axiom and the opaque body of `Lean.reduceBool` also finds `Lean.trustCompiler : True` in Lean's Init.Core. The correctness of the compiler, interpreter, runtime and primitives used by native reduction is part of the trust boundary. No local axiom, unfinished proof, unchecked external search result or assumption about a profile remains in the theorem.

The data total 228,236,576 bytes. Direct kernel reduction succeeds for two small examples in [MaskSample.lean](MaskSample.lean). A resource test for a 5,948-byte, 139-visit example crossed a 4 GiB resident-memory budget before completion. [Replay/kernel_cost.txt](Replay/kernel_cost.txt) records that interruption. It has no proof role. The full computational proof uses native reduction. This is a practical trust choice, with no assertion that another kernel-only encoding is impossible.

## Additional checks

After a local build in this directory, the following commands reproduce the extra controls.

```bash
python3 -B audit_closure.py
python3 -B replay_modules.py
python3 -B replay_streams.py
python3 -B replay_libraries.py
```

* The first analyzes the supplied Lean inspection output. It checks all reachable axioms, the seven specific native evaluations, the split between normal and exceptional profiles, and independence of the two assemblies. The clean build regenerates the data used by this check.
* The second sends the reachable project declarations other than the seven certificate modules to `Lean.Environment.replay` over the original imports of each module. It requires the replayed names to equal the requested names. Every module has its own environment, keeping private declarations separate. See [Replay/modules.log](Replay/modules.log).
* The third takes the seven certificate modules one at a time. It checks the source bytes, loads the checker without its precompiled project plugin, uses `addAndCompile` on the string and Boolean test, then replays the two theorem declarations with the kernel. This is a slower, separate interpreter evaluation. It still uses Lean's compiler trust. To run one profile, append `--profiles 3`. The per-profile reports are in `Replay/p0.log` through `Replay/p6.log`.
* The fourth replays the reachable Mathlib, Batteries and Aesop declarations over each module's own imports. It retains Lean's Init modules as part of the toolchain. [CheckEquation.lean](CheckEquation.lean) checks that the two local exports of the generated lemma `Function.onFun.eq_1` have equal types and proof terms. The global import table lists one owner, so the script also adds that equation to its other declaring module. See [Replay/libraries.log](Replay/libraries.log).
* [Independent](Independent/README.md) contains an independently written C++20 evaluator, negative tests and reproduction commands. [Generator](Generator/README.md) contains the three versions of the optional certificate producer. Neither C++ implementation is imported by Lean. The agreement of the C++ implementation with Lean is an empirical cross-check.

## Scope of the distribution

The [formal acceptance record](STATUS.md) states the five project statuses and records the three report hashes. The archive contains the Lean sources and data needed for this degree-eight result, the locks, manifests and verification tools. It has no dependency on the exploratory project or on previous conversations. It does not contain compiled project objects. The historical mathematical proof A60 with corrected P11 and the separately reproduced A61 calculations remain distinct records. This distribution makes no claim of external review, publication, priority or resolution of any other graph degree.


# Replay guide

Run from the directory containing FINAL_PROOF and REPRODUCIBILITY under 64-bit Linux. The reference setup is Ubuntu 24.04 LTS in WSL, CPython 3.12.3, g++ 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.2) with libstdc++ and C++20. No network or solver is required for the computational proof. The independent graph computations use integer arithmetic. Use a stack hard limit of at least 64 MiB.

~~~sh
python3 -B REPRODUCIBILITY/lineage.py
python3 -B REPRODUCIBILITY/replay.py --integrity-only
python3 -B REPRODUCIBILITY/replay.py
python3 -B REPRODUCIBILITY/replay.py --all
~~~

The lineage command checks the archived proof body against the exact A60 version and locates the A60 and A61 hashes. Each replay run unpacks the archive in a temporary directory, verifies its SHA-256 digest and checks the contents against all 834 entries in the public historical archive. The default also verifies the stored P10 logs, recomputes Python bounds and runs the historical auxiliary checks. The last command adds regeneration of both P10 regions in four workers and both H97 engines for both parities. Run only the chosen scope with --region or --h97. The optional --ubsan flag adds GCC undefined-behaviour instrumentation and library assertions to the two triangle builds. It does not instrument the archived P10 scripts. No timeout or failed assertion constitutes a proof. A normal complete run of --all ends in DONE. P10 regeneration: True. The scripts rebuild from sources. Prebuilt executables were omitted from the public historical archive; the replay rebuilds from source.

| Check | Expected output |
|---|---|
| P10 orders 16–24 | 30 classes, 54 jobs, 3,195,609 frames, 427,254,524 covers |
| P10 orders 25–26 | 12 classes, 42 jobs, 79,958,682 frames, 702,500,947 covers |
| H97 even | 2,764,530 nodes, 403,871 extended |
| H97 odd | 894,521 nodes, 165,371 extended |

The stored records of both P10 regions have zero survivors. See P10.md for the scope of the additional independent account. To run it independently, extract candidate.zip in a new directory, place p10_independent.py in a REPRODUCIBILITY subdirectory alongside datos and pruebas at that directory's root, then run python3 -B REPRODUCIBILITY/p10_independent.py there. Use --compare with a second directory of completed raw job files. H97.md explains how the second triangle search differs from the original. The files named ind use the ascending tie order. The reverse files use descending order.

## Scope of the historical runs

For manual replay use REPRODUCIR.md in the extracted candidate directory. The optional --arboles switch replays the separate A60 tail. The shorter proof uses the P10 regions and the two H97 roots. For either mathematical route, apply the [P11 correction](../FINAL_PROOF/P11_CORRECTION.md) to the archived text. It changes no computational input.

The paper and supplement prove the P12 bound of 105 by inequalities. Cross.lean checks the arithmetic implication. The replay still includes the historical maximization and preserves the maxlow function needed by later bounds. The additional witness-based audit at order 16 is explained in [Sixteen.md](Sixteen.md). The empty .out files under rebuilt are intentional. The corresponding logs record termination.

## Current formal proof

The [Lean project](../LEAN/README.md) contains complete proofs of BL.Target by BL.banLinial and BL.viaCheckpoint. Both use the same seven certificate streams, with native_decide and Lean.ofReduceBool. These streams are distinct from the 96 historical P10 jobs and the two H97 runs. The mathematical replay commands above are optional for a Lean build.

For distribution checks see the [reviewer guide](../REVIEWER_GUIDE.md). For typesetting see [the document build notes](../PAPER/appendices/README.md).

The reference executable SHA-256 digests are ad9c7cecc1abde5f9da20189dad25b53bf0ff1c6abd7cfed5545455bbd7b1fc7 for /usr/bin/g++, 6aadb2fdb67d93edade833a074619e6be6b060d25ef47b0cebb6f0aa952bd410 for /usr/bin/python3 and 4df19452c202c5bef9f7c7e4a01a3f2b9d5199f0a1f73b70b4fe1bffbc9837f6 for Tectonic. These identify local builds. External system libraries, operating system, hardware and TeX downloads are outside the archive. The Lean source, cache and toolchain fingerprints are described in LEAN/README.md.

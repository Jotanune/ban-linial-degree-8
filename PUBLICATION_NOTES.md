# Public release v1.0 — provenance and reproducibility

Author: Javier Núñez Gallego-Albertos (ORCID: https://orcid.org/0009-0001-1465-8730).

The theorem concerns finite simple 8-regular graphs of order at least 16, with two nonempty parts and no balance requirement. The manuscript and Lean proofs are the internally audited December 27, 2026 artifacts. Human independent review is pending. The Lean proofs invoke native_decide, with Lean.ofReduceBool in the axiom reports; they are compiler-assisted, not pure-kernel-only.

The private review package is preserved unchanged. This public copy omits the downloaded third-party articles and source archives, private orchestration files, nested private archives, optional historical HTML/workflow state and prebuilt executables. The remaining frozen source/data entries in FINAL_PROOF/candidate.zip are byte-for-byte copies. The original archive SHA-256 is `9465b8791e366bda50245a98e03337bb4cbec53098e433e69c5c68756d0a9089`; the public archive contains 834 retained entries with newly generated manifests. No mathematical claim or certificate is changed. See the paper bibliography and HISTORY/FUENTES.md for original external references; obtain copies from their original publishers.

Reproduction: python3 -B verify_delivery.py checks the public manifest, and python3 -B REPRODUCIBILITY/lineage.py checks the archived proof body/program digests. The complete Lean formalization is in LEAN, with pinned versions and seven shared certificates. A fresh build is described in LEAN/README.md. External review remains pending.

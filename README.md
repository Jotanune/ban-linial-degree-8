# Internal Partitions of 8-Regular Graphs

**Javier Núñez Gallego-Albertos**  
Public preprint and reproducibility materials, version 1.0 (29 December 2026). External human review is pending.

Every finite simple 8-regular graph on at least 16 vertices admits a partition into two nonempty classes such that every vertex has at least four neighbours in its own class. The classes may have different sizes.

| For readers | Material |
| --- | --- |
| First look | [Two-page overview](PAPER/summary.pdf) |
| Mathematical proof | [Article](PAPER/main.pdf) · [Full English supplement](PAPER/supplement.pdf) · [P11 correction](FINAL_PROOF/P11_CORRECTION.md) |
| Independent review | [Review instructions](REVIEWER_GUIDE.md) · [Guía en español](START_HERE.md) |
| Lean 4 | [Statement in terms of adjacency](LEAN/BLStatement.lean) · [First proof](LEAN/BLFinal.lean) · [Second proof](LEAN/BLCheckpoint.lean) |
| Reproduction | [Lean build](LEAN/README.md) · [Certificates](LEAN/CERTIFICATES.md) · [Axiom report](LEAN/axioms.log) · [Historical calculations](REPRODUCIBILITY/README.md) |
| Provenance | [AI disclosure](AI_DISCLOSURE.md) · [Authorship](PAPER/AUTHORSHIP.md) · [Status](LEAN/STATUS.md) · [SHA-256 manifest](SHA256SUMS) |

Both `BL.banLinial` and `BL.viaCheckpoint` prove `BL.Target`. They share the seven certificates in [LEAN/Certificates](LEAN/Certificates). Evaluation by `native_decide` introduces a dependence on `Lean.ofReduceBool` and trust in the Lean compiler, interpreter and runtime.

For an integrity check run `python3 -B verify_delivery.py` from this directory. For a fresh Lean build follow the [review instructions](REVIEWER_GUIDE.md). The external Lean toolchain and pinned library dependencies must be available locally or fetched on first use.

The public historical archive omits third-party downloads, local orchestration files and prebuilt executables; see [publication notes](PUBLICATION_NOTES.md). The canonical mathematical record is A60 with the P11 correction. The article develops the shorter A61 route. The historical audits predate the final Lean proofs. Their original statements of work in progress are retained for provenance.

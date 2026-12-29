# Disclosure of AI assistance

**Internal Partitions of 8-Regular Graphs**  
Javier Núñez Gallego-Albertos

AI assistants contributed to the development of the mathematical arguments, the search for potential counterexamples and the examination of proof steps. They helped write the search programs, certificate generators and verifiers, implement the Lean 4 proofs, analyze their dependencies, prepare the English manuscript and supplement, and organize the reproduction materials.

The internal audits also involved AI assistants. Agreement between these checks does not constitute independent human peer review. No external review or endorsement is claimed.

The repository contains the mathematical arguments, input data, code and reports so that readers can evaluate the work directly. The formal proofs share seven certificates evaluated with `native_decide`. Both axiom reports include `Lean.ofReduceBool`. The resulting reliance on the Lean compiler, interpreter and runtime is described in the [article](PAPER/main.pdf) and the [formal documentation](LEAN/README.md).

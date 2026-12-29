# Optional generators for the seven proof inputs

The proof reads the ASCII streams in `../Certificates/`. Neither the generators nor their time and node reports are imported by Lean. The emitters propose witnesses, branch choices, coverage plans and references to earlier states. Validation is performed by `BL.Mask.accept`. An interrupted generator has produced no exclusion.

## Source selection

The three subdirectories preserve the actual generator revisions. They have separate include paths so that headers from different revisions cannot be mixed. The generated inputs use the following settings.

| Profile | Directory | Visit limit | Floor | Extra | Rank | Parity |
|---|---|---:|---:|---:|---:|---:|
| 0 | joint | 4000000 | 9 | 0 | 0 | 0 |
| 1 | joint | 4000000 | 8 | 0 | 0 | 1 |
| 2 | base | 400000 | 18 | 2 | 0 | 0 |
| 3 | base | 400000 | 17 | 2 | 0 | 1 |
| 4 | dual | 4000000 | 39 | 0 | 1 | 0 |
| 5 | dual | 400000 | 38 | 0 | 1 | 1 |
| 6 | dual | 400000 | 18 | −1 | 1 | 1 |

All use barrier 8, projection depth 1 and retention limit 13. These settings affect generation only. The dual version exploits the cut bound on 4-degenerate sets. The joint version can ask for a low vertex in the complement of a marked set containing a core. The formal machine supports the union of the instructions used by these generators.

## Commands

From the Lean directory, use Python 3.11 or newer and GCC with C++20. The recorded run used GCC 13.3.0 on Linux x86-64. Choose a new output directory. The script refuses to overwrite an existing one.

```bash
python3 -B Generator/regenerate.py /tmp/bl-smoke --samples-only
python3 -B Generator/regenerate.py /tmp/bl-one --profiles 3
python3 -B Generator/regenerate.py /tmp/bl-all
```

The first command compiles all three emitters and checks the three small files used in `MaskSample.lean`. The second also generates profile 3. The last generates all seven streams. It does not rerun the A61 experiment. The wrapper checks every requested file against the SHA-256 of the corresponding distributed input and stops on a nonzero return code or a mismatch. Do not copy different outputs over the released files.

For a single direct invocation from the `base` directory use

```bash
g++ -std=c++20 -O3 -march=native P10Emit.cpp -o /tmp/bl-emit
/tmp/bl-emit /tmp/bl-profile3.bl 3 400000 8 1 13
cmp /tmp/bl-profile3.bl ../../Certificates/p3.bl
```

The generator may use different machine instructions on other CPUs. The three executable fingerprints recorded in [smoke.log](smoke.log) matched the original generation executables on the build host. The three sample files also matched byte for byte. The source of mathematical evidence is the checked input in each Lean certificate theorem. The [independent evaluator](../Independent/README.md) provides a separate implementation of the input checks.


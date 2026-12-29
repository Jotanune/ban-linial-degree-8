# Independent replay of the seven Lean certificate streams

**F3ai audit verdict — VALID_WITH_SCOPE.** The seven concrete inputs to
`BL.Mask.accept` in `BLCert0.lean` through `BLCert6.lean` passed this
independently written C++20 evaluator. The replay consumed 228,236,576 bytes
in 2,822,488 visits, including 663,133 checked references to earlier states.
It processed 101,307,980 mask intervals. No discrepancy was found.

| Stream | Bytes | Visits | References | Intervals | Max visit depth | Max interval depth |
|---|---:|---:|---:|---:|---:|---:|
| p0 | 48,081,965 | 497,023 | 118,174 | 23,022,870 | 14 | 14 |
| p1 | 12,238,111 | 282,037 | 51,195 | 5,589,883 | 12 | 14 |
| p2 | 36,149,537 | 299,896 | 70,706 | 16,237,262 | 12 | 14 |
| p3 | 4,904,295 | 66,044 | 18,615 | 2,020,818 | 12 | 13 |
| p4 | 75,147,527 | 1,052,609 | 253,644 | 31,920,727 | 14 | 15 |
| p5 | 33,274,263 | 343,509 | 78,740 | 14,707,586 | 12 | 14 |
| p6 | 18,440,878 | 281,370 | 72,059 | 7,808,834 | 12 | 14 |

An agent separate from the proof integrator implemented this replay directly
from [BLMachine.lean](../BLMachine.lean) and the seven certificate modules.
No generator, earlier evaluator, Lean binary, search log or expected node
count is used by the C++ program. [SHA256SUMS](SHA256SUMS) pins the inputs
and code. [results.txt](results.txt) records the control outcomes and full
counters, including flips, removals, cut types, and hint counts by tag.

## Reproduction

Run in the **LEAN** directory, using Bash on x86-64 with POPCNT, GCC 13.3.0
and Python 3.12.3, as in the WSL run. Python checks the 256 byte populations
and matches the seven paths and parameter tuples against the Lean literals.
The C++ executable reads the streams directly. No project build is needed.

```bash
set -eu
sha256sum -c Independent/SHA256SUMS
T=$(mktemp -d)
g++ -std=c++20 -O2 -Wall -Wextra -Wshadow -Wconversion -Wsign-conversion \
  -Wpedantic -D_GLIBCXX_ASSERTIONS -fsanitize=undefined \
  -fno-sanitize-recover=all -mpopcnt Independent/check.cpp -o "$T/checker"
{
  python3 Independent/check_source.py
  "$T/checker" --controls
  "$T/checker" --all
} > "$T/replay.txt"
cmp "$T/replay.txt" Independent/results.txt
sha256sum -c Independent/SHA256SUMS
```

The seven-root run took 5.61 seconds with peak RSS 134,292 KiB. A second
build used AddressSanitizer and UndefinedBehaviorSanitizer with hardware
POPCNT disabled. It emitted identical results with no sanitizer diagnostics
(26.84 seconds for the seven roots, peak RSS 549,140 KiB).

```bash
g++ -std=c++20 -O1 -Wall -Wextra -Wshadow -Wconversion -Wsign-conversion \
  -Wpedantic -D_GLIBCXX_ASSERTIONS -fsanitize=address,undefined \
  -fno-sanitize-recover=all -fno-omit-frame-pointer -mno-popcnt \
  Independent/check.cpp -o "$T/safety"
{
  python3 Independent/check_source.py
  "$T/safety" --controls
  "$T/safety" --all
} > "$T/again"
cmp "$T/again" Independent/results.txt
```

For a single file use `"$T/checker" 3 Certificates/p3.bl`. The first
argument selects the complete parameter tuple for the corresponding
certificate. A rejected stream exits with code 1. Input and internal errors
exit with code 2. Resource exhaustion gives no mathematical conclusion.

Before checking the seven roots, all 20 negative controls rejected for
their expected reasons. They include a missing final byte, an extra byte,
p3 under the p4 parameters, and edits in valid p3 prefixes that break a
side flip, a permutation, adjacency or contacts. The other cases test
decoding, a forward reference, false hints, interval cuts and fuel.

## Correspondence with the specification

* **Reading and branching.** Each integer uses one to seven little-endian
  base-32 digits. Every consumed byte is in the ASCII range 48–111. End of
  input is mandatory at root return, so UTF-8 conversion preserves all
  accepted bytes. The two sides and four degrees are processed in the Lean
  order. The evaluator derives the floor, tests the hint, recomputes lower
  and upper bounds, and checks clipping and the five-contact condition.
  Split halves go on an explicit stack in reverse order. A saturated bound
  visits the restricted interval. Each descent subtracts one unit from
  the initial interval budget of `n+1`, including on a blocked interval.
  Only exact endpoints with opcode zero emit rows. All rows at the current
  state are decoded before any of their subtrees.
* **State and depth.** A visit starts at three marked vertices. Every
  child adds exactly one. Thus visit depth is `n-2` with the root at one.
  A visit at depth 24 must finish without children. Each new edge is
  inserted in both directions. All population counts on a set use its
  lowest `n` bits. Tests of raw equality, subset and nonzero masks preserve
  high bits. Peeling chooses the largest eligible index and applies the
  specified masked deletion.
* **Reuse.** Each run has an empty initial table. A saved state enters it
  only after its descendants finish. Both parities are fixed separately
  by the respective roots, so a table lookup preserves parity. The two
  removed lists and the retained permutation have combined length `n`.
  Requiring each source index exactly once is equivalent to disjoint
  removed masks and a distinct retained complement of the prescribed
  cardinality. The evaluator checks the entire retained adjacency table,
  builds each removed suffix backwards to check its degree, and compares
  both side totals and all contacts with the indicated flip.
* **Accounting.** The evaluator checks that visits equal rows plus one,
  that every visit has one hint or one reference, and that saved states
  equal the final book size. It also checks the interval count twice,
  by outgoing branches and by terminal or internal action.

## Arithmetic and scope

An encoded natural is at most `2^35-1`. Two projection lengths plus a
state size fit in 64 bits. Source indices are range checked before
shifts. With at most 26 vertices and 23 additions, each side has
`0 ≤ a ≤ 26` and `-69 ≤ f ≤ 3`. New contacts lie in 0–8 by the lane and
row checks. Each old contact falls by at most one per addition, so
`-23 ≤ c ≤ 8` suffices even for malformed branches. The induced edge
count is at most 325, absolute cross sum at most 598, absolute excess
at most 1,070, and the estimated floor at most 402. All signed bound
calculations have magnitude below 4,096. Division by two and three
uses mathematical floor even on negative numerators. The executable
requires at least 32-bit signed integers and uses 64-bit masks and
counters. Input size is capped at 256 MiB per file. Every visit and
every nonblocked interval consumes at least one byte, and blocked
intervals are bounded by lane starts plus the children of those
nonblocked intervals.

This audit checks evaluation of the pinned streams against the stated
machine. It provides independent evidence for the seven native Boolean
computations. Equivalence of the C++ implementation to Lean has not been
formally proved. The replay does not discharge `Lean.ofReduceBool`, audit
the graph reduction, prove the soundness lemmas or change the axioms of
the Lean theorem. Any changed specification, profile, stream or evaluator
requires a fresh check for the affected results.

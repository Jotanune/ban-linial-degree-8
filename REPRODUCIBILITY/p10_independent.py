#!/usr/bin/env python3
"""F2. Independent, read-only accounting for the archived P10 searches.

Python 3.10+, standard library. No imports from the search or its checkers.
The optional --compare argument is a directory containing a *finished* rerun.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "datos"
LIMIT = 2**63 - 1


@dataclass(frozen=True)
class Run:
    lo: int
    hi: int
    cpp: str
    driver: str
    log: str
    cpp_hash: str
    driver_hash: str
    log_hash: str
    raw_hash: str

    @property
    def prefix(self):
        return f"reg_{self.cpp_hash[:8]}_{self.lo}_a_{self.hi}_"


RUNS = (
    Run(16, 24, "active.cpp", "region.py", "region16_24b.log",
        "91ef853205ffad6c03dc7e3c7f16bc2a6558296979fa8fe9eb50877a270fd031",
        "8dd7ae4f2bde22dd1bcded9b9b35c671e992889fd8e09ad41bdad9aeba0c5fdb",
        "acf88030be7ea17a8b832475bb965d2b592effcc64037f476feecb7c137926f8",
        "569af6a3058eab5c6df3cc68c550acfe68593a4ecbcf928ab788de42909597fd"),
    Run(25, 26, "search02.cpp", "fast_region.py", "range25_26.log",
        "1dcd9b941fe7498696681dd11db939e61e2991f13cc98efdb549f3d58bf9cd16",
        "dfaf0819c28689afe1ed9b1ad76fabca341e1bd27089a86789112c54add2d646",
        "f6e1d7e4d8b2db0d33175831e9862dfbcdf702e9c5ab184c817b3481c64e2d11",
        "56480476d4bcea09b69cdc3c5f83c8f2991719c1a7dcd93d6e13a1df092f6c6e"),
)


def check(condition, *witness):
    if not condition:
        raise ValueError(witness)


def fingerprint(path, expected):
    actual = sha256(path.read_bytes()).hexdigest()
    check(actual == expected, path, actual, expected)


def classes(run):
    # Start with c, q, not the ranges in main. q >= n-c+6 is the
    # degeneracy bound. q <= 2c follows from the minimum four in C.
    for n in range(run.lo, run.hi + 1):
        for c in range(5, n):
            if c > n - c + 1:
                continue
            for q in range(n - c + 6, 2*c + 1):
                N = c + 1
                if 2*q - 3*c > 5 or 2*(4*N - q + 1) < 5*N:
                    continue
                yield n, N, q - c - 5


def math_roots(n, N, s):
    # Explicit nonnegative degree populations, not a reconstruction of
    # n6 by subtraction from the surplus. A root is (n5,n6,n7,n8,l,r).
    c, q = N - 1, N + 4 + s
    for a, b, d in product(range(N + 1), repeat=3):
        M = N - a - b - d
        if M < 3 or 5*M + 6*a + 7*b + 8*d != 2*(4*N - q + 1):
            continue
        for l in range(3, M + 1):
            if l > 14 or (l != M and N - l < 6):
                continue
            for r in range(2, 6):
                # y must have r neighbours in L and 5-r high neighbours.
                # 2e(C) >= 4r+5(c-r). A cover of size at most five gives
                # strict (l-5)r < 20 if y's component is larger than six.
                if r >= l or 5 - r > N - M or 2*(4*c - q) < 5*c - r:
                    continue
                if (l - 5)*r >= 20:
                    continue
                yield M, a, b, d, l, r


def cpp_roots(n, N, s):
    # Literal domain of the two frozen run() loops, for comparison only.
    surplus = N - 6 - 2*s
    for d in range(surplus//3 + 1):
        for b in range((surplus - 3*d)//2 + 1):
            a = surplus - 3*d - 2*b
            M = N - d - b - a
            for l in range(3, min(M, 14) + 1):
                if l < M and M - l < 6 - (N - M):
                    continue
                for r in range(max(2, 5 - (N-M), 2*(N+4+s) - 3*(N-1)), min(5, l-1)+1):
                    if not (l > 6 and (l-5)*r >= 20):
                        yield M, a, b, d, l, r


def count_row_one(groups):
    # Coefficient of x^4 in the product of (1+x+...+x^g).
    poly = [1, 0, 0, 0, 0]
    for g in groups:
        poly = [sum(poly[max(0, i-g):i+1]) for i in range(5)]
    return poly[4]


def prefix_bounds(run, key, roots):
    # Upper bounds on fsteps and on each rows[i], independently of logs.
    # The first two rows are bounded by counting the available blocks.
    n, N, s = key
    by_depth = Counter()
    max_rows = 0
    for M, a, b, d, l, r in roots:
        depth = N-5 if run.lo == 16 else min(M-1, N-7)
        check(2 <= depth < M or (run.lo == 16 and 2 <= depth < N), key, M, depth)
        first = second = 0
        for i, j, k in product(range(a+1), range(b+1), range(d+1)):
            if i+j+k != 5-r:
                continue
            first += 1
            second += count_row_one([r-1, l-1-r, i, a-i, j, b-j, k, d-k])
        check(first > 0, key, M, l, r)
        # A row with v undecided positions and prescribed number of ones
        # has at most binom(v,floor(v/2)) options. Applies to a peeled high
        # row as well, since the next row is then chosen deterministically.
        by_depth[depth] += second * prod(comb(v, v//2) for v in range(N-depth, N-2))
        max_rows += max(1, first, second * prod(comb(v, v//2) for v in range(1, N-2)))
    check(sum(by_depth.values()) <= LIMIT and max_rows <= LIMIT, key, by_depth, max_rows)
    bits = 25 if run.lo == 16 else 27
    check(0 < N < n <= bits < 31 and (1 << n)-1 < 1 << bits, key, bits)
    return sum(by_depth.values()), max_rows


def extension_bounds(domain):
    """Compare the arithmetic at expand() with degree and edge constraints.

    Every unplaced remainder has a size encountered here. Its next vertex
    has minimum residual degree d. Constraints on particular masks, such
    as compulsory neighbours, can only be evaluated during a search.
    """
    sizes = {r for n,N,_ in domain for r in range(1, n-N+1)}
    checked = 0
    for r in sorted(sizes):
        for e in range(comb(r, 2)+1):
            if r >= 3 and e > 3*r-6:
                continue
            possible = {8-d for d in range(4) if d < r and 2*e >= r*d
                        and 0 <= e-d <= comb(r-1, 2)
                        and (r <= 3 or e-d <= 3*(r-1)-6)}
            lo = max(5, 9-r, 8-(2*e)//r)
            hi = min(8, 8-e+comb(r-1, 2))
            if r >= 4:
                hi = min(hi, 8-e+3*(r-1)-6)
            check(possible == set(range(lo, hi+1)), r, e, possible, lo, hi)
            checked += 1
    return checked


def expected_files(run, domain):
    for n, N, s in domain:
        # Fixed split sizes in the two original 4-worker runs.
        four = (s == 0 and n >= 17) or (N >= 13 and s <= 2) or (run.lo == 25 and N >= 14)
        parts = 4 if four else 1
        for residue in range(parts):
            yield (n, N, s), parts, residue, run.prefix + f"{n}_{N}_{s}_{parts}_{residue}"


def fields(tokens, N, n, final, where):
    result = []
    for depth, item in enumerate(tokens, N):
        pat = r"(\d+):(\d+)/(\d+)" if final else r"(\d+):(\d+)/(\d+)/(\d+)"
        match = re.fullmatch(pat, item)
        check(match and depth < n, where, item)
        v, ext, *rest = map(int, match.groups())
        check(v == depth and rest[-1] > 0, where, item)
        result.append((ext, None if final else rest[0], rest[-1]))
    return result


def raw_job(file, key, row_bound):
    # A progress line f=1+400a occurs BEFORE expanding frame 1+400a.
    n, N, s = key
    data = file.read_text(encoding="ascii").splitlines()
    check(data, file, "empty")
    head, sep, body = data[-1].partition("n=")
    check(sep and re.fullmatch(r"\d+ N=\d+ s=\d+ rows=\d+ frames=\d+ covers=\d+ survivors=0 ms=\d+", body),
          file, data[-1])
    n0,N0,s0,rows,frames,covers,survivors,ms = map(int, re.findall(r"\d+", body))
    check((n0, N0, s0) == key and 0 <= frames <= rows <= row_bound, file, body)
    check(len(data)-1 == (frames+399)//400, file, "checkpoint count", frames)
    mult = [sum(comb(j, k) for k in range(5, 7 if j == N else 9)) for j in range(N,n)]
    prev, prev_frames = [], 0
    peak = 0
    for t, line in enumerate(data):
        final = t == len(data)-1
        where = file.name, t+1
        if final:
            now, words = frames, head.split()
        else:
            now = 400*t
            tag, *words = line.split()
            check(tag == "f="+str(now+1), where, tag)
        values = fields(words, N, n, final, where)
        check(len(values) >= len(prev), where, "lost depth")
        inc, incoming = now-prev_frames, now
        for offset, (ext, passed, tested) in enumerate(values):
            # Use the preceding depth's complete count to bound this depth
            # BEFORE trusting it as an input to the next one.
            capacity = mult[offset]*incoming
            peak = max(peak, capacity)
            check(capacity <= LIMIT and tested <= capacity, where, offset, capacity)
            x,y,z = prev[offset] if offset < len(prev) else (0,0,0)
            dx, dz = ext-x, tested-z
            check(0 <= dx <= dz <= inc*mult[offset], where, offset, dx, dz, inc)
            if not final:
                check(dx <= passed-y <= dz, where, offset, "passed")
            inc, incoming = dx, ext
        # C++ stops printing at the first zero tested[j]. Bound even that
        # counter before concluding that it could not have wrapped to zero.
        if len(values) < len(mult):
            capacity = mult[len(values)]*incoming
            check(capacity <= LIMIT, where, "unprinted depth", capacity)
            peak = max(peak, capacity)
        prev, prev_frames = values, now
    check((prev[0][2] if prev else 0) == covers, file, "covers")
    return rows, frames, covers, len(data)-1, peak


def accounting(run, compare):
    fingerprint(ROOT/"pruebas"/run.cpp, run.cpp_hash)
    fingerprint(ROOT/"pruebas"/run.driver, run.driver_hash)
    fingerprint(DATA/run.log, run.log_hash)
    domain = list(classes(run))
    check({n for n,_,_ in domain} == set(range(run.lo, run.hi+1)), run, "orders")
    literal = [(n,N,s) for n in range(run.lo, run.hi+1)
               for N in range((2*n+11)//5+1, (n+1)//2+2)
               for s in range(n+1-2*(N-1), (N-6)//2+1)]
    check(domain == literal, run, "class mismatch")
    edge_cases = extension_bounds(domain)
    jobs = list(expected_files(run, domain))
    names = {stem+ext for *_,stem in jobs for ext in (".log", ".out")}
    check(len(names) == 2*len(jobs), run, "duplicate name")
    for base in [DATA] + ([compare] if compare else []):
        found = {f.name for f in base.glob(run.prefix+"*")}
        check(names == found, base, names ^ found)
    payload = sha256()
    for name in sorted(names):
        blob = (DATA/name).read_bytes()
        payload.update((name+" "+sha256(blob).hexdigest()+"\n").encode("ascii"))
        if compare:
            replay = (compare/name).read_bytes()
            def timed(b):
                return re.sub(rb" ms=\d+(?=\r?\n?\Z)", b" ms=*", b).replace(b"\r\n", b"\n")
            check(timed(blob) == timed(replay), name, "rerun differs")
    check(payload.hexdigest() == run.raw_hash, run, payload.hexdigest())
    driver = ["source " + run.cpp_hash]
    total, peaks = Counter(), Counter()
    for key in domain:
        roots = list(math_roots(*key))
        check(Counter(roots) == Counter(cpp_roots(*key)), key, "root set")
        steps_bound, rows_bound = prefix_bounds(run, key, roots)
        peaks["fsteps"] = max(peaks["fsteps"], steps_bound)
        peaks["rows"] = max(peaks["rows"], rows_bound)
        total["roots"] += len(roots)
        parts = [job for job in jobs if job[0] == key]
        check([item[2] for item in parts] == list(range(parts[0][1])), key, "residues")
        rows = frames = covers = 0
        for _, _, _, stem in parts:
            check((DATA/(stem+".out")).read_bytes() == b"", stem, "candidate")
            a,b,c,t,peak = raw_job(DATA/(stem+".log"), key, rows_bound)
            rows, frames, covers = rows+a, frames+b, covers+c
            total["checkpoints"] += t
            peaks["tested"] = max(peaks["tested"], peak)
        check(rows <= rows_bound, key, rows)
        total.update(rows=rows, frames=frames, covers=covers)
        tag = " ".join(map(str, key))
        driver += [f"checking {tag} {len(parts)}", f"exhausted {tag} {frames} {covers}"]
    driver.append(f"COMPLETE {run.lo} {run.hi} {run.cpp_hash}")
    for base in [DATA] + ([compare] if compare else []):
        check((base/run.log).read_text(encoding="utf-8-sig").splitlines() == driver,
              base, run.log, "summary does not match raw files")
    print(f"PASS {run.lo}..{run.hi} classes={len(domain)} jobs={len(jobs)} survivors=0")
    print("extension edge-count cases", edge_cases)
    print("counts", dict(total))
    print("upper bounds per job", dict(peaks))
    print("raw sha256", payload.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="directory with completed replay .log/.out files")
    parser.add_argument("--segment", type=int, choices=(16,25), help="only run the segment starting here")
    args = parser.parse_args()
    for region in RUNS:
        if args.segment is None or region.lo == args.segment:
            accounting(region, args.compare)
    if args.compare:
        print("PASS replay matches except for elapsed milliseconds and line endings")

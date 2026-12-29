#!/usr/bin/env python3
"""Reproduce the finite checks used by P1-P90 in ACTIVE_PROOF.md.

Default: replay the P10 log checks, integer bounds, Python trees and node counts.
--arboles: also rebuild and rerun the C++ trees used by A60 after P10.
--region: also regenerate P10 in a private temporary directory with four workers.
--todo: both of the previous options. Linux/WSL, Python >= 3.10, g++ with C++20.
No solver, downloaded data or network connection is needed.
"""
from pathlib import Path
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
P, D = ROOT / "pruebas", ROOT / "datos"
ENV = dict(os.environ, PYTHONHASHSEED="0", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
ENV.pop("PYTHONOPTIMIZE", None)


def run(*args, cwd=ROOT):
    p = subprocess.run([str(x) for x in args], cwd=cwd, env=ENV, check=True,
                       stdout=subprocess.PIPE, text=True, encoding="utf-8")
    return p.stdout.strip()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def stored(filename):
    raw = (D / filename).read_bytes()
    return raw.decode("utf-16" if raw.startswith(b"\xff\xfe") else "utf-8-sig").strip()


def same(actual, filename):
    before = stored(filename).split()
    after = actual.split()
    if before != after:
        i = next((ix for ix, (x, y) in enumerate(zip(before, after)) if x != y),
                 min(len(before), len(after)))
        raise ValueError((filename, "primer campo diferente", i, before[i:i+6], after[i:i+6]))
    print("OK", filename, flush=True)


def inventory():
    listing = ROOT / "SHA256SUMS"
    if not listing.is_file():
        return
    files = listing.read_text(encoding="utf-8").splitlines()
    for line in files:
        claimed, name = line.split("  ", 1)
        require(sha256((ROOT / name).read_bytes()).hexdigest() == claimed, name)
    print("OK", len(files), "huellas del archivo", flush=True)


REGIONS = [
    (16, 24, "region", "audit_region", "region16_24b.log", "audit_16_24b.log",
     "reg_91ef8532_16_a_24_"),
    (25, 26, "fast_region", "audit_fast", "range25_26.log", "audit_25_26.log",
     "reg_1dcd9b94_25_a_26_"),
]


def regional(data, rebuild=False):
    for lo, hi, generator, check, log, report, prefix in REGIONS:
        if rebuild:
            print("Generando P10", lo, hi, flush=True)
            out = run(sys.executable, "-B", data.parent / "pruebas" / (generator + ".py"),
                      lo, hi, 4, cwd=data.parent)
            same(out, log)
            (data / log).write_text(out + "\n", encoding="utf-8")
        res = run(sys.executable, "-B", P / (check + ".py"), lo, hi, data / log, prefix)
        same(res, report)
        print(res, flush=True)


def python_checks():
    for name in ("masa", "cross_count", "profile_bound", "jump4", "forest_cover",
                 "linkfinal", "profile25", "profile27", "profile29", "profile32",
                 "diamond83", "joint88"):
        out = run(sys.executable, "-B", P / (name + ".py"))
        if name == "masa":
            require(out.splitlines()[:4] == ["5 0", "6 0", "7 0", "8 187"], name)
            print("OK", name)
        elif name == "jump4":
            require(out.splitlines() == [
                "[(12, 0, 0), (12, 0, 1), (13, 0, 0), (13, 1, 0), (14, 0, 0), (14, 1, 0), (14, 2, 0)]",
                "large [42, 43, 44, 45, 46]"], name)
            print("OK", name)
        else:
            same(out, name + (".txt" if name in {"diamond83", "joint88"} else ".log"))


# Each list is in the order of the stored transcript.
CPP = {
    "rigid30": [(s, a) for s in range(5, 9) for a in range(10-s, 6)],
    "salto61": [()],
    "joint84": [()],
    "joint85": [(3, 1), (2, 2), (2, 1), (3, 0), (2, 0), (1, 1)],
    "joint86": [()],
    "joint87": [(1,), (2,), (3,)],
    "joint89": [()],
    "joint90": [(5,), (4,), (3,), (2,)],
}


def node_checks():
    totals = {
        "joint84": [13715], "joint85": [1502, 609, 11196, 32128, 118365, 148097],
        "joint86": [678574], "joint87": [25835, 59974, 257583],
        "joint89": [8699], "joint90": [604, 15275, 103907, 136570],
    }
    for name, nums in totals.items():
        lines = iter(stored(name + ".txt").splitlines())
        for args, total in zip(CPP[name], nums, strict=True):
            if args:
                require(next(lines).split() == list(map(str, args)), (name, args))
            require(next(lines).strip() == "size nodes extended", name)
            rows = []
            for line in lines:
                if line.strip() == "tree exhausted":
                    break
                rows.append(tuple(map(int, line.split())))
            else:
                raise ValueError((name, args, "árbol incompleto"))
            require(rows and rows[0][1] == 1 and rows[-1][2] == 0, (name, args))
            require(all(i == rows[0][0]+j and 0 <= k <= n
                        for j, (i, n, k) in enumerate(rows)), (name, args))
            require(sum(r[1] for r in rows) == total, (name, args, total))
        require(next(lines, None) is None, name)
        print("OK", name, "estados registrados", sum(nums), flush=True)


def cpp_check(name, tmp):
    exe = tmp / name
    run("g++", "-std=c++20", "-O3", "-march=native", P / (name+".cpp"), "-o", exe)
    rows = []
    for args in CPP[name]:
        if args and name != "rigid30":
            rows.append(" ".join(map(str, args)))
        rows.append(run(exe, *args))
    same("\n".join(rows), name + (".txt" if name.startswith("joint") else ".log"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arboles", action="store_true")
    parser.add_argument("--region", action="store_true")
    parser.add_argument("--todo", action="store_true")
    parser.add_argument("--procesos", type=int, choices=range(1, 5), default=2)
    a = parser.parse_args()
    require(sys.version_info >= (3, 10), "Se necesita Python 3.10 o posterior")
    inventory()
    regional(D)
    node_checks()
    python_checks()
    if a.arboles or a.todo or a.region:
        import resource
        lo, hi = resource.getrlimit(resource.RLIMIT_STACK)
        required = 64 * 1024**2
        if lo != resource.RLIM_INFINITY and lo < required:
            resource.setrlimit(resource.RLIMIT_STACK, (required, hi))
        with tempfile.TemporaryDirectory(dir=D, prefix="repro_") as name:
            tmp = Path(name)
            if a.region or a.todo:
                (tmp / "datos").mkdir()
                (tmp / "pruebas").mkdir()
                for fn in ("region.py", "fast_region.py", "active.cpp", "search02.cpp"):
                    shutil.copyfile(P / fn, tmp / "pruebas" / fn)
                regional(tmp / "datos", rebuild=True)
            if a.arboles or a.todo:
                with ThreadPoolExecutor(max_workers=a.procesos) as pool:
                    jobs = [pool.submit(cpp_check, fn, tmp) for fn in CPP]
                    for job in jobs:
                        job.result()
    print("OK. Comprobaciones solicitadas completadas. La justificación matemática está en ACTIVE_PROOF.md y AUDIT.md.")


if __name__ == "__main__":
    main()

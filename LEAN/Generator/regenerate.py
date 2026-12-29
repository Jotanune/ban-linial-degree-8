"""Produce untrusted certificate data in a new directory and compare each digest."""
import argparse
import hashlib
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
# The limit bounds proposal generation. It is not a checker parameter.
CONFIG = [("joint",4000000),("joint",4000000),("base",400000),("base",400000),
          ("dual",4000000),("dual",400000),("dual",400000)]
LEFT = [0,3,6, 1,3,13, 0,2,13, 1,3,38]
SAMPLES = {"B": LEFT, "C": LEFT+[1,2,54],
           "D": [0,3,7, 1,3,14, 0,3,22, 1,3,22, 0,3,41, 1,3,49]}

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="A new, nonexistent output directory")
    parser.add_argument("--samples-only", action="store_true", help="Compile and check B, C and D only")
    parser.add_argument("--profiles", type=int, nargs="+", choices=range(7),
                        help="Also generate the selected full streams. Default is all seven.")
    args = parser.parse_args()
    if args.samples_only and args.profiles:
        parser.error("Choose samples only or selected profiles")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    for variant in ("base","dual","joint"):
        subprocess.run(["g++","-std=c++20","-O3","-march=native","P10Emit.cpp",
                        "-o", str(out/variant)], cwd=HERE/variant, check=True)
        print("Compiled", variant, sha(out/variant), flush=True)
    def generate(expected, mode, budget, row=()):
        exe = out/CONFIG[mode][0]
        dest = out/expected.name
        with (out/(dest.stem+".txt")).open("xb") as log:
            subprocess.run([str(exe), str(dest), str(mode), str(budget), "8","1","13",
                           *map(str,row)], stderr=log, check=True, cwd=out)
        match = sha(dest)
        if match != sha(expected):
            raise ValueError(f"{dest} differs from the checked input")
        print("Identical",dest.name, dest.stat().st_size, match, flush=True)
    for tag,row in SAMPLES.items():
        generate(PROJECT/f"P10prefix{tag}.bl",3,1000,row)
    if not args.samples_only:
        for i in dict.fromkeys(args.profiles or range(7)):
            generate(PROJECT/"Certificates"/f"p{i}.bl",i,CONFIG[i][1])

if __name__ == "__main__":
    main()

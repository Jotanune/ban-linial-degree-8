"""Rebuild BL.banLinial from source in a new directory. Python 3.11+ on Linux."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from audit_closure import check

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def project_files(base):
    lake = tomllib.loads((base/"lakefile.toml").read_text("utf-8-sig"))
    lean = [entry["name"] + ".lean" for entry in lake["lean_lib"]]
    return (["lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "Check.lean", "InspectDeps.lean", "AdversaryProbe.lean"] + lean +
            [f"Certificates/p{i}.bl" for i in range(7)] +
            [f"P10prefix{key}.bl" for key in "BCD"])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path,
        help="An existing dedicated directory of pinned Lake dependencies. Otherwise fetch with Lake.")
    parser.add_argument("--verify-cache", action="store_true",
        help="Require byte-identical cached dependencies and toolchain (recorded Linux build).")
    parser.add_argument("--output", type=Path,
        help="Retain build and inspection logs in a new directory.")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    if args.verify_cache and not args.packages:
        parser.error("--verify-cache requires --packages")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="banlinial-review-") as directory:
        dest = Path(directory)
        inputs = project_files(base)
        digests = {name:sha(base/name) for name in inputs}
        for name in inputs:
            (dest/name).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(base/name, dest/name)
        env = os.environ.copy()
        for key in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LAKE_HOME","LAKE_PACKAGES_DIR"):
            env.pop(key, None)
        env.setdefault("LEAN_NUM_THREADS","3")
        env["PYTHONDONTWRITEBYTECODE"]="1"
        def command(*cmd, **kwargs):
            return subprocess.run(cmd, check=True, env=env, cwd=dest, **kwargs)
        def record(name, *cmd):
            path = dest/name
            print("Running", *cmd, flush=True)
            with path.open("wb") as out:
                try:
                    command(*cmd, stdout=out, stderr=subprocess.STDOUT)
                finally:
                    out.flush()
                    if args.output:
                        shutil.copyfile(path, args.output/name)
        print("New source directory without local build products", flush=True)
        for cmd in ("lean", "lake"):
            command(cmd, "--version")
        if args.packages:
            packages = args.packages.resolve(strict=True)
            if not (packages/"mathlib"/"Mathlib").is_dir():
                raise ValueError("Expected a Lake packages directory containing mathlib")
            (dest/".lake").mkdir()
            (dest/".lake"/"packages").symlink_to(packages, target_is_directory=True)
            if args.verify_cache:
                for name in ("sources.sha256", "toolchain.sha256", "cache.sha256", "dependency_hashes.py"):
                    shutil.copyfile(base/name, dest/name)
                command("python3","-B","dependency_hashes.py")
        else:
            imports = set()
            for name in inputs:
                if name.endswith(".lean"):
                    for line in (dest/name).read_text("utf-8-sig").splitlines():
                        if line.startswith("import Mathlib."):
                            imports.add(line.split()[1])
            command("lake","exe","cache","get",*sorted(imports))
        local_objects = dest/".lake"/"build"/"lib"/"lean"
        if list(dest.glob("*.olean")) or any(
                (local_objects/Path(name).with_suffix(".olean")).exists()
                for name in inputs if name.endswith(".lean")):
            raise ValueError("Pre-existing project objects")
        build = ["lake", "build"]
        if args.output:
            record("build.log", *build)
        else:
            command(*build)
        for source, expected in (("Check.lean","axioms.log"),("InspectDeps.lean","dependencies.log"),
                                 ("AdversaryProbe.lean","Replay/adversary.log")):
            result = Path(expected).name
            record(result, "lake","env","lean", source)
            digest = sha(dest/result)
            if digest != sha(base/expected):
                raise ValueError("Inspection differs from the recorded report " + expected)
            print(expected, digest, flush=True)
        check(dest, dest/"dependencies.log", dest/"axioms.log")
        for name in inputs:
            if sha(dest/name) != digests[name]:
                raise ValueError("Input changed during rebuild " + name)
        print("Rebuilt BL.banLinial : BL.Target, BL.viaCheckpoint : BL.Target and BL.internal_of_relation.")
        print("All three inspection reports are byte-identical.")
        print("The seven native decisions use Lean.ofReduceBool and the Lean compiler.")
if __name__ == "__main__":
    main()

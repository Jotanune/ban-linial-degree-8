#!/usr/bin/env python3
"""Check all recorded SHA-256 digests, including the complete Lean distribution.

Python 3.11+. Extra local files such as compiled objects are ignored.
No Lean build, external executable or mathematical search is run.
"""
from pathlib import Path, PurePosixPath
import hashlib
import re
import sys

BASE = Path(__file__).resolve().parent


def read_manifest(filename):
    entries = {}
    for number, line in enumerate(filename.read_text(encoding="utf-8-sig").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            raise ValueError(f"{filename.name} line {number}: invalid record")
        digest, member = m.groups()
        path = PurePosixPath(member)
        if (member in entries or path.is_absolute() or ".." in path.parts
                or str(path) != member or "\\" in member or ":" in member or member == "."):
            raise ValueError(f"{filename.name} line {number}: unsafe or duplicate member")
        entries[member] = digest
    if not entries:
        raise ValueError("Empty manifest")
    return entries


def main():
    files = read_manifest(BASE / "SHA256SUMS")
    required = {"metadata.json", "LEAN/SHA256SUMS", "LEAN/lean-toolchain",
                "LEAN/lake-manifest.json", "LEAN/lakefile.toml", "LEAN/fresh_build.py",
                "LEAN/BLFinal.lean", "LEAN/BLCheckpoint.lean", "LEAN/BLStatement.lean",
                "LEAN/Check.lean", "LEAN/axioms.log", "FINAL_PROOF/P11_CORRECTION.md",
                "PAPER/main.pdf", "PAPER/supplement.pdf", "PAPER/summary.pdf",
                "AI_DISCLOSURE.md", "START_HERE.md", "REVIEWER_GUIDE.md"}
    streams = {f"LEAN/Certificates/p{i}.bl" for i in range(7)}
    if (required | streams) - files.keys():
        raise ValueError("A required delivery member is absent from the manifest")
    for member, digest in files.items():
        path = (BASE / member).resolve(strict=True)
        if not path.is_relative_to(BASE):
            raise ValueError("Member resolves outside delivery: " + member)
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
                raise ValueError("SHA-256 mismatch: " + member)
    lean = read_manifest(BASE / "LEAN" / "SHA256SUMS")
    if any(files.get("LEAN/" + member) != digest for member, digest in lean.items()):
        raise ValueError("Lean and delivery manifests disagree")
    if not all(name[5:] in lean for name in streams):
        raise ValueError("Missing Lean certificate record")
    print(f"SHA-256 OK: {len(files)} listed files, including {len(lean)} Lean entries and all seven certificates.")
    print("This is an integrity check only.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"Delivery verification failed: {exc}")

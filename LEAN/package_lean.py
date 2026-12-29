"""Assemble the Lean-only distribution. Inputs must pass the recorded evidence checks."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import zipfile

from audit_closure import require
import verify_evidence as verify

base = Path(__file__).resolve().parent

def files():
    for line in verify.lines_of("BUILD.sha256"):
        yield line.split("  ",1)[1]
    for name in (
        "README.md", "OBLIGATIONS.md","AUDIT_FINAL.md","STATUS.md",
        "BUILD.sha256", "versions.txt", "runtime.sha256", "CERTIFICATES.md", "rebuild.log", "replay_modules.py",
        "ReplayModule.lean","ReplayStreams.lean","CheckEquation.lean","replay_streams.py",
        "kernel_cost.py", "verify_evidence.py","package_lean.py", "proof_path.py", "replay_libraries.py",
        "generate_eleven.py","generate_intervals.py"):
        yield name
    for folder in ("Generator","Independent","Replay","Certificates","CleanFull"):
        for path in (base/folder).rglob("*"):
            if path.is_file() and (path.suffix in {".py",".hpp",".cpp",".md",".log",".bl",".txt"} or
                                   path.name=="SHA256SUMS"):
                yield path.relative_to(base).as_posix()

def members():
    names=sorted(set(files()))
    for name in names:
        path=base/name
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(base),
                "bad input " + name)
        if name.endswith(".md"):
            for link in re.findall(r"\]\(([^)]+)\)",path.read_text("utf-8-sig")):
                if "://" in link or link.startswith("#"):
                    continue
                target = (path.parent/link.split("#",1)[0]).resolve()
                require(target.is_relative_to(base) and target.relative_to(base).as_posix() in names,
                        f"unresolved link {name}: {link}")
    return names

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path, help="Name of a new ZIP archive")
    args = parser.parse_args()
    output=args.archive.resolve()
    sidecar=output.with_suffix(output.suffix+".sha256")
    if output.exists() or sidecar.exists():
        raise FileExistsError("Choose a new ZIP name")
    verify.main()
    names=members()
    hashes={name:verify.sha(base/name) for name in names}
    data="".join(h+"  "+name+"\n" for name,h in hashes.items()).encode()
    report=base/"SHA256SUMS"
    if not report.exists():
        with report.open("xb") as file:
            file.write(data)
    require(report.read_bytes()==data, "manifest drift")
    names=sorted(names+["SHA256SUMS"])
    with zipfile.ZipFile(output,mode="x",compression=zipfile.ZIP_DEFLATED) as z:
        for name in names:
            info=zipfile.ZipInfo("Ban-Linial-Lean/"+name,date_time=(2026,12,27,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.create_system=3
            info.external_attr=0o100644 << 16
            with z.open(info,"w") as out,(base/name).open("rb") as source:
                shutil.copyfileobj(source,out,1024*1024)
    hashes["SHA256SUMS"]=hashlib.sha256(data).hexdigest()
    with zipfile.ZipFile(output) as z:
        require(z.namelist()==["Ban-Linial-Lean/"+name for name in names],"unexpected ZIP members")
        for name in names:
            with z.open("Ban-Linial-Lean/"+name) as f:
                require(hashlib.file_digest(f,"sha256").hexdigest()==hashes[name],
                        "archived data mismatch "+name)
    fingerprint=verify.sha(output)
    with sidecar.open("xb") as file:
        file.write((fingerprint+"  "+output.name+"\n").encode())
    print("Verified",len(names),"ZIP members",output.stat().st_size,"bytes")
    print(output.name,fingerprint)

if __name__=="__main__":
    main()

"""Record or verify the exact sources, options and inputs for a source-only rebuild."""
import argparse
import hashlib
from pathlib import Path
import shutil
from fresh_build import project_files, sha

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--copy",type=Path,help="Copy verified inputs to a new directory")
    parser.add_argument("--record",action="store_true",help="Create the manifest once")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    files = sorted(project_files(base) + [
        "fresh_build.py", "audit_closure.py", "dependency_hashes.py", "input_hashes.py",
        "axioms.log", "dependencies.log", "Replay/adversary.log",
        "sources.sha256", "cache.sha256", "toolchain.sha256"])
    data = "".join(sha(base/name)+"  "+name+"\n" for name in files).encode()
    manifest = base/"BUILD.sha256"
    if args.record:
        with manifest.open("xb") as file:
            file.write(data)
    if manifest.read_bytes() != data:
        raise ValueError("Build inputs differ from BUILD.sha256")
    print("Verified",len(files),"build inputs and reference files",hashlib.sha256(data).hexdigest())
    if args.copy:
        args.copy.mkdir(parents=True,exist_ok=False)
        for name in files+["BUILD.sha256"]:
            output=args.copy/name
            output.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(base/name,output)
            if sha(output)!=sha(base/name):
                raise ValueError("Copy mismatch " + name)
        print("Copied verified inputs")
if __name__=="__main__":
    main()

"""Audit the recorded artifacts. Run fresh_build.py to regenerate the Lean results."""
import hashlib
from pathlib import Path
import re
import tomllib

from audit_closure import check, read_graph, require
from fresh_build import project_files, sha

ROOT = Path(__file__).resolve().parent

def lines_of(name):
    return (ROOT/name).read_text("utf-8-sig").splitlines()

def verify_manifest(name):
    visited = set()
    for line in lines_of(name):
        digest, member = line.split("  ", 1)
        require(member not in visited, "duplicate manifest entry " + member)
        path = (ROOT/member).resolve()
        require(path.is_relative_to(ROOT) and sha(path)==digest, "mismatch " + member)
        visited.add(member)
    print("Verified",name,len(visited),"members")
    return visited

def audit_sources():
    files = set()
    todo = ["BLFinal.lean"]
    while todo:
        name = todo.pop()
        if name in files or not (ROOT/name).is_file():
            continue
        files.add(name)
        for line in lines_of(name):
            if line.startswith("import "):
                todo.append(line.split()[1]+".lean")
    require(len(files) == 77, "changed import closure")
    files |= {f"Certificates/p{i}.bl" for i in range(7)}
    manifest = "".join(sha(ROOT/name)+"  "+name+"\n" for name in sorted(files))
    stamp = hashlib.sha256(manifest.encode()).hexdigest()
    audit = (ROOT/"AUDIT_FINAL.md").read_text("utf-8-sig")
    for value in (stamp,sha(ROOT/"BLStatement.lean"),sha(ROOT/"BLCheckpoint.lean")):
        require(value in audit,"audited source changed " + value)
    print("Verified BLFinal import and stream fingerprint", stamp)
    config = tomllib.loads((ROOT/"lakefile.toml").read_text("utf-8-sig"))
    project = {item["name"] for item in config["lean_lib"]}
    for m in sorted(project):
        text = (ROOT/(m+".lean")).read_text("utf-8-sig")
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|implemented_by|extern|unsafe|partial|skipKernelTC)\b",text),
                "review source "+m)
        require(text.count("native_decide") == int(m in {f"BLCert{i}" for i in range(7)}),
                "unexpected evaluation "+m)
    return project

def check_replays(project):
    graph = read_graph(ROOT/"dependencies.log")
    modules = {}
    for value in graph.values():
        m = value["module"]
        if m in project:
            modules[m] = modules.get(m, 0)+1
    for i in range(7):
        name = f"BLCert{i}"
        require(modules.pop(name)==4, "unexpected profile module")
        size = (ROOT/"Certificates"/f"p{i}.bl").stat().st_size
        data = lines_of(f"Replay/p{i}.log")
        require(data[0]==f"{name} matches {size} bytes. Replaying all four proof dependencies." and
                data[1]==f"BL.Mask.accepted{i} replay complete." and
                data[-1].endswith("status=0") and len(data)==3,"wrong IR replay " + name)
    records = lines_of("Replay/modules.log")
    for line in records:
        match = re.fullmatch(r"(\w+) replayed (\d+) in closure (\d+)",line)
        if match:
            name,a,b = match.groups()
            require(modules.pop(name)==int(a)==int(b),"wrong coverage at "+name)
    require(not modules and records[-1].endswith("status=0"), "module replay coverage")
    print("Complete project closure replayed over module imports, seven IR runs recorded.")
    libraries={}
    for entry in graph.values():
        m=entry["module"]
        if m not in project and not m.startswith("Init."):
            libraries[m]=libraries.get(m,0)+1
    library_log=lines_of("Replay/libraries.log")
    require("Function.onFun.eq_1 has the same type and proof in both modules." in library_log and
            "Also replayed local copy of Function.onFun.eq_1 in Mathlib.Data.Finset.Sigma" in library_log,
            "missing duplicate equation check")
    for line in library_log:
        row=re.fullmatch(r"([\w.]+) replayed (\d+)",line)
        if row:
            require(libraries.pop(row[1])==int(row[2]),"library coverage "+row[1])
    require(not libraries and library_log[-1].endswith("status=0"),"incomplete library replay")
    runtime=lines_of("Replay/native.log")
    for item in lines_of("runtime.sha256"):
        require(item.split("  ",1)[1]+": OK" in runtime,"native fingerprint check")
    print("Checked library replay coverage and the native checker build report.")

def check_inputs():
    report=lines_of("Independent/results.txt")
    require(sum(line.startswith("REJECT ") for line in report)==20,"negative control count")
    rows=[dict(re.findall(r"(\w+)=(\d+)",line)) for line in report if line.startswith("ACCEPT ")]
    require(len(rows)==7, "unexpected positive case count")
    for i,row in enumerate(rows):
        line=lines_of(f"Certificates/p{i}.txt")[0]
        require(line.startswith(f"profile {i} emitted nodes "), "incomplete proposal")
        fields=dict(re.findall(r"(\w+) (\d+)",line))
        for a,b in (("visits","nodes"),("saved","memo"),("references","reused"),
                    ("integers","words"),("bytes","bytes")):
            require(row[a]==fields[b],f"profile {i} differs for {a}")
        require(int(row["bytes"])==(ROOT/f"Certificates/p{i}.bl").stat().st_size,
                "wrong stream length")
    print("Independent positive and negative checks agree with the recorded profiles.")

def main():
    if (ROOT/"SHA256SUMS").is_file():
        verify_manifest("SHA256SUMS")
    members=verify_manifest("BUILD.sha256")
    require(set(project_files(ROOT)) <= members,"unlisted build file")
    verify_manifest("Independent/SHA256SUMS")
    project=audit_sources()
    check(ROOT,ROOT/"dependencies.log",ROOT/"axioms.log")
    check_inputs()
    for name in ("axioms.log", "dependencies.log", "Replay/adversary.log"):
        require(sha(ROOT/name)==sha(ROOT/"CleanFull"/Path(name).name),
                "clean inspection mismatch " + name)
    require("Build completed successfully." in lines_of("CleanFull/build.log"),
            "no successful clean build")
    require(any(line.endswith("status=0") for line in lines_of("rebuild.log")),
            "clean build exit status")
    status=(ROOT/"STATUS.md").read_text("utf-8-sig")
    for path in ("axioms.log","dependencies.log","Replay/adversary.log"):
        require(sha(ROOT/path) in status,"incorrect report digest "+path)
    require(sha(ROOT/"BUILD.sha256") in (ROOT/"rebuild.log").read_text("utf-8-sig"),
            "source-copy fingerprint missing")
    check_replays(project)
    print("Recorded evidence checks passed.")

if __name__=="__main__":
    main()

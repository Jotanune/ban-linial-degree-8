"""Replay each project module in the recorded proof closure over its imports."""
import os
from pathlib import Path
import subprocess
import sys
import tomllib

from audit_closure import read_graph, require

def main():
    root = Path(__file__).resolve().parent
    graph = read_graph(root/"dependencies.log")
    config = tomllib.loads((root/"lakefile.toml").read_text("utf-8-sig"))
    project = {x["name"] for x in config["lean_lib"]}
    covered = set()
    total = 0
    work = {n for n, c in graph.items() if c["module"] in project}
    modules = {graph[n]["module"] for n in work}
    certificates = {f"BLCert{i}" for i in range(7)}
    require(certificates <= modules, "missing evaluation")
    env = os.environ.copy()
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake","env","printenv","LEAN_PATH"],cwd=root,text=True).strip()
    env["LEAN_NUM_THREADS"] = "1"
    for name in sorted(modules-certificates, key=lambda x:(x!="Split",x!="ElevenProof",x)):
        env["BL_REPLAY_MODULE"] = name
        expected = {n for n in work if graph[n]["module"] == name}
        env["BL_REPLAY_NAMES"] = "\n".join(sorted(expected))
        proc = subprocess.run(["lean","ReplayModule.lean"], env=env, cwd=root,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode or "PANIC" in proc.stdout:
            print(proc.stdout[-4500:],file=sys.stderr)
            raise RuntimeError("replay failed for " + name)
        lines = proc.stdout.splitlines()
        ok = {line[3:] for line in lines if line.startswith("ok ")}
        require(lines and lines[-1] == f"done {name} {len(ok)}","wrong trailer in " + name)
        require(expected == ok, "missing from replay " + str(sorted(expected-ok)))
        covered.update(expected)
        total += len(ok)
        print(name, "replayed", len(ok), "in closure", len(expected), flush=True)
    leaves = {n for n in work if graph[n]["module"] in certificates}
    require(len(leaves)==28 and covered | leaves == work, "incomplete module coverage")
    print("Successful module replays",len(modules-certificates),"total declarations",total)
    print("Reachable declarations replayed",len(covered))
    print("The 28 declarations in BLCert0–6 are checked separately by ReplayStreams.lean.")

if __name__ == "__main__":
    main()

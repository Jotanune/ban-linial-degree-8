"""Replay all reachable library declarations outside the fixed Lean distribution."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tomllib

from audit_closure import read_graph, require

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=(1,2,3))
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    graph = read_graph(base/"dependencies.log")
    config = tomllib.loads((base/"lakefile.toml").read_text("utf-8-sig"))
    project = {item["name"] for item in config["lean_lib"]}
    names = {}
    core = 0
    for n,v in graph.items():
        name = v["module"]
        if name in project:
            continue
        if name.startswith("Init."):
            core += 1
            continue
        require(name.startswith(("Mathlib.","Aesop.","Batteries.")), "unknown library "+name)
        names.setdefault(name,set()).add(n)
    env = os.environ.copy()
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake","env","printenv","LEAN_PATH"],cwd=base,text=True).strip()
    env["LEAN_NUM_THREADS"] = "1"
    # Lean generates this equation in two unrelated modules. The global
    # name index records it only once. Check both exports before replay.
    shadow = "Mathlib.Data.Finset.Sigma"
    op = "Function.onFun.eq_1"
    require(op in names["Mathlib.Algebra.BigOperators.Group.Finset.Basic"] and
            op not in names[shadow], "unexpected equation ownership")
    require(any(op in graph[n]["needs"] for n in names[shadow]),"no use of equation")
    eq = subprocess.run(["lean","CheckEquation.lean"],env=env,cwd=base,
                        capture_output=True,text=True,check=True)
    require("Function.onFun.eq_1 has the same type and proof in both modules." in eq.stdout
            and not eq.stderr, "missing equation comparison")
    print(eq.stdout.strip(),flush=True)
    def run(m):
        expected = names[m] | ({op} if m==shadow else set())
        local = dict(env, BL_REPLAY_MODULE=m, BL_REPLAY_NAMES="\n".join(sorted(expected)))
        proc = subprocess.run(["lean","ReplayModule.lean"], env=local, cwd=base,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        lines=proc.stdout.splitlines()
        ok = {line[3:] for line in lines if line.startswith("ok ")}
        if (proc.returncode or "PANIC" in proc.stdout or ok!=expected or not lines
                or lines[-1]!=f"done {m} {len(expected)}"):
            return m, 0, proc.stdout[-600:].strip()
        return m,len(names[m]),""
    failures=[]
    checked=0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for module,count,error in pool.map(run,sorted(names)):
            if not count:
                print("ERROR",module,error,flush=True)
                failures.append(module)
                continue
            print(module,"replayed",count,flush=True)
            if module==shadow:
                print("Also replayed local copy of", op, "in", shadow, flush=True)
            checked+=count
    require(not failures,"incomplete replay for " + str(failures))
    print("Successful library module replays",len(names),"reachable declarations",checked)
    print("Lean Init declarations treated as part of the toolchain",core)
if __name__ == "__main__":
    main()

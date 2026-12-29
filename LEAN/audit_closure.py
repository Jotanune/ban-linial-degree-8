"""Fail closed on unexpected proof dependencies in the Lean inspection reports."""
import json
from pathlib import Path
import re
import tomllib

PURE = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = PURE | {"Lean.ofReduceBool"}
FULL = NATIVE | {"Lean.trustCompiler"}
ROOT = "BL.banLinial"
RELATION = "BL.internal_of_relation"
VERIFY = "BL.Mask.accept_sound"
REDUCE = "BL.Mask.toTarget"
GAP = "BL.Mask.noParamGap"
ROWS = "BL.Uniform.noRemainingRows"
SMALL = "BL.internal17_26"
VIA = "BL.viaCheckpoint"
CASES = {f"BL.Mask.accepted{i}" for i in range(7)}
PURE_NAMES = (REDUCE, VERIFY, "BL.internal16", "BL.internal106",
              "BL.Mask.root_cases", "BL.Mask.Model.unite", "BL.Mask.Live.child",
              "BL.Mask.Refuted.project", "BL.Mask.maskCover_ok", "BL.Mask.visit_sound",
              "BL.Graph.firstLow", "BL.Graph.nextLow", "BL.Graph.jumpThree",
              "BL.Graph.equivalence")

def require(test, message):
    if not test:
        raise ValueError(message)

def read_graph(file):
    decls = {}
    with file.open(encoding="utf-8-sig") as f:
        for line in f:
            entry = json.loads(line)
            name = entry["name"]
            require(name not in decls, "duplicate declaration " + name)
            require(entry["unsafe"] is False and entry["module"], "unsafe or unresolved " + name)
            require(name != "sorryAx", "incomplete proof")
            decls[name] = entry
    return decls

def closure(graph, root, stop=()):
    seen = set()
    todo = [root]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        if n not in stop:
            todo.extend(graph[n]["needs"])
    return seen

def check(folder, deps, report):
    graph = read_graph(deps)
    config = tomllib.loads((folder/"lakefile.toml").read_text("utf-8-sig"))
    local = {item["name"] for item in config["lean_lib"]}
    def axioms(nodes):
        return {n for n in nodes if graph[n]["kind"] == "axiom"}
    def direct(name):
        return {n for n in graph if name in graph[n]["needs"]}
    main = closure(graph, ROOT)
    must = CASES | set(PURE_NAMES) | {"BL.Mask.twoRemaining","BL.Target"}
    require(must <= main, "missing proof links " + str(sorted(must - main)))
    require(closure(graph, RELATION) >= main, "missing relation bridge")
    require(main | closure(graph, RELATION) | closure(graph, GAP) | closure(graph, VIA) == set(graph),
            "unexpected disconnected components")
    require(graph[ROOT]["kind"] == "theorem" and graph[ROOT]["module"] == "BLFinal",
            "wrong declaration")
    via = closure(graph, VIA)
    require(ROOT not in via and VIA not in main, "unexpected link between assemblies")
    require({ROWS, SMALL, GAP, "BL.residual105"} | CASES <= via, "incomplete checkpoint")
    normal = {"BL.Mask.accepted0","BL.Mask.accepted1"}
    for n in (ROWS,SMALL):
        require((closure(graph,n) & CASES) == normal, "wrong profiles for " + n)
        require(axioms(closure(graph,n,normal)) == PURE, "unexpected assumption in "+n)
    require((closure(graph,GAP) & CASES) == (CASES-normal), "wrong gap profiles")
    for n in ("rows06_ok","rows07_ok","rows16_ok","rows17_ok","toLive5"):
        decl = "BL.Uniform."+n
        require(decl in closure(graph,ROWS) and axioms(closure(graph,decl)) <= PURE,
                "missing pure bridge " + decl)
    require(axioms(closure(graph,VIA,CASES)) == PURE, "native step outside checkpoint leaves")
    for n in (ROOT, RELATION, VIA, GAP, SMALL, ROWS):
        nodes = closure(graph, n)
        require(axioms(nodes) == FULL, "unexpected transitive axioms of " + n)
        loc = {x for x in nodes if graph[x]["module"] in local}
        print(n, "closure", len(nodes), "project", len(loc), "project modules",
              len({graph[x]["module"] for x in loc}))
    for n in PURE_NAMES:
        require(axioms(closure(graph, n)) <= PURE, "unexpected trust in " + n)
    require(axioms(closure(graph, ROOT, CASES)) == PURE, "native step outside the seven streams")
    require(direct("Lean.ofReduceBool") == {n+"._proof_1" for n in CASES},
            "unexpected use of native proof")
    require(direct("Lean.trustCompiler") == {"Lean.reduceBool"}, "unexpected compiler marker")
    require(graph["Lean.reduceBool"]["module"] == "Init.Core" and
            graph["Lean.ofReduceBool"]["module"] == "Init.Core" and
            graph["Lean.trustCompiler"]["module"] == "Init.Core", "unexpected origins")
    for i in range(7):
        name = f"BL.Mask.accepted{i}"
        args = {f"BL.Mask.stream{i}", "BL.Mask.accept", "BL.Mask.root"}
        require(args <= set(graph[name+"._nativeDecide_1"]["needs"]),
                "unexpected native computation " + name)
        require(graph[name]["module"] == f"BLCert{i}" and
                graph[name]["kind"] == "theorem", "wrong computation module")
        require(closure(graph, f"BL.Mask.excluded{i}") & CASES == {name},
                "certificate cross dependency " + name)
        require(VERIFY in closure(graph, f"BL.Mask.excluded{i}"), "missing validator")
    text = report.read_text("utf-8-sig")
    for n, expected in ((ROOT,NATIVE),(RELATION,NATIVE),(VIA,NATIVE),(SMALL,NATIVE),
                        (ROWS,NATIVE),(VERIFY,PURE),(REDUCE,PURE)):
        results = re.findall("^'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]", text, re.M)
        require(results and all(set(v.split(", ")) == expected for v in results),
                "bad #print axioms report for " + n)
    print("All transitive axioms including opaque bodies", ", ".join(sorted(axioms(main))))
    print("Proof without native leaves", ", ".join(sorted(axioms(closure(graph, ROOT, CASES)))))
    print("Native proof sites", ", ".join(sorted(CASES)))
    print("Checked the declaration graph and inspection report.")

if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    check(base, base/"dependencies.log", base/"axioms.log")

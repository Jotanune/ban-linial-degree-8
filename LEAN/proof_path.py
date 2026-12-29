"""Show shortest dependency paths in the checked Lean declaration graph."""
import argparse
from collections import deque
from pathlib import Path

from audit_closure import read_graph

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default="BL.banLinial", help="Initial Lean declaration")
    parser.add_argument("names", nargs="*", help="Destination declarations. Default is every axiom.")
    args=parser.parse_args()
    graph=read_graph(Path(__file__).with_name("dependencies.log"))
    for name in [args.root]+args.names:
        if name not in graph:
            parser.error("Declaration absent from all recorded closures " + name)
    parents={args.root:None}
    todo=deque([args.root])
    while todo:
        n=todo.popleft()
        for d in sorted(graph[n]["needs"]):
            if d in parents:
                continue
            parents[d]=n
            todo.append(d)
    names=args.names or sorted(n for n in parents if graph[n]["kind"]=="axiom")
    print(args.root, "reaches", len(parents), "declarations including itself")
    for dest in names:
        if dest not in parents:
            print("Unreachable from this root",dest)
            continue
        path=[]
        p=dest
        while p is not None:
            path.append(p)
            p=parents[p]
        print()
        for i,p in enumerate(reversed(path)):
            label = " -> " if i else "    "
            print(label+p+"  ["+graph[p]["module"]+"]")

if __name__=="__main__":
    main()

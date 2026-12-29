"""Independent residual-degree generator and direct local witness checks."""
import json
from collections import Counter
from itertools import product, combinations
from pathlib import Path

def demand(ok):
    if not ok: raise ValueError('incomplete or invalid local proof')

def fill(degrees,edges,i=0):
    if i==6:
        yield edges
        return
    rest=[j for j in range(i+1,6) if degrees[j]>0]
    if degrees[i]<0 or degrees[i]>len(rest):return
    for target in combinations(rest,degrees[i]):
        new=list(degrees)
        for j in target:new[j]-=1
        yield from fill(new,edges|{(i,j) for j in target},i+1)

def selected(mask,n):
    demand(type(mask)==int and 0<=mask<2**n)
    return {i for i in range(n) if mask//(2**i)%2}

def verify(edges,mask,n):
    S=selected(mask,n)
    deg=Counter(v for e in edges if set(e)<=S for v in e)
    demand((len(S)==7 and all(deg[v]>=4 for v in S)) or
           (len(S)==8 and sum(deg.values())>36))
    return len(S)

def main():
    data=json.loads(Path(__file__).with_name('sixteen.json').read_text('ascii'))
    patterns={tuple(k for i,num in enumerate(row) for k in [i]*num)
              for row in product(range(5),repeat=6) if sum(row)==4 and
              list(row)==sorted(row,reverse=True)}
    demand(len(patterns)==5)
    counts=[]
    for p in sorted(patterns):
        cases=rows=0
        for high in fill([2+p.count(i) for i in range(6)],set()):
            edges=high|{(i,6+j) for i in range(6) for j in range(4) if p[j]!=i}
            a=[sum(2**j for j in range(10) if (min(i,j),max(i,j)) in edges) for i in range(10)]
            entry=data.pop(','.join(map(str,a)))
            cases+=1
            if type(entry)==int:
                verify(edges,entry,10)
            else:
                for m in range(1024):
                    neighbors=selected(m,10)
                    if len(neighbors)!=5:continue
                    verify(edges|{(i,10) for i in neighbors},entry.pop(str(m)),11)
                    rows+=1
                demand(not entry)
        counts.append((cases,rows))
        print(p,cases,rows)
    demand(not data and sum(c for c,_ in counts)==100 and sum(r for _,r in counts)==3024)
    print('PASS 16: 100 ten-vertex matrices, 3024 final rows')
if __name__=='__main__': main()

"""P88. Perfiles de los restos en orden par, h=k=0.
Uso: python pruebas/joint88.py pair   (o diamond, triad).
Un estado superviviente implica que el metodo no decide.
"""
from collections import Counter
import sys
pc=int.bit_count
def bound(t):return max(0,2*t)
def graph(edges):
    g=[0]*(1+max(max(e) for e in edges))
    for i,j in edges:
        assert i!=j and not(g[i]>>j&1)
        g[i]|=1<<j
        g[j]|=1<<i
    return g
def root(name):
    if name=="pair":
        # c,d,e,i,j,p,x,y; L=A-y, M=B-x
        edges=[(i,j)for i in range(5)for j in range(i+1,5)if(i,j)!=(3,4)]
        edges += [(5,3),(5,4),(6,0),(6,1),(6,5),(7,2),(7,3),(7,4),(7,5)]
        return graph(edges),[4,4],[[2,2,1,1,1,2,2,3],[1,1,2,2,2,2,3,1]],[0,0]
    if name=="diamond":
        # u,v,i,j,b,z_i,z_j
        edges=[(0,1),(0,2),(0,3),(1,2),(1,3),(4,2),(4,3),(5,3),(5,4),(6,2),(6,4)]
        return graph(edges),[5,2],[[2,2,1,1,1,3,3],[3]*7],[0,-1]
    if name=="triad":
        # a,b,c,t,p,z
        edges=[(i,j)for i in range(4)for j in range(i+1,4)]+[(0,4),(3,4),(4,5),(3,5)]
        return graph(edges),[4,2],[[2,2,2,0,2,3],[2,3,3,3,3,3]],[0,-1]
    raise ValueError(name)
def check(G,A,L,F):
    k=len(G);N=1<<k;full=N-1
    count[k]+=1
    if sum(count.values())>500000:raise RuntimeError('limite de estados')
    if k==14 or max(A)>=10:
        print("Superviviente",A,F,G,L);return False
    assert all(pc(G[i])+L[0][i]+L[1][i]==8 for i in range(k))
    assert all(F[z] in (-1,0) and A[z]<=10 and min(L[z])>=0 for z in range(2))
    E=[0]*N
    W=[[F[z]]*N for z in range(2)]
    for s in range(1,N):
        bit=s&-s;i=pc(bit-1);q=s^bit;l=pc(s)
        e=pc(G[i]&q)
        E[s]=E[q]+e
        if l>=3 and E[s]>3*l-6:return True
        for z in range(2):
            W[z][s]=W[z][q]+e+L[z][i]-3
            if W[z][s]>bound(l-A[z]):return True
    best=None
    for z in (0,1):
        need={0}
        for s in range(1,N):
            if (pc(s)<A[z] and W[z][s]==0) or W[1-z][full^s]>0:
                t=s
                while True:
                    for i in range(k):
                        if t>>i&1 and L[z][i]+pc(G[i]&t)<=3:
                            t^=1<<i;break
                    else:break
                need.add(t)
        free=sum((v>0)<<i for i,v in enumerate(L[z]))
        opts=[]
        for d in range(3+F[z],4):
            X=[x for x in range(N) if x&~free==0 and 0<=8-d-pc(x)<=3-F[1-z]]
            for s in range(N):
                n=pc(s)
                lo=W[z][s]+3-d-bound(n-A[z]-1)
                hi=bound(n+1-A[1-z])-W[1-z][s]+3
                if lo>0:X=[x for x in X if pc(x&s)>=lo]
                if hi<8-d:X=[x for x in X if 8-d-pc(x&~s)<=hi]
                if n>=2 and 3*n-3-E[s]<n:X=[x for x in X if pc(x&s)<=3*n-3-E[s]]
                if not X:break
            opts.extend((z,d,x)for x in X)
        for t in sorted(need):
            viable=[o for o in opts if o[1]+pc(o[2]&t)<=3]
            if not viable:return True
            if best is None or len(viable)<len(best):best=viable
    for z,d,x in best:
        g=[a|(((x>>i)&1)<<k)for i,a in enumerate(G)]+[x]
        a=A[:];a[z]+=1
        f=F[:];f[z]+=3-d
        l=L[:];l[z]=[u-((x>>i)&1)for i,u in enumerate(L[z])]+[d]
        l[1-z]=L[1-z]+[8-d-pc(x)]
        if not check(g,a,l,f):return False
    return True
if __name__=="__main__":
    for name in sys.argv[1:] or ("pair","diamond"):
        count=Counter()
        ok=check(*root(name))
        print(name,sorted(count.items()),"agotado" if ok else "incompleto")
        if not ok:sys.exit(1)

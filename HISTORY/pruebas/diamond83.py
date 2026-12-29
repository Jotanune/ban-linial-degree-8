"""P83. Comprobacion finita en las dos ramas impares. Ejecutar python pruebas/diamond83.py."""
from collections import Counter
cnt=Counter()
pc=int.bit_count
def b(t):return max(0,2*t-1)+int(t< -5 or t>6)
def check(G,A,L,F):
    k=len(G)
    assert max(A)<=9
    idx=range(k)
    full=(1<<k)-1
    masks=range(1<<k)
    assert all(pc(G[i])+L[0][i]+L[1][i]==8 for i in idx)
    cnt[k]+=1
    E=[0]*(1<<k)
    w=[[0]*(1<<k) for z in (0,1)]
    for s in masks:
        if s:
            i=pc((s&-s)-1);q=s^(1<<i)
            e=pc(G[i]&q)
            E[s]=E[q]+e
            if pc(s)>=3 and E[s]>3*pc(s)-6:return True
            for z in (0,1):w[z][s]=w[z][q]+e+L[z][i]-3
        for z in (0,1):
            if F[z]+w[z][s]>b(pc(s)-A[z]):return True
    best=None
    for z in (0,1):
        need={0}
        for s in masks:
            if not s:continue
            r=A[z]-pc(s)
            if r>=0 and F[z]+w[z][s]>=0 or r>=-1 and F[z^1]+w[z^1][full^s]>0:
                q=s
                for i in idx:
                    t=q
                    for j in idx:
                        if q>>j&1 and pc(G[j]&q)+L[z][j]<=3:q^=1<<j
                    if t==q:break
                need.add(q)
        free=sum((L[z][j]>0)<<j for j in idx)
        alts=[]
        V=[(s,pc(s)) for s in masks]
        for d in range(2+F[z],4):
            if F[z]+3-d>b(-A[z]-1):continue
            X=[x for x in masks if x&~free==0 and 0<=8-d-pc(x)<=4-F[z^1]]
            for s,l in V:
                # Los unicos conjuntos nuevos son los del lado propio sin x,
                # los del lado opuesto con x y los marcados con x.
                lo=F[z]+w[z][s]+3-d-b(l-A[z]-1)
                hi=b(l+1-A[z^1])-F[z^1]-w[z^1][s]+3
                if lo>0:X=[x for x in X if pc(x&s)>=lo]
                if hi<8-d:X=[x for x in X if pc(x&s)+8-d-pc(x)<=hi]
                if l>=2 and 3*l-3-E[s]<l:X=[x for x in X if pc(x&s)<=3*l-3-E[s]]
                if not X:break
            alts.extend((z,d,x) for x in X)
        for q in sorted(need):
            opt=[o for o in alts if o[1]+pc(q&o[2])<=3]
            if not opt:return True
            if best is None or len(opt)<len(best):best=opt
    if k==12:
        print("superviviente",A,F,G,L);return False
    for z,d,x in best:
        g=[a+(((x>>i)&1)<<k) for i,a in enumerate(G)]+[x]
        a=A[:];a[z]+=1
        f=F[:];f[z]+=3-d
        l=L[:]
        l[z]=[u-((x>>i)&1) for i,u in enumerate(L[z])]+[d]
        l[z^1]=L[z^1]+[8-d-pc(x)]
        if not check(g,a,l,f):return False
    return True

G=[14,13,83,51,108,24,20] # u,v,i,j,b,z_i,z_j
ok=check(G,[5,1],[[2,2,1,1,1,3,3],[3]*7],[0,0])
print(sorted(cnt.items()))
if not ok:raise RuntimeError("arbol incompleto")
print("agotado")

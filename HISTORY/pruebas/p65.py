"""Cómputo entero de P65, sin reducir por simetrías de las etiquetas de los padres."""
from itertools import combinations as choose, combinations_with_replacement as multic,product

def subsets(P,lo,hi):
    return [frozenset(s) for j in range(lo,hi+1) for s in choose(P,j)]
def options(t):
    P=list(range(3+t))
    S=set(P[:3])
    for z in range(t//2+1):
        for B in multic([s for s in subsets(P,0,3) if len(s&S)<=2],t-2*z):
            for Z in multic(subsets(P,0,6),z):
                U=B+Z
                if any(len(s)>=3 and not any(i!=j and s<=y for j,y in enumerate(B)) for i,s in enumerate(B)):continue
                left=tuple((2 if i<3 else 5)-sum(i in s for s in U) for i in P)
                if min(left)<0: continue
                yield left,B,Z

def dirty(L,B,Z,h):
    s=(B+Z)[h]
    b=h<len(B)
    top=(7 if b else 8)-len(s)
    for d in product(*(range(1+min(L[i],top)) if i in s else range(1) for i in range(len(L)))):
        if sum(d)>top:continue
        if not sum(d):yield d;continue
        if b:
            if len(s)>2:continue
            if len(s)==2:
                if min(d[i] for i in s)==0:continue
                if max(d)>3 or (sum(d)==4 and max(d)==3):continue
                if sum(d)==2 and B.count(s)<2:continue
        if not b and len(s)<2:continue
        yield d
def mmin(L,B,Z):
    t=len(L)-3
    m0=2+2*t-len(Z)+sum(L)
    K= sum(7-len(s) for s in B)+sum(8-len(s) for s in Z)
    dd=[list(dirty(L,B,Z,h)) for h in range(len(B+Z))]
    best=1000
    arg=None
    for A in product(*dd):
        free=[max(0,L[i]-sum(r[i] for r in A)) for i in range(len(L))]
        c=sum(free)
        occ=sum(sum(r) for r in A)
        special=min(8,3*sum(free[3:]))
        clean=5*c-(K-occ)-special
        rmax=max(0,clean)
        result=m0+rmax
        if result<best:best=result;arg=A
    return best,arg
def run(t):
    best=1000
    count=0
    for L,B,Z in options(t):
        k,arg=mmin(L,B,Z)
        if k<best: best,example=k,(L,B,Z,arg)
        count+=1
    print("extra",t,"profiles",count,"minimum",best,"sample",example,flush=True)
    return best

if __name__=="__main__":
    assert [run(t) for t in range(4)] == [38,35,36,36]

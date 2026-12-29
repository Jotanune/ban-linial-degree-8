from itertools import combinations as C
from collections import Counter
import sys
cnt=Counter()
def root(l):
    n=11
    deg=[5]*l+[6]*(10-l) + [5]
    if l==5:deg[9]=7
    pairs=[(i,j) for i in range(10) for j in range(i+1,10)]+[(10,i) for i in range(10)]
    rows=[0]*n
    subsets=[(sum(1<<j for j in q),q) for k in (7,8) for q in C(range(10),k)]
    subsets2=[(sum(1<<j for j in q)+1024,q+(10,)) for k in (6,7) for q in C(range(10),k)]
    def leaf(s):
        cnt[s[0]]+=1
        return s
    def go(t):
        if t==45 or t>45:
            for m,q in subsets if t==45 else subsets2:
                if len(q)==7:
                    if all((rows[j]&m).bit_count()>=4 for j in q):return leaf(('core',m))
                elif sum((rows[j]&m).bit_count() for j in q)>36:return leaf(('edges',m))
        if t==55:raise RuntimeError(rows)
        i,j=pairs[t]
        def child(b):
            rows[i]|=b<<j;rows[j]|=b<<i
            try:
                if b and j<l and i<l:return leaf(('low',i,j))
                for a in ((i,j) if t<45 else (10,)):
                    d=(rows[a]&1023).bit_count()
                    rem=(9-j) if a==i else 8-i
                    if d>deg[a] or d+rem<deg[a]:return leaf(('degree',a))
                if b and t<45:
                    for k in range(i+1,j):
                        if deg[k]==deg[j] and (rows[k]^rows[j])&((1<<i)-1)==0 and not (rows[k]>>i&1):
                            return leaf(('lex',i,k,j))
                if b and t<45:
                    for k in range(i):
                        if deg[k]==deg[i] and (rows[k]^rows[i])&((1<<j)-1)&~((1<<k)|(1<<i))==0 and not (rows[k]>>j&1):
                            return leaf(('lex',j,k,i))
                return go(t+1)
            finally:rows[i]^=b<<j;rows[j]^=b<<i
        return ('fork',i,j,child(0),child(1))
    return go(0)

def emit(t):
    if t[0]!='fork':return '('+' '.join(map(str,t))+')'
    _,i,j,a,b=t
    return f'(fork {i} {j} {emit(a)} {emit(b)})'

def size(t):
    return 1 if t[0]!='fork' else size(t[3])+size(t[4])
def emitProof(l,t,on,off):
    global counter
    if size(t)<=90:
        proof=f'⟨{emit(t)}, by decide +kernel⟩'
    else:
        _,i,j,a,b=t
        both=(1<<(11*i+j))|(1<<(11*j+i))
        left=emitProof(l,a,on,off|both)
        right=emitProof(l,b,on|both,off)
        proof=f'merge {l} {on} {off} {i} {j} {left} {right}'
    counter+=1
    name='piece'+str(counter)
    print(f'private theorem {name} : Settled {l} {on} {off} :=\n  {proof}')
    return name

if __name__=='__main__':
    print("""import Eleven
namespace BL.Eleven
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192""")
    counter=0
    for l in [5,4]:
        last=emitProof(l,root(l),0,sum(1<<(12*i) for i in range(10)))
        print(f'theorem no{l} (A : Graph I) : ¬ Valid {l} A := impossible {last}')
    print('end BL.Eleven')

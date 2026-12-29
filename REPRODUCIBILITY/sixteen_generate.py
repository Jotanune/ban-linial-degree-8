"""Emit positive witnesses for the reduced 16-vertex calculation."""
import json
from itertools import combinations as C
from pathlib import Path

def first_bad(rows, must):
    n=len(rows)
    for k in (7,8):
        for q in C(range(n),k):
            mask=sum(1<<j for j in q)
            if not (must & mask): continue
            d=[(rows[i]&mask).bit_count() for i in q]
            if (k==7 and min(d)>=4) or (k==8 and sum(d)>36): return mask
    return 0

def join(rows,m):
    return [v|(((m>>i)&1)<<len(rows)) for i,v in enumerate(rows)]+[m]

def tables():
    for m in ['0000','0001','0011','0012','0123']:
        for edges in C(list(C(range(6),2)),8):
            a=[0]*6
            for i,j in edges:
                a[i]|=1<<j
                a[j]|=1<<i
            if any(a[i].bit_count()!=2+m.count(str(i)) for i in range(6)): continue
            for k in m: a=join(a,63^(1<<int(k)))
            early=first_bad(a,1023)
            key=','.join(map(str,a))
            if early:
                yield key,early
            else:
                cert={}
                for q in C(range(10),5):
                    w=sum(1<<j for j in q)
                    bad=first_bad(join(a,w),1024)
                    if not bad: raise ValueError((a,w))
                    cert[str(w)]=bad
                yield key,cert
if __name__=='__main__':
    data=dict(tables())
    print(len(data),sum(isinstance(e,dict) for e in data.values()))
    Path(__file__).with_name('sixteen.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n',encoding='ascii',newline='\n')

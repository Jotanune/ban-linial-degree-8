#!/usr/bin/env python3
"""Check the frozen proof lineage and all digest prefixes in A60's program table."""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import re,gzip
def check(ok,label):
    if not ok: raise ValueError(label)
def lines(b):
    return b.decode("utf-8-sig").splitlines()
proof=Path(__file__).resolve().parents[1]/'FINAL_PROOF'
with ZipFile(proof/'candidate.zip') as ar:
    a=gzip.decompress(ar.read('datos/active_a60.md.gz'))
    check(sha256(a).hexdigest()=='85831afafb520a9c1c98f18f15b2a5775178b87d3ef98acbe73f5c3c71f93daa','A60')
    def body(s):
        return '\n'.join(lines(s)).split('## P1. ',1)[1].split('## Conclusión del teorema',1)[0].strip()
    check(body(a)==body(ar.read('ACTIVE_PROOF.md')),'body')
    print('A60 audited proof body agrees through P90 after newline normalization.')
    table='\n'.join(s for s in lines(ar.read('AUDIT60.md')) if s.startswith('| P'))
    hashes={sha256(ar.read(k)).hexdigest():k for k in ar.namelist()
            if k.startswith(('pruebas/','datos/'))}
    for ref in re.findall(r'\b[0-9a-f]{12}\b',table):
        names=[k for h,k in hashes.items() if h.startswith(ref)]
        check(len(names)==1,(ref,names))
        print(ref,names[0])
    a61='\n'.join(lines(ar.read('AUDIT61.md')))
    for name in ['pruebas/profile97.cpp','datos/profile97_0.txt','datos/profile97_1.txt']:
        h=sha256(ar.read(name)).hexdigest()
        check(h in a61 and name in a61,name)
        print(h,name)
    print('OK A60 and A61 source inventory')

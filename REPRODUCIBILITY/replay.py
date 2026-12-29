#!/usr/bin/env python3
"""Replay from the frozen source archive under Linux."""
import argparse, hashlib, resource, subprocess, sys, tempfile, zipfile
from pathlib import Path
here = Path(__file__).resolve().parent
proof = here.parent/'FINAL_PROOF'
def require(ok, label):
    if not ok: raise RuntimeError(label)
def digest(b): return hashlib.sha256(b).hexdigest()
def unpack(t):
    z = proof/'candidate.zip'
    require(digest(z.read_bytes()) == (proof/'candidate.sha256').read_text().split()[0], 'archive')
    lines = (proof/'candidate.files.sha256').read_text(encoding="utf-8-sig").splitlines()
    files = {f:k for k,f in (s.split('  ',1) for s in lines)}
    with zipfile.ZipFile(z) as ar:
        require(len(files)==len(ar.namelist()) and set(files)==set(ar.namelist()),'inventory')
        for f,k in files.items():
            dest = (t/f).resolve()
            require(t in dest.parents, f)
            content = ar.read(f)
            require(digest(content)==k, f)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(content)
    print('Snapshot verified',len(files),flush=True)
def run(t,*args):
    print('>',*args,flush=True)
    proc=subprocess.run(args,cwd=t,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout[-1800:])
        proc.check_returncode()
    return proc.stdout
def readRows(b,marker):
    lines=b.decode('ascii').splitlines()
    require(len(lines)>=14 and lines[-1]==marker, marker)
    r = [tuple(map(int,s.split())) for s in lines[-14:-1]]
    require([a for a,b,c in r]==list(range(3,16)) and r[-1]==(15,0,0),'depth')
    require(all(b>=c>=0 for a,b,c in r),'counts')
    return r
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--region',action='store_true',help='rebuild both P10 regions')
    parser.add_argument('--h97',action='store_true',help='run both exhaustive triangle checkers')
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--integrity-only',action='store_true')
    parser.add_argument('--ubsan',action='store_true',help='instrument both triangle engines')
    opt=parser.parse_args()
    with tempfile.TemporaryDirectory() as w:
        t=Path(w).resolve()
        unpack(t)
        if opt.integrity_only: return
        args=['--region'] if opt.region or opt.all else []
        print(run(t,sys.executable,'-B','pruebas/reproducir.py',*args).decode())
        if not (opt.h97 or opt.all): return
        stack=resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,stack[1]))
        flags=['-std=c++20','-O3','-march=native']
        if opt.ubsan: flags+=['-fsanitize=undefined','-fno-sanitize-recover=all','-D_GLIBCXX_ASSERTIONS']
        for src,exe in [(t/'pruebas/profile97.cpp','first'),(here/'independent.cpp','second')]:
            run(t,'g++',*flags,src,'-o',exe)
        for e,n in [('0',2764530),('1',894521)]:
            ref=(t/'datos'/('profile97_'+e+'.txt')).read_bytes()
            a=run(t,'./first',e,'2')
            require(a==ref,'original transcript '+e)
            r=readRows(a,'tree exhausted')
            require(sum(b for _,b,_ in r)==n,'reference total')
            b=run(t,'./second',e)
            require(readRows(b,'complete')==r,'independent counts '+e)
            print('H97',e,n,'verified',flush=True)
        print('DONE. P10 regeneration:',bool(args))
if __name__=='__main__': main()

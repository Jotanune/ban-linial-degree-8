"""Fingerprint the pinned Linux build inputs. Run inside the built Lean project."""
import hashlib, json, os, subprocess, sys
from pathlib import Path

def sha(path):
    if path.is_symlink():
        return hashlib.sha256(os.fsencode(os.readlink(path))).hexdigest()
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args])

lock = json.loads(Path('lake-manifest.json').read_text('utf-8-sig'))
def emit(name,pairs):
    items = sorted(pairs)
    body = ''.join(sha(path)+'  '+label+'\n' for label,path in items).encode()
    out = Path(name+'.sha256')
    if sys.argv[1:]==['--record']:
        out.write_bytes(body)
    elif body!=out.read_bytes():
        raise ValueError(f'{out} differs in this environment')
    print(name,len(items),hashlib.sha256(body).hexdigest(),flush=True)

packages=Path(lock['packagesDir'])
sources=[]
objects=[]
for repo in lock['packages']:
    path = packages/repo['name']
    if git(path,'rev-parse','HEAD').decode().strip()!=repo['rev']:
        raise ValueError(repo['name'])
    for rel in git(path,'ls-files','-z').decode().split('\0'):
        if rel:
            f=path/rel
            sources.append((str(f),f))
    for f in (path/'.lake/build/lib/lean').rglob('*.olean'):
        objects.append((str(f),f))
emit('sources',sources)
emit('cache',objects)
prefix=Path(subprocess.check_output(['lean','--print-prefix']).decode().strip())
emit('toolchain',((str(f.relative_to(prefix)),f) for f in prefix.rglob('*') if f.is_file()))

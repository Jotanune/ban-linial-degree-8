"""Optional diagnostic. This budget test is separate from all checked proofs."""
from pathlib import Path
import subprocess
import time
import tempfile

base = Path.cwd()
sample = (base/"MaskSample.lean").read_text("utf-8-sig").split("#eval")[0]
sample += """set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
example : accept p sB aB = true := by decide +kernel
"""
envpath = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip()
import os
with tempfile.TemporaryDirectory() as work:
    loc = Path(work)/"CostB.lean"
    loc.write_text(sample,encoding="utf-8")
    for input_file in base.glob("P10prefix?.bl"):
        (Path(work)/input_file.name).write_bytes(input_file.read_bytes())
    # Remove relative paths from the environment, retaining only this build.
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(Path(x).resolve()) for x in envpath.split(os.pathsep))
    t=time.monotonic()
    p=subprocess.Popen(["lean","./"+loc.name],cwd=work,env=env)
    peak=0
    budget="completed"
    while p.poll() is None:
        try:
            for line in Path(f"/proc/{p.pid}/status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    peak=max(peak,int(line.split()[1]))
        except (FileNotFoundError,ProcessLookupError):
            break
        if peak>4194304 or time.monotonic()-t>90:
            budget="budget interruption, no proof obtained"
            p.terminate()
            break
        time.sleep(0.1)
    rc=p.wait()
    print(f"Kernel sample B, 5948 bytes, RSS limit 4194304 KiB, time limit 90 s")
    print(f"{budget}, elapsed {time.monotonic()-t:.2f} s, peak measured {peak} KiB, exit {rc}")
    if rc!=0 and budget=="completed":
        raise RuntimeError("unexpected failure")

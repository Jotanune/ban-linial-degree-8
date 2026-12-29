"""Replay each native leaf using Lean IR in a separate process, without a project plugin."""
import argparse
import os
from pathlib import Path
import subprocess
import time

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=int, nargs="+", choices=range(7),
                        help="Default is to replay all seven")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake","env","printenv","LEAN_PATH"],cwd=base,text=True).strip()
    env["LEAN_NUM_THREADS"] = "1"
    for i in dict.fromkeys(args.profiles or range(7)):
        env["BL_REPLAY_PROFILE"] = str(i)
        start = time.monotonic()
        result = subprocess.run(["lean","ReplayStreams.lean"],cwd=base,env=env,
                                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout.strip(),flush=True)
        if (result.returncode or "PANIC" in result.stdout or
            not result.stdout.strip().endswith(f"BL.Mask.accepted{i} replay complete.")):
            raise RuntimeError(f"Failed replay of profile {i}")
        print(f"Profile {i} elapsed {time.monotonic()-start:.2f} seconds",flush=True)

if __name__ == "__main__":
    main()

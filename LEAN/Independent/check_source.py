"""Compare literal parameters and the byte population table with the Lean inputs."""
from pathlib import Path
import re


def check(condition, message):
    if not condition:
        raise ValueError(message)


machine = Path("BLMachine.lean").read_text(encoding="utf-8")
weights = machine.split("def byteWeights : Array Nat := #[", 1)[1].split("]", 1)[0]
check([int(x) for x in weights.split(",")] == [bin(x).count("1") for x in range(256)],
      "unexpected byteWeights")
cpp = Path("Independent/check.cpp").read_text(encoding="utf-8")
table = cpp.split("constexpr Case cases[] = {", 1)[1].split("};", 1)[0]
profiles = re.findall(r"\{([^{}]*)\}", table)
check(len(profiles) == 7, "unexpected profile count")
for i, row in enumerate(profiles):
    floor, extra, rank, parity, start = map(int, row.split(","))
    src = Path(f"BLCert{i}.lean").read_text(encoding="utf-8").splitlines()
    check(f'def stream{i} := include_str "Certificates/p{i}.bl"' in src, f"stream {i}")
    check(f"theorem accepted{i} : accept ⟨{floor},{extra},{rank}⟩ "
          f"(root {parity} {start}) stream{i} = true := by" in src, f"profile {i}")
print("MATCH 256 byte populations, seven stream paths, seven limit and root tuples")

"""Rebuild a Lean module for one finite exclusion."""

import subprocess
import sys
from pathlib import Path


def replay(k, m, rings):
    name = f"p{k}_{m}_{rings}"
    module = f"Case{k}_{m}_{rings}"
    encoded = Path(name + ".utf8")
    table = {i: i + 256 for i in range(256)}
    with open(name + ".lrat", "rb") as src, encoded.open("w", encoding="utf-8") as dst:
        while chunk := src.read(1048576):
            dst.write(chunk.decode("latin1").translate(table))
    source = Path(module + ".lean")
    source.write_text(f'''import Certificate
namespace Rings
theorem {name} : ¬ ExistsGraph {m} {m * rings} {k} := by
  apply exclude _ _ _ (include_str "{name}.txt") (include_str "{name}.utf8")
  · decide
  native_decide
end Rings
''')
    subprocess.run(
        [
            "lean",
            "-s",
            "65536",
            "--load-dynlib=./libProof.so",
            "-o",
            module + ".olean",
            str(source.resolve()),
        ],
        check=True,
    )
    print("verified", name, flush=True)


if __name__ == "__main__":
    replay(*map(int, sys.argv[1:]))

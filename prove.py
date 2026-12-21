"""Emit an LRAT proof from the selected vertex sets for one order."""

import math
import subprocess
import sys
from pathlib import Path


def variable(m, i, j):
    return 1 + (i // m * 2 + j // m) * m + (j - i) % m


def constraints(m, rings):
    n = m * rings

    def v(i, j):
        return variable(m, i, j)

    for x in range(0, n, m):
        for y in range(n):
            yield [-v(x, y), -v(y, x)]
            for z in range(n):
                yield [-v(x, y), -v(y, z), -v(x, z)]
    if rings == 2:
        for j in range(m, n):
            for a in [v(0, j), v(j, 0)]:
                yield [v(0, m), -a]
    for j in range(1, m):
        if math.gcd(j, m) == 1:
            yield [v(0, 1), -v(0, j)]


def hit(m, vertices):
    return list(
        dict.fromkeys(variable(m, i, j) for i in vertices for j in vertices if i != j)
    )


def write_formula(k, m, rings):
    name = f"p{k}_{m}_{rings}"
    rules = list(constraints(m, rings))
    sets = Path(name + ".txt").read_text().splitlines()
    with open(name + ".cnf", "w") as out:
        print("p cnf", 4 * m, len(rules) + len(sets), file=out)
        for clause in rules:
            print(*clause, 0, file=out)
        for line in sets:
            vertices = list(map(int, line.split()))
            print(*hit(m, vertices), 0, file=out)
    return name


def prove(k, m, rings):
    name = write_formula(k, m, rings)
    result = subprocess.run(
        ["cadical", "-q", "--plain", "--lrat", name + ".cnf", name + ".lrat"],
        check=False,
    )
    if result.returncode != 20:
        raise RuntimeError(
            f"Expected UNSAT for {name}, got exit code {result.returncode}"
        )


if __name__ == "__main__":
    prove(*map(int, sys.argv[1:]))

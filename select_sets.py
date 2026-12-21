"""Optional discovery step. Only this script requires python-sat."""

import sys
from pathlib import Path

from pysat.solvers import Solver

from prove import constraints, hit, variable


def independent(pool, need, nonneighbors):
    if need == 0:
        return []
    while pool.bit_count() >= need:
        x = (pool & -pool).bit_length() - 1
        pool ^= 1 << x
        rest = independent(pool & nonneighbors[x], need - 1, nonneighbors)
        if rest is not None:
            return [x] + rest
    return None


def complement(model, m, n):
    def missing(i, j):
        return model[variable(m, i, j) - 1] < 0

    mask = (1 << m) - 1
    rows = []
    for i in range(0, n, m):
        row = sum(
            1 << j for j in range(n) if i != j and missing(i, j) and missing(j, i)
        )
        low, high = row & mask, row >> m
        for h in range(m):
            a = (low << h | low >> (m - h)) & mask
            b = (high << h | high >> (m - h)) & mask
            rows.append(a | (b << m))
    return rows


def select(k, m, rings):
    n = m * rings
    path = Path(f"p{k}_{m}_{rings}.txt")
    with (
        Solver(name="cadical195", bootstrap_with=list(constraints(m, rings))) as solver,
        path.open("x") as out,
    ):
        while solver.solve():
            model = solver.get_model()
            vertices = independent((1 << n) - 1, k, complement(model, m, n))
            if vertices is None:
                raise RuntimeError(f"Possible counterexample: {model}")
            print(*vertices, file=out)
            solver.add_clause(hit(m, vertices))


if __name__ == "__main__":
    select(*map(int, sys.argv[1:]))

"""Exact small-field checks of simultaneous prescribed-point reduction.

Uses exhaustive subspace enumeration and independent dual tangent equations.
These are controls of the linear algebra, not proofs of generic degree.
Run with python checks/maximal.py.
"""

from functools import lru_cache
from itertools import combinations, product
from random import Random


def unit(n, j):
    return tuple(int(i == j) for i in range(n))


def basis(p, vectors):
    rows = {}
    for x in vectors:
        for i in sorted(rows):
            x = tuple((a - x[i]*b) % p for a, b in zip(x, rows[i], strict=True))
        if any(x):
            i = next(j for j, a in enumerate(x) if a)
            rows[i] = tuple(a * pow(x[i], -1, p) % p for a in x)
    return tuple(rows.values())


def span(p, rows):
    return frozenset(tuple(sum(a*b for a, b in zip(coeff, col, strict=True)) % p
                           for col in zip(*rows, strict=True))
                     for coeff in product(range(p), repeat=len(rows)))


@lru_cache(maxsize=None)
def grass(p, n, k):
    out = set()
    # Enumerate all reduced row echelon matrices with the chosen pivots.
    for pivots in combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(pivots[i]+1, n)
                if j not in pivots]
        for vals in product(range(p), repeat=len(free)):
            rows = [list(unit(n, i)) for i in pivots]
            for (i, j), v in zip(free, vals, strict=True):
                rows[i][j] = v
            out.add(span(p, rows))
    top = bottom = 1
    for i in range(k):
        top *= p**n - p**i
        bottom *= p**k - p**i
    assert len(out)*bottom == top
    return tuple(out)


def solutions(p, n, k, inputs):
    return {h for h in grass(p, n, k) if all(len(h & x) > 1 for x in inputs)}


def tangent(p, n, h, inputs):
    # At each incidence impose λ(Tx) = c for x in H ∩ P, λ killing H+P.
    # Rank deficiency is the obstruction to arbitrary independent velocities.
    rows = []
    dimensions = []
    for inp in inputs:
        meet = basis(p, h & inp)
        dimensions.append(len(meet))
        join = basis(p, h | inp)
        ann = basis(p, (v for v in product(range(p), repeat=n)
                        if all(sum(a*b for a, b in zip(v, x, strict=True)) % p == 0
                               for x in join)))
        assert len(ann) + len(join) == n
        rows.extend(tuple(a*b % p for a in x for b in v)
                    for x in meet for v in ann)
    return len(rows) - len(basis(p, rows)), dimensions


def check(p, r, rng, reps):
    n = 4 + r
    axes = tuple(span(p, [unit(n, 4+i)]) for i in range(r))
    e, f, g, h = [unit(4, i) for i in range(4)]
    first = (e, f)
    second = (g, h)
    third = ((1, 0, 1, 0), (0, 1, 0, 1))
    fourth = (e, (0, 1, 0, 1))
    cases = [(first, second, third, fourth), (first,)*4]
    cases.extend(tuple(basis(p, rng.choice(grass(p, 4, 2))) for _ in range(4))
                 for _ in range(reps))
    counts = [0, 0]
    for c, rows in enumerate(cases):
        old = tuple(span(p, x) for x in rows)
        # Lift planes independently, without choosing a common complement.
        new = tuple(span(p, tuple(v + tuple(rng.randrange(p) for _ in range(r))
                                  for v in x)) for x in rows) + axes
        down = solutions(p, 4, 2, old)
        up = solutions(p, n, 2+r, new)
        assert len(up) == len(down)
        if c == 0:
            assert len(down) == 2
        for plane in up:
            projected = frozenset(v[:4] for v in plane)
            assert projected in down
            assert plane == frozenset(v + u for v in projected
                                      for u in product(range(p), repeat=r))
            deficit, dims = tangent(p, n, plane, new)
            other, residual_dims = tangent(p, 4, projected, old)
            assert deficit == other and dims == residual_dims + [1]*r
            if c == 0:
                assert deficit == 0
            if deficit == 0:
                chosen = [next(x for x in plane & line if any(x)) for line in new]
                assert len(basis(p, chosen)) == 2+r
            counts[bool(deficit)] += 1
    # Violating kernel avoidance destroys the correspondence.
    bad = span(p, [unit(n, 4), unit(n, 0)])
    lift = span(p, [unit(n, i) for i in range(2, n)])
    assert len(lift & bad) > 1
    assert len({x[:4] for x in lift} & {x[:4] for x in bad}) == 1
    assert all(counts)
    return counts


if __name__ == "__main__":
    rng = Random(870119)
    for field, points, trials in [(2, 1, 25), (2, 2, 25), (3, 1, 10)]:
        good, bad = check(field, points, rng, trials)
        print(f"F_{field}, {points} fixed points: {good} regular, {bad} singular "
              "solution comparisons passed")

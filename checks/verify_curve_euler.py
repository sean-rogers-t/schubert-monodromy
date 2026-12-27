"""Check Schubert curves by Koszul pushforward in K theory against LR.

Run from the repository root with python -B -m checks.verify_curve_euler.
See docs/CurveEuler.md for the fixed-point formula.
"""
from collections import Counter, defaultdict
from itertools import (
    combinations,
    combinations_with_replacement,
    groupby,
    product,
    permutations,
)
from math import prod, lcm
from functools import cache
from checks.schubert_profiles import degree
from checks.verify_census import integer_partitions


@cache
def choices(k, n):
    return list(combinations(range(1, n + 1), k))


def curves(k, m):
    shapes = defaultdict(list)
    for piv in choices(k, k + m):
        lam = tuple(m + j - a for j, a in enumerate(piv, 1))
        shapes[sum(lam)].append(lam)
    for areas in integer_partitions(k * m - 1, k * m):
        for ps in product(
            *(
                combinations_with_replacement(shapes[a], len(list(g)))
                for a, g in groupby(areas)
            )
        ):
            yield sum(ps, ())


@cache
def orddeg(k, m, ps):
    return degree(k, m, ps)


@cache
def base(k, n):
    subsets = choices(k, n)
    means = [k * sum(a for a in range(1, n + 1) if a not in xs) for xs in subsets]
    denoms = [
        prod(v - u for u in xs for v in range(1, n + 1) if v not in xs)
        for xs in subsets
    ]
    common = lcm(*denoms)
    return common, list(zip(means, [common // d for d in denoms]))


@cache
def arm(k, n, lam):
    out = []
    for xs in choices(k, n):
        c = prod(v - u for u, v in combinations(xs, 2))
        u, v = 0, 0
        for b in permutations(xs):
            h = prod((-a) ** (k - j + l) for j, (a, l) in enumerate(zip(b, lam), 1))
            h *= (-1) ** sum(x > y for x, y in combinations(b, 2))
            u += h
            v += h * sum(j * a for j, a in enumerate(b))
        assert u % c == v % c == 0
        out.append((u // c, v // c))
    return out


def euler(k, m, ps):
    common, bb = base(k, k + m)
    terms = [arm(k, k + m, p) for p in ps]
    chi = 0
    for (h, w), *arms in zip(bb, *terms):
        a, b = w, h * w
        for u, v in arms:
            b, a = b * u + a * v, a * u
        chi += b
    assert chi % common == 0
    return chi // common


def check(k, m, ps, detail=False):
    ps = ps + ((0,) * k,)
    ds = []
    for i, p in enumerate(ps):
        row = []
        for j, x in enumerate(p):
            if x < (p[j - 1] if j else m):
                new = ps[:i] + (p[:j] + (x + 1,) + p[j + 1 :],) + ps[i + 1 :]
                row.append(orddeg(k, m, tuple(sorted(q for q in new if any(q)))))
            else:
                row.append(0)
        ds.append(row)
    N = sum(ds[-1])
    assert all(sum(row) == N for row in ds)
    R = (
        sum((p[j] + j) * x for p, row in zip(ps, ds) for j, x in enumerate(row))
        - (k + m) * N
    )
    chi = euler(k, m, ps[:-1])
    assert -2 * chi == R, (k, m, ps, chi, R)
    assert chi == k * N - sum(j * x for row in ds for j, x in enumerate(row))
    assert chi == m * N - sum(
        p[j] * x for p, row in zip(ps, ds) for j, x in enumerate(row)
    )
    if detail:
        print(k, m, ps[:-1], N, chi, ds[:-1], flush=True)
    if not N:
        assert chi == 0
        return
    vals = [x for row in ds for x in row if x]
    assert min(vals) >= chi
    if min(vals) == 1:
        assert chi == 1
    return N, chi, vals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for k, m in [(1, 5), (2, 5), (3, 4), (4, 4), (4, 5)]:
        hist = Counter()
        ex = None
        for ps in curves(k, m):
            hist["cases"] += 1
            t = check(k, m, ps)
            if not t:
                continue
            hist["nonempty"] += 1
            N, chi, vals = t
            if chi > 1:
                hist["necessarily disconnected"] += 1
                if ex is None:
                    ex = ps
            if chi <= 0:
                hist["nonpositive chi"] += 1
        print(k, m, hist, flush=True)
        if ex:
            check(k, m, ex, True)

"""Integer arithmetic audit of AlternantIntegral and PresentationSpan.

Run with python checks/alternant.py. The left side is computed by
multiplying the linear factors X_i − X_j, with no determinant reduction.
The right side counts strips by adding boxes in distinct columns.
A separate audit exercises the actual involution on non-interlacing
increments, including fixed terms and repeated faults. Finite checks
are diagnostics and play no role in the Lean derivation.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


def plus(x, y):
    return tuple(i + j for i, j in zip(x, y, strict=True))


def multiply(a, b, bound=None):
    out = Counter()
    for x, c in a.items():
        for y, d in b.items():
            z = plus(x, y)
            if bound is None or all(i <= j for i, j in zip(z, bound, strict=True)):
                out[z] += c*d
    return {z: c for z, c in out.items() if c}


@cache
def vandermonde(k):
    p = {(0,)*k: 1}
    e = [tuple(int(i == j) for j in range(k)) for i in range(k)]
    for i, j in combinations(range(k), 2):
        p = multiply(p, {e[i]: 1, e[j]: -1})
    return p


@cache
def complete(k, t):
    return {tuple(v.count(i) for i in range(k)): 1
            for v in combinations_with_replacement(range(k), t)}


@cache
def weighted(x):
    return plus(x, tuple(reversed(range(len(x)))))


@cache
def alternating(b):
    p = Counter()
    for s in permutations(range(len(b))):
        sign = (-1)**sum(i > j for i, j in combinations(s, 2))
        p[tuple(b[i] for i in s)] += sign
    return {x: c for x, c in p.items() if c}


def partner(x, d):
    bad = [j for j in range(1, len(x)) if x[j-1] < x[j]+d[j]]
    if not bad:
        return None
    j = max(bad)
    new = list(weighted(plus(x, d)))
    new[j-1], new[j] = new[j], new[j-1]
    return tuple(p-q for p, q in zip(new, weighted(x), strict=True))


def audit_cancellation():
    cases = faults = fixed = 0
    for k in range(5):
        assert vandermonde(k) == alternating(weighted((0,)*k))
        for x in combinations_with_replacement(range(4), k):
            x = x[::-1]
            for t in range(5):
                cases += 1
                raw = multiply(alternating(weighted(x)), complete(k, t))
                out = Counter()
                for d in complete(k, t):
                    y = plus(x, d)
                    q = alternating(weighted(y))
                    p = partner(x, d)
                    if p is None:
                        assert y == tuple(sorted(y, reverse=True))
                        out.update(q)
                        continue
                    faults += 1
                    fixed += p == d
                    assert p in complete(k, t) and partner(x, p) == d
                    opposite = alternating(weighted(plus(x, p)))
                    assert q == {z: -c for z, c in opposite.items()}
                assert raw == {z: c for z, c in out.items() if c}
    print(f"Checked {cases} Pieri expansions, {faults} bad increments, {fixed} fixed terms.")


def coefficient(k, m, a):
    b = weighted((m,)*k)
    p = vandermonde(k)
    for t in a:
        p = multiply(p, complete(k, t), b)
    return p.get(b, 0)


def columns(k, m, a):
    p = Counter({(0,)*m: 1})
    for t in a:
        q = Counter()
        for subset in combinations(range(m), t):
            for x, c in p.items():
                y = tuple(h + (i in subset) for i, h in enumerate(x))
                if max(y, default=0) <= k and y == tuple(sorted(y, reverse=True)):
                    q[y] += c
        p = q
    return p[(k,)*m]


def audit_degree():
    profiles = positive = 0
    for k, m in product(range(4), repeat=2):
        for s in range(5):
            for a in product(range(m+2), repeat=s):
                profiles += 1
                degree = coefficient(k, m, a)
                assert degree == columns(k, m, a), (k, m, a, degree)
                positive += int(degree > 0)
    for k, m, expected in [(2, 4, 14), (3, 3, 42), (4, 3, 462)]:
        a = (1,)*(k*m)
        assert coefficient(k, m, a) == columns(k, m, a) == expected
        profiles += 1
        positive += 1
    print(f"Checked {profiles} ordered profiles, {positive} positive degrees.")


@cache
def jacobi_trudi(x):
    """Use the unshifted row-length determinant, entry h_(x_i - i + j)."""
    k = len(x)
    out = Counter()
    for s in permutations(range(k)):
        sign = (-1)**sum(i > j for i, j in combinations(s, 2))
        term = {(0,)*k: sign}
        for i, j in enumerate(s):
            r = x[i] - i + j
            if r < 0:
                break
            term = multiply(term, complete(k, r))
        else:
            out.update(term)
    return {v: c for v, c in out.items() if c}


def audit_pairing():
    cases = 0
    for k, m in product(range(1, 4), range(4)):
        target = weighted((m,)*k)
        shapes = [x[::-1] for x in combinations_with_replacement(range(m+1), k)]
        for x in shapes:
            numerator = multiply(vandermonde(k), jacobi_trudi(x))
            assert numerator == alternating(weighted(x))
            for y in shapes:
                value = multiply(numerator, jacobi_trudi(y), target).get(target, 0)
                assert value == int(all(u+v == m for u, v in zip(x, reversed(y))))
                cases += 1
    print(f"Checked {cases} Jacobi-Trudi products against rectangle duality.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    audit_cancellation()
    audit_degree()
    audit_pairing()

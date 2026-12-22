"""Exact, finite audit for the tropical Pieri argument.

Run with python checks/staircase.py. Compare brute-force antidiagonal
avoidance against horizontal strip chains, then verify the boundary
Jacobian and rank-one lifts over the rational numbers. No algebraic
geometry or analytic conclusion follows from these finite tests.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod

from mixed_fold import rank


def anti(k, cols):
    """A forbidden minor, specified by its columns and descending rows."""
    for indices in combinations(range(len(cols)), k + 1):
        rows = []
        for i in indices:
            allowed = [r for r in cols[i] if not rows or r < rows[-1]]
            if not allowed:
                break
            rows.append(max(allowed))
        else:
            return indices, rows
    return None


def antidiagonal_supports(k, m, a):
    available = [list(combinations(range(k + m), k + t)) for t in a]

    def visit(cols):
        if len(cols) == len(a):
            yield tuple(map(frozenset, cols))
            return
        for col in available[len(cols)]:
            new = cols + [col]
            if not anti(k, new):
                yield from visit(new)

    yield from visit([])


def strips(k, m, a):
    """Direct enumeration with column heights, prior to conjugation."""
    def visit(heights, hist):
        if len(hist) == len(a) + 1:
            assert heights == [k] * m
            yield hist
            return
        for js in combinations(range(m), a[len(hist) - 1]):
            v = [z + (j in js) for j, z in enumerate(heights)]
            if v == sorted(v, reverse=True) and max(v) <= k:
                yield from visit(v, hist + [v])

    yield from visit([0] * m, [[0] * m])


def tracks(k, hist):
    return [[k - 1 - j + sum(z > j for z in step) for step in hist] for j in range(k)]


def mask(track):
    return tuple(frozenset(r for row in track for r in range(row[i], row[i+1] + 1))
                 for i in range(len(track[0]) - 1))


def boundary(k, m, cols):
    """For each empty cell verify the rescaled minor has exactly this initial term."""
    checks = 0
    for i, col in enumerate(cols):
        for r in set(range(k + m)) - col:
            more = list(cols)
            more[i] = col | {r}
            cols1, rows1 = anti(k, more)
            assert [(l, j) for l, j in zip(cols1, rows1) if j not in cols[l]] == [(i, r)]
            costs = [sum(l*j for l, j in zip(cols1, p)) for p in permutations(rows1)]
            assert all(costs[0] < e for e in costs[1:])
            checks += 1
    assert checks == m * (len(cols) - k)
    return checks


def lift(k, m, track, cols):
    n, s = k + m, len(cols)
    data = [[Fraction((1 + (i+3) * (r+5)) * (-1)**r, i + r + 2)
             for r in range(n)] for i in range(s)]
    t = Fraction(-3, 2)
    matrix = [[Fraction(0) for _ in range(n)] for _ in range(s)]
    hits = [[0] * n for _ in range(s)]
    for row in track:
        u = [max(row[0]-r, 0) + sum(max(r-x, 0) for x in row[1:]) for r in range(n)]
        v = [sum(row[1:i+1]) for i in range(s)]
        cg = [Fraction(1)]
        for i in range(1, s):
            r = row[i]
            cg.append(cg[-1] * data[i][r] / data[i-1][r])
        rg = [Fraction(0)] * n
        for i in reversed(range(s)):
            for r in range(row[i], row[i+1]+1):
                rg[r] = data[i][r] / cg[i]
        for i in range(s):
            for r in range(n):
                e = u[r] + v[i] - i*r
                assert e >= 0 and ((e == 0) == (row[i] <= r <= row[i+1]))
                if e == 0:
                    assert rg[r] * cg[i] == data[i][r]
                    hits[i][r] += 1
                matrix[i][r] += t**e * rg[r] * cg[i]
    for i, row in enumerate(matrix):
        for r, v in enumerate(row):
            assert hits[i][r] == int(r in cols[i])
            row[r] = t**(i*r) * v
        d = prod(v.denominator for v in row)
        matrix[i] = [int(d*v) for v in row]
    assert rank(matrix) <= k



def jet_lift(k, m, track, cols, d=3):
    """Solve the slice and all rescaled minors independently through order d.

    Use n_i=k+a_i Vandermonde moments per column with prescribed values
    (1,0,...,0). First solve by the rank-one parametrization and then
    verify every rescaled minor by Leibniz expansion, including the minors
    not chosen in the square implicit-function system.
    """
    n, s = k + m, len(cols)
    nodes = [[Fraction(r + 2 + i*n) for r in range(n)] for i in range(s)]

    def poly(v=0):
        return [Fraction(v)] + [Fraction(0)] * d

    def mul(x, y):
        p = poly()
        for j, v in enumerate(x):
            if v:
                for l, w in enumerate(y[:d-j+1]):
                    if w:
                        p[j+l] += v * w
        return p

    def add_to(x, y, shift=0, sign=1):
        for j in range(d+1-shift):
            x[j+shift] += sign * y[j]

    def inv(x):
        u = poly(1/x[0])
        for j in range(1, d+1):
            u[j] = -mul(u, x)[j] / x[0]
        return u

    def deform(Y):
        out = [[poly() for r in range(n)] for i in range(s)]
        for row in track:
            C, R = [poly(1)], [poly() for r in range(n)]
            for i in range(1, s):
                r = row[i]
                C.append(mul(C[-1], mul(Y[i][r], inv(Y[i-1][r]))))
            for i in range(s):
                for r in range(row[i], row[i+1]+1):
                    R[r] = mul(Y[i][r], inv(C[i]))
            for i in range(s):
                for r in range(row[0], row[-1]+1):
                    # The equivalent sum of absolute slacks, rather than
                    # the difference of potentials in the formal proof.
                    e = sum(max(x-r, 0) for x in row[1:i+1])
                    e += sum(max(r-x, 0) for x in row[i+1:])
                    if e <= d:
                        add_to(out[i][r], mul(C[i], R[r]), e)
        return out

    def basis(i, j, x):
        return prod((x - nodes[i][p]) / (nodes[i][j] - nodes[i][p])
                    for p in cols[i] if p != j)

    Y = [[poly(basis(i, r, 0)) if r in cols[i] else poly()
          for r in range(n)] for i in range(s)]
    for j in range(1, d+1):
        X = deform(Y)
        for i in range(s):
            for r in cols[i]:
                Y[i][r][j] -= sum(basis(i, r, nodes[i][p]) * X[i][p][j] for p in range(n))
    X = deform(Y)
    for i, col in enumerate(cols):
        for l in range(len(col)):
            for j in range(d+1):
                value = sum(x[j] * u**l for x, u in zip(X[i], nodes[i], strict=True))
                assert value == int(j == l == 0)
    cnt = 0
    for ix in combinations(range(s), k+1):
        for rows in combinations(reversed(range(n)), k+1):
            least = sum(i*r for i, r in zip(ix, rows))
            acc = poly()
            for p in permutations(rows):
                e = sum(i*r for i, r in zip(ix, p)) - least
                assert e >= 0 and ((e == 0) == (p == rows))
                if e > d:
                    continue
                sign = (-1)**sum(u < v for u, v in combinations(p, 2))
                term = poly(1)
                for i, r in zip(ix, p):
                    term = mul(term, X[i][r])
                add_to(acc, term, e, sign)
            assert not any(acc)
            cnt += 1
    return cnt

def audit():
    profiles = cells = minors = jets = 0
    for k, m, s in [(1, 3, 4), (2, 2, 4), (2, 3, 4), (3, 2, 5), (4, 1, 6)]:
        for a in product(range(m+1), repeat=s):
            if sum(a) != k*m:
                continue
            profiles += 1
            supports = set(antidiagonal_supports(k, m, a))
            for path in strips(k, m, a):
                track = tracks(k, path)
                cols = mask(track)
                supports.remove(cols)
                cells += 1
                minors += boundary(k, m, cols)
                lift(k, m, track, cols)
                jets += jet_lift(k, m, track, cols)
            assert not supports
    for k, m, a in [(2, 3, (1,)*6), (3, 3, (2, 1, 2, 2, 2))]:
        profiles += 1
        supports = set(antidiagonal_supports(k, m, a))
        if k == 2:
            assert len(supports) == 5
        for path in strips(k, m, a):
            track = tracks(k, path)
            cols = mask(track)
            supports.remove(cols)
            cells += 1
            minors += boundary(k, m, cols)
            lift(k, m, track, cols)
            jets += jet_lift(k, m, track, cols)
        assert not supports
    print(f"Verified {jets} rescaled minors through degree three in rational power series")
    print(f"Checked {profiles} sizes, {cells} supports, {minors} boundary minors and {cells} lifts")


if __name__ == "__main__":
    audit()

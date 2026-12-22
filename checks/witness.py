"""Exact tests of the marked incidence witness, its chord and its lifts.

No Lean imports are used. Coordinates here are graph entries in row-major
order followed by marks in block order. Matrix columns are indexed by
these coordinates. Reduction is modulo powers of a prime, including
mixed characteristic thickenings with no coefficient field.
"""

from itertools import product
from math import gcd
from random import Random


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def mul(M, x):
    return tuple(dot(row, x) for row in M)


def sub(u, v):
    assert len(u) == len(v)
    return tuple(x-y for x, y in zip(u, v))


def mod(u, n):
    return tuple(x % n for x in u)


def basis(d, j):
    return tuple(int(i == j) for i in range(d))


def solve(M, y, p):
    """Eliminate in Z/(p^j), checking invertibility one pivot at a time."""
    n = len(M)
    assert len(y) == n and all(len(row) == n for row in M)
    A = [list(row) + [v] for row, v in zip(M, y)]
    for i in range(n):
        j = next(j for j in range(i, n) if gcd(A[j][i], p) == 1)
        A[i], A[j] = A[j], A[i]
        inv = pow(A[i][i], -1, p)
        A[i] = [t*inv % p for t in A[i]]
        for j in range(n):
            if j != i:
                A[j] = [(x-A[j][i]*r) % p for x, r in zip(A[j], A[i])]
    x = tuple(row[n] for row in A)
    assert mod(mul(M, x), p) == mod(y, p)
    return x


def audit(k, m, weights, p, length, seed, brute=False):
    rng = Random(seed)
    assert sum(weights) == k*m and all(0 <= a <= m for a in weights)
    assert len(weights) <= p
    n = len(weights)*m
    start = k*m
    data = []
    for i, a in enumerate(weights):
        active = {(sum(weights[:i])+j) % m for j in range(a)}
        assert len(active) == a
        rest = sorted(set(range(m))-active)
        mark = tuple(i**j for j in range(k))
        tail = tuple(tuple(int(b == r) for r in rest) for b in range(m))
        G = tuple(tuple(rng.randrange(p**length) for _ in rest) for _ in range(k))
        # The solution over the residue field is (X,l)=(0,0). Choose
        # arbitrary deformations of every input column in its congruence class.
        def perturb(t):
            return t + p*rng.randrange(p**(length-1))
        V = tuple(perturb(t) for t in mark)
        D = tuple(tuple(perturb(t) for t in row) for row in tail)
        Y = tuple(perturb(0) for _ in range(m))
        data.append((start, len(rest), V, Y, G, D))
        start += len(rest)
    assert start == n

    def graph(x):
        return tuple(x[b*k:(b+1)*k] for b in range(m))

    def residual(x):
        # Directly compare the combination (1, -l) of input columns
        # with its required graph value. No polynomial expansion is used.
        out = []
        for j, d, V, Y, G, D in data:
            l = x[j:j+d]
            top = sub(V, mul(G, l))
            bottom = sub(Y, mul(D, l))
            out.extend(sub(mul(graph(x), top), bottom))
        return tuple(out)

    def chord(x, y):
        M = []
        for j, d, V, _, G, D in data:
            v = sub(V, mul(G, x[j:j+d]))
            for b, row in enumerate(graph(y)):
                eq = [0]*n
                eq[b*k:(b+1)*k] = v
                eq[j:j+d] = sub(D[b], mul(tuple(zip(*G)), row))
                M.append(tuple(eq))
        return tuple(M)

    zero = (0,)*n
    assert mod(residual(zero), p) == zero
    wrong = 0
    for _ in range(12):
        x, y = [tuple(rng.randrange(-9, 10) for _ in range(n)) for _ in range(2)]
        delta = sub(residual(x), residual(y))
        assert mul(chord(x, y), sub(x, y)) == delta
        wrong += mul(chord(x, x), sub(x, y)) != delta
        for j in range(n):
            step = tuple(t+e for t, e in zip(x, basis(n, j)))
            assert sub(residual(step), residual(x)) == mul(chord(x, x), basis(n, j))
    if any(a < m for a in weights):
        assert wrong
    M = chord(zero, zero)
    for j in range(n):
        solve(M, basis(n, j), p)
    x = zero
    for h in range(2, length+1):
        N = p**h
        y = mod(sub(x, solve(chord(x, x), residual(x), N)), N)
        assert mod(y, N//p) == x and mod(residual(y), N) == zero
        if brute:
            candidates = [tuple(t+(N//p)*d for t, d in zip(x, delta))
                          for delta in product(range(p), repeat=n)]
            assert [z for z in candidates if mod(residual(z), N) == zero] == [y]
        x = y
    count = f"{(length-1)*p**n} candidates enumerated" if brute else "lift checked by substitution"
    print(f"k={k}, m={m}, a={weights}, Z/{p}^{length}: {n} pivots,"
          f" {wrong}/12 chords detect a same-endpoint error, {count}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    audit(1, 1, (1,), 2, 7, 119, True)
    audit(1, 2, (1, 1), 2, 7, 322, True)
    audit(2, 2, (2, 2), 2, 5, 103, True)
    audit(2, 2, (1, 1, 2), 3, 4, 91, True)
    audit(2, 2, (1, 1, 1, 1), 5, 6, 51)
    audit(2, 3, (1, 2, 3), 5, 4, 113)
    audit(3, 3, (0, 1, 2, 3, 3), 5, 5, 211)

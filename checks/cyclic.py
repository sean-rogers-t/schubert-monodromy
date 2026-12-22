"""Exact, independent check of the balanced moving-frame witness.

The polynomial evaluated here is the full map in Schubert/FrameMap.lean.
Infer its Jacobian by unit displacements, without block elimination or
a determinant formula. Compare the answer to the product predicted by
Vandermonde interpolation. All arithmetic is over the integers.
"""

from itertools import combinations
from math import prod


def ordered_parts(total, cap):
    if not total:
        yield ()
    for a in range(1, min(total, cap) + 1):
        for tail in ordered_parts(total - a, cap):
            yield (a,) + tail


def determinant(matrix):
    """Fraction-free elimination with pivoting."""
    n = len(matrix)
    a = [row.copy() for row in matrix]
    sign = prev = 1
    for col in range(n - 1):
        if not a[col][col]:
            piv = next((i for i in range(col + 1, n) if a[i][col]), None)
            if piv is None:
                return 0
            sign = -sign
            a[col], a[piv] = a[piv], a[col]
        p = a[col][col]
        for i in range(col + 1, n):
            r = a[i][col]
            if not r and prev == p:
                continue
            for j in range(col + 1, n):
                a[i][j], rem = divmod(p * a[i][j] - r * a[col][j], prev)
                assert rem == 0
        prev = p
    return sign * a[-1][-1]


def forget(k, m, d, x):
    """Flattened coordinates X, ell, v, G, B. Matrices are row-major."""
    data = iter(x)

    def take(n):
        return [next(data) for _ in range(n)]

    X = [take(k) for _ in range(m)]
    ell = [take(h) for h in d]
    v = [take(k) for _ in d]
    G = [[take(h) for _ in range(k)] for h in d]
    B = [[take(h) for _ in range(m)] for h in d]
    assert list(data) == []

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    out = []
    for t, w, g, b in zip(ell, v, G, B, strict=True):
        w0 = [val + dot(row, t) for val, row in zip(w, g, strict=True)]
        out += [dot(xr, w0) + dot(br, t) for xr, br in zip(X, b, strict=True)]
        out += w0
        for row in g:
            out += row
        for xr, br in zip(X, b, strict=True):
            out += [val + dot(xr, col) for val, col in zip(br, zip(*g), strict=True)]
    return out


def check(k, m, parts, *, repeat=False, restart=False):
    labels = list(range(m)) * k
    blocks = []
    for size in parts:
        cols, labels = labels[:size], labels[size:]
        blocks.append(list(range(size)) if restart else cols)
    assert not labels
    d = [m - a for a in parts]
    t = [0 if repeat else i for i in range(len(d))]
    x = [0] * (k * m + sum(d))
    x += [u ** j for u in t for j in range(k)]
    x += [0] * (k * sum(d))
    for cols in blocks:
        x += [int(r == c) for r in range(m) for c in range(m) if c not in cols]

    y = forget(k, m, d, x)
    assert len(y) == len(x)
    jac = []
    for j in range(len(x)):
        x[j] += 1
        z = forget(k, m, d, x)
        x[j] -= 1
        # Every variable separately has degree at most one, so this is
        # the exact differential in direction j. Store columns as rows.
        jac.append([p - q for p, q in zip(z, y, strict=True)])
    det = determinant(jac)
    if restart or repeat:
        assert det == 0
        return
    expected = 1
    for b in range(m):
        roots = [u for u, cols in zip(t, blocks, strict=True) if b in cols]
        assert len(roots) == k
        expected *= prod(v - u for u, v in combinations(roots, 2))
    assert abs(det) == expected > 0
    return len(x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    orders = []
    for k in range(1, 5):
        for m in range(1, 5):
            if k * m <= 9:
                for parts in ordered_parts(k * m, m):
                    orders.append(check(k, m, parts))
    for parts in [(4, 4, 4), (1, 4, 2, 3, 2), (3, 4, 3, 1, 1)]:
        orders.append(check(3, 4, parts))
    check(2, 3, (1, 2, 2, 1), repeat=True)
    check(2, 3, (1, 2, 2, 1), restart=True)
    print(f"Cyclic witnesses: {len(orders)} exact full Jacobians, orders {min(orders)} to {max(orders)}.")
    print("All absolute determinants agree with Vandermonde products.")
    print("Repeated marks and restarting colors at each block both give singular controls.")


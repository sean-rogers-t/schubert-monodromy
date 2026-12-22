"""Exact audit of the mixed-color fold. Run as python checks/mixed_fold.py.

Construct the two covectors directly from monic polynomials. At a mixed
mark take A v itself as the new tail column in place of the old donor.
This gives integral matrices, without the shear's choice of normalization.
Check the reduced system by integer elimination and the full non-linear
frame map by evaluating it along the proposed tangent direction.
"""

from itertools import combinations
from math import gcd

from cyclic import forget


def rank(rows):
    """Rank over Q by integer row operations."""
    pivots = {}
    for row in rows:
        while any(row):
            j = next(t for t, x in enumerate(row) if x)
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            row = [p[j] * a - row[j] * b for a, b in zip(row, p, strict=True)]
            if (g := gcd(*row)) > 1:
                row = [a // g for a in row]
    return len(pivots)


def partitions(total, bound):
    if total == 0:
        yield ()
    for t in range(1, min(total, bound) + 1):
        for rest in partitions(total - t, t):
            yield (t,) + rest


def monic(roots):
    u = [1]
    for t in roots:
        u = [a - t * b for a, b in zip([0] + u, u + [0], strict=True)]
    return u


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def flat(rows):
    return [x for row in rows for x in row]


def check(k, m, sizes, full):
    d = [m - t for t in sizes]
    blocks = []
    for t in sizes:
        base = sum(map(len, blocks))
        blocks.append({(base + r) % m for r in range(t)})
    R = [{s for s, cols in enumerate(blocks) if b in cols} for b in range(m)]
    p, q = next((r, t) for r, t in combinations(range(m), 2) if len(R[r] - R[t]) >= 2)
    i, j = min(R[p] - R[q]), min(R[q] - R[p])
    I, J = R[p] - {i}, R[q] - {j}
    v = [[s ** r for r in range(k)] for s in range(len(d))]
    A = [[0] * k for _ in range(m)]
    A[p], A[q] = monic(I), monic(J)
    h = v[min(I - J)]
    assert dot(A[p], h) == 0 and dot(A[q], h) != 0

    B, C, mu, rhs, M = [], [], [], [], []
    for s, cols in enumerate(blocks):
        donor = {i: q, j: p}.get(s)
        missing = [r for r in range(m) if r not in cols]
        u = [dot(row, v[s]) for row in A]
        if donor is not None:
            assert u[p] * u[q] != 0 and donor in missing
        b = [[u[r] if c == donor else int(r == c) for c in missing] for r in range(m)]
        z = [-u[c] if donor is None else -int(c == donor) for c in missing]
        g = [[-x if s == i and c == donor else 0 for c in missing] for x in h]
        assert rank(b) == d[s]
        assert [dot(row, z) for row in g] == (h if s == i else [0] * k)
        B.extend(flat(b))
        C.extend(flat(g))
        mu.extend(z)
        for r in range(m):
            rhs.append(dot(A[r], h) if s == i else 0)
            left = [0] * (k * r) + v[s] + [0] * (k * (m - 1 - r))
            M.append(left + [0] * sum(d[:s]) + b[r] + [0] * sum(d[s+1:]))

    n = len(M)
    kernel = flat(A) + mu
    assert n == len(kernel) and any(kernel)
    assert all(dot(row, kernel) == 0 for row in M)
    assert rank(M) == n - 1
    assert rank(M[:m*i+p] + M[m*i+p+1:]) == n - 1
    assert rank([row + [val] for row, val in zip(M, rhs, strict=True)]) == n

    if full:
        # Compare directly to the full equations, including the quadratic
        # term, by evaluating every input variable separately and the line.
        x = [0] * n + flat(v) + C + B
        dv, db, quad = [], [], []
        for s, t in enumerate(d):
            dv.extend([-e for e in h] if s == i else [0] * k)
            g = C[k*sum(d[:s]):k*sum(d[:s+1])]
            db.extend(-dot(row, g[c::t]) for row in A for c in range(t))
            quad.extend([-e for e in rhs[m*s:m*(s+1)]] + [0] * (k + (k + m)*t))
        dx = kernel + dv + [0] * len(C) + db
        y = forget(k, m, d, x)
        assert len(x) == len(dx) == len(y) == len(quad)
        for t in (-1, 1, 2):
            z = forget(k, m, d, [a + t * b for a, b in zip(x, dx, strict=True)])
            assert z == [a + t*t * b for a, b in zip(y, quad, strict=True)]
        jac = []
        for c in range(len(x)):
            x[c] += 1
            z = forget(k, m, d, x)
            x[c] -= 1
            jac.append([a - b for a, b in zip(z, y, strict=True)])
        assert rank(jac) == len(x) - 1
        assert rank(jac + [quad]) == len(x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    tested = full = 0
    for k in range(2, 6):
        for m in range(2, 5):
            for sizes in partitions(k * m, m):
                if len(sizes) <= k + 1 or sizes.count(m) >= k - 1:
                    continue
                both = k * m <= 8
                check(k, m, sizes, both)
                tested += 1
                full += int(both)
    print(f"Mixed folds: {tested} reduced and {full} full exact Jacobians.")
    print("All kernels are lines and all second-order vectors escape the image.")


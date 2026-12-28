"""Compare the three rank searches in one LR reduction to direct enumeration.

Run from the project root with python -B checks/verify_lr_profiles.py.
Only the Python standard library is needed. No files are read or written.

The numerical feasibility criterion is shared by both sides. The reference
enumerates pivot positions and full products. The DP uses caps, row formulas,
binary products and one of two tie policies. Both use an alternant oracle for
Schur multiplication. This checks the recurrence and its pruning, independently
of Lean execution and of the proof that the criterion models geometry.

Arm tuples have coordinates 0 through n followed by a separate central entry.
M, L and H designate the nearest meeting, lower cut and upper cut.
"""
from collections import Counter, defaultdict
from math import comb
from itertools import combinations, combinations_with_replacement as combos, product, permutations
from functools import cache

stats = Counter()


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


@cache
def schur(x):
    """Weights and multiplicities from one interlacing step per variable."""
    if not x:
        return {(): 1}
    s = Counter()
    for y in product(*(range(b, a + 1) for a, b in zip(x, x[1:]))):
        for w, c in schur(y).items():
            s[w + (sum(x) - sum(y),)] += c
    return s


@cache
def alt(h, m, xs):
    """Multiply the first alternant by all remaining Schur polynomials.

    Since exponents only grow, a monomial reaching h+m cannot contribute
    to any desired dominant exponent lambda+delta in this rectangle.
    """
    if sum(map(sum, xs)) > h * m:
        return {}
    delta = tuple(range(h - 1, -1, -1))
    poly = {
        p: (-1) ** sum(a < b for i, a in enumerate(p) for b in p[i + 1 :])
        for p in permutations(add(xs[0], delta))
    }
    for x in xs[1:]:
        q = Counter()
        for a, c in poly.items():
            for b, d in schur(x).items():
                z = add(a, b)
                if not z or max(z) < h + m:
                    q[z] += c * d
        poly = {a: c for a, c in q.items() if c}
    out = {sub(a, delta): c for a, c in poly.items() if all(b > d for b, d in zip(a, a[1:]))}
    assert all(c > 0 for c in out.values())
    return out


def lr(h, m, xs):
    return alt(h, m, tuple(sorted((x for x in xs if any(x)), reverse=True)) or ((0,) * h,))


def ranks(k, m, x):
    pivots = [m + j + 1 - a for j, a in enumerate(x)]
    return tuple(sum(t >= i for i in pivots) for t in range(k + m + 1)) + (k,)


def arm_euler(u, v):
    return sum(x * (y - z) for x, y, z in zip(u, v, v[1:]))


def euler(U, V):
    return U[0][-1] * V[0][-1] + sum(map(arm_euler, U, V))


def valid(z, r):
    return all(0 <= a <= b for a, b in zip(z, r)) and all(a <= b for a, b in zip(z, z[1:]))


def shape(z, r):
    width = r[-1] - z[-1]
    return tuple(
        max([0] + [width + a - b for a, b in zip(z[:-1], r) if j < a]) for j in range(z[-1])
    )


@cache
def pivots(z, r):
    """Find the rightmost possible pivots by enumerating all subsets."""
    h, k = z[-1], r[-1]
    good = [
        p
        for p in combinations(range(1, k + 1), h)
        if all(u == 0 or p[u - 1] <= t for u, t in zip(z, r))
    ]
    best = tuple(map(max, zip(*good)))
    assert best in good
    return tuple(k - h + j + 1 - p for j, p in enumerate(best))


def allowed(mode, r, b, d, t):
    if mode == "M":
        return max(0, 2 * r[t] - d[t]), r[t], r[t + 1] - r[t]
    if mode == "L":
        cap = r[t + 1] - r[t] if b[t] <= b[t + 1] else d[t + 1]
        if t + 2 < len(b) and b[t + 2] < b[t + 1]:
            cap = 0
        return 0, r[t], cap
    cap = d[t + 1] - d[t] if (b[t - 1] if t else 0) < b[t] else d[t + 1]
    if t + 2 < len(b) and b[t + 1] <= b[t]:
        cap = min(r[t + 1] - r[t], cap)
    return r[t], d[t], cap


def paths(mode, r, b, d, c):
    """Propagate bounds from the foot, then branch from the center."""
    rules = [allowed(mode, r, b, d, t) for t in range(len(r) - 1)]
    for t in range(1, len(rules)):
        a, e, j = rules[t - 1]
        u, v, w = rules[t]
        rules[t] = max(u, a), min(v, e + j), w

    def go(t, y):
        if t < 0:
            yield (y,)
        else:
            a, e, j = rules[t]
            for x in range(max(a, y - j), min(e, y) + 1):
                for p in go(t - 1, x):
                    yield p + (y,)

    yield from go(len(r) - 2, c)


def unrestricted(mode, r, d, c):
    """Enumerate every increasing embedded rank without the jump caps."""
    r0 = sub(d, r) if mode == "H" else r
    h = c - r[-1] if mode == "H" else c
    for z in combos(range(h + 1), len(r) - 2):
        x = (0,) + z + (h,)
        if valid(x, r0):
            yield add(x, r) if mode == "H" else x


def records(mode, r, b, d, c, prune):
    """Return left shape, right shape, signed Euler contribution, arm."""
    pts = paths(mode, r, b, d, c) if prune else unrestricted(mode, r, d, c)
    part = shape if prune else pivots
    for z in pts:
        if mode == "M":
            if not valid(z, r) or not valid(sub(r, z), sub(d, r)):
                continue
            x, y = part(z, r), part(sub(r, z), sub(d, r))
            u, v = z, add(sub(d, add(r, r)), z)
        elif mode == "L":
            if not valid(z, r):
                continue
            x, y = part(z, r), ()
            u, v = z, b
        else:
            if not valid(sub(z, r), sub(d, r)):
                continue
            x, y = part(sub(z, r), sub(d, r)), ()
            u, v = b, sub(d, z)
        s = arm_euler(u, v)
        assert (
            s
            == sum((u[j] - (u[j - 1] if j else 0)) * v[j] for j in range(len(d) - 1))
            - u[-2] * v[-1]
        )
        assert all(u[j] <= u[j + 1] for j in range(len(d) - 1))
        assert max(v) <= d[-1] and min(v) >= 0
        assert -u[-1] * v[-1] <= s <= u[-1] * (d[-1] - v[-1])
        yield (x, y, s, z)


def rect(mode, k, m, c):
    if mode == "M":
        return (c, k - c), (k - c, m - k + c)
    if mode == "L":
        return (c, k - c), (0, 0)
    return (c - k, k + m - c), (0, 0)


def aim(mode, k, m, c, b):
    if mode == "M":
        return -c * (m - k + c)
    if mode == "L":
        return -c * b[-1]
    return -b[-1] * (k + m - c)


def direct(ms, L, R, goal, sign):
    """Enumerate complete assignments of local data without prefix DP.

    Group each arm independently by its contribution to the feasibility
    tests. Keep every arm vector in a group. The computed extremum is
    coordinatewise, so matching a realized DP output also checks that
    the extremal coordinates occur together. The 'direct feasible' count
    uses group sizes as multiplicities.
    """
    groups = []
    for M in ms:
        g = defaultdict(list)
        for x, y, s, z in M:
            g[(x, y, s)].append(z)
        groups.append(g)
    results = []

    def walk(i, p, q, score, count, selected):
        if i == len(groups):
            if score != goal:
                return
            if not lr(*L, p) or not lr(*R, q):
                return
            stats["direct feasible"] += count
            results.append(selected)
            return
        for (x, y, s), zs in groups[i].items():
            if sum(map(sum, p)) + sum(x) > L[0] * L[1] or sum(map(sum, q)) + sum(y) > R[0] * R[1]:
                continue
            walk(i + 1, p + [x], q + [y], score + s, count * len(zs), selected + [zs])

    walk(0, [], [], 0, 1, [])
    if not results:
        return None
    op = max if sign == 1 else min
    return tuple(
        tuple(map(op, zip(*(z for row in results for z in row[i])))) for i in range(len(ms))
    )


def dp(ms, L, R, goal, sign, tie, bad=None):
    """Retain a best witness per key. The bad parameter injects one fault."""
    if bad == "target":
        goal = -goal
    if bad == "objective":
        sign = -sign
    cur = {((0,) * L[0], (0,) * R[0], 0): (0, ())}
    for M in ms[::-1]:
        new = {}
        for x, y, s, z in M:
            for (a, b, t), (v, r) in cur.items():
                value = v + sign * sum(z[:-1])
                for p, q in product(lr(*L, [a, x]), lr(*R, [b, y])):
                    key = (p, q, s + t)
                    if bad == "score":
                        key = (p, q, 0)
                    if bad == "left":
                        key = ((0,) * L[0], q, s + t)
                    if bad == "right":
                        key = (p, (0,) * R[0], s + t)
                    if not bad:
                        stats["candidates"] += 1
                    if key in new:
                        if not bad:
                            stats["collisions"] += 1
                        if value == new[key][0]:
                            if not bad and (z,) + r != new[key][1]:
                                stats["ties"] += 1
                            if tie:
                                continue
                        if value < new[key][0]:
                            continue
                    new[key] = (value, (z,) + r)
        cur = new
    hit = [v for (x, y, s), v in cur.items() if s == goal]
    if hit:
        return max(hit, key=lambda a: a[0])[1]


# Each key is a zero-based example index, search and center. The chosen
# fault must give a different result from the reference at that very center.
NEGATIVE_CONTROLS = {
    (0, "M", 2): ["score", "target"],
    (1, "M", 2): ["left"],
    (2, "L", 4): ["objective"],
    (5, "M", 2): ["right"],
}


def solve(mode, A, B, D, case):
    k = A[0][-1]
    n = D[-1]
    m = n - k
    sign = -1 if mode == "H" else 1
    # Also try the excluded K-1 meeting center and check the upper cap.
    cs = {
        "M": range(k - 1, max(0, k - m) - 1, -1),
        "L": range(k, -1, -1),
        "H": range(k, n + 1),
    }[mode]
    win = None
    for c in cs:
        stats["centers"] += 1
        L, R = rect(mode, k, m, c)
        goal = aim(mode, k, m, c, B[0])
        full = [list(records(mode, r, b, D, c, False)) for r, b in zip(A, B)]
        cut = [list(records(mode, r, b, D, c, True)) for r, b in zip(A, B)]
        bound = {"M": comb(k, c), "L": comb(2 * k, k), "H": comb(n, k)}[mode]
        for x, y in zip(full, cut):
            assert len(y) == len(set(y)) and set(y) <= set(x)
            assert len(y) <= bound
        stats["uncapped arm options"] += sum(map(len, full))
        stats["capped arm options"] += sum(map(len, cut))
        exact = direct(full, L, R, goal, sign)
        res = dp(cut, L, R, goal, sign, 0)
        alt = dp(cut, L, R, goal, sign, 1)
        assert exact == res and exact == alt, (mode, A, B, D, c, exact, res, alt)
        for bad in NEGATIVE_CONTROLS.get((case, mode, c), []):
            assert dp(cut, L, R, goal, sign, 0, bad) != exact
            stats["failed as intended"] += 1
        if exact:
            if mode == "M":
                assert c <= k - 2
            if mode == "H":
                assert c <= 2 * k
            win = exact
            break
    assert win
    if mode == "L" and euler(A, B) == 0:
        assert win == A
        stats["L shortcut"] += 1
    if mode == "H" and euler(B, [sub(D, a) for a in A]) == 0:
        assert win == A
        stats["H shortcut"] += 1
    return win


def compare(k, m, xs, case=None):
    A = tuple(ranks(k, m, x) for x in xs)
    D = tuple(range(k + m + 1)) + (k + m,)
    assert euler(A, [sub(D, a) for a in A]) == 0
    P = solve("M", A, A, D, case)
    C = tuple(add(sub(D, add(a, a)), p) for a, p in zip(A, P))
    U = solve("L", A, C, D, case)
    W = tuple(map(add, P, U))
    H = solve("H", A, W, D, case)
    stats["cases"] += 1
    return P[0][-1], U[0][-1], H[0][-1]


def main():
    if not __debug__:
        raise SystemExit("This check requires Python assertions. Run without -O.")
    stats.clear()
    for k, m, d in [
        (2, 2, 4),
        (2, 3, 4),
        (3, 2, 4),
        (3, 3, 3),
        (3, 3, 4),
        (2, 3, 5),
        (3, 2, 5),
        (3, 3, 5),
        (3, 4, 3),
        (3, 4, 4),
        (4, 3, 4),
    ]:
        shapes = [p[::-1] for p in combos(range(m + 1), k)]
        for xs in combos(shapes, d):
            if sum(map(sum, xs)) != k * m:
                continue
            degree = lr(k, m, xs).get((m,) * k, 0)
            stats["area matched"] += 1
            if degree < 2:
                continue
            compare(k, m, xs)
    print("Small multisets", dict(stats), flush=True)
    large = [
        (4, 4, [(2, 2)] * 4),
        (4, 5, [(4, 2), (4, 1), (2, 1, 1), (1, 1, 1), (1,), (1,)]),
        (4, 6, [(2, 2, 2), (1,), (4,), (2, 2, 2), (1,), (4,), (1,), (1,)]),
        (4, 6, [(1, 1, 1), (2,), (5,), (1, 1, 1), (2,), (5,), (2,), (2,)]),
        (6, 4, [(2, 2, 2)] * 4),
        (4, 4, [(1,), (2, 1), (2, 1, 1), (3, 3, 2)]),
    ]
    expected = [(2, 4, 4), (2, 3, 5), (2, 4, 4), (2, 4, 4), (4, 6, 6), (1, 3, 6)]
    for case, (k, m, xs) in enumerate(large):
        ps = [x + (0,) * (k - len(x)) for x in xs]
        centers = compare(k, m, ps, case)
        assert centers == expected[case]
        print(f"{k}x{m} winning centers", centers, flush=True)
    assert stats["failed as intended"] == sum(map(len, NEGATIVE_CONTROLS.values()))
    assert stats["cases"] == 275 and stats["area matched"] == 2087
    print("All comparisons passed", dict(stats))


if __name__ == "__main__":
    main()

"""Independent internal audit of checks/schubert_group.py, run from repository root.

python -B checks/verify_valencies.py quick
python -B checks/verify_valencies.py full
python -B checks/verify_valencies.py census  # regenerate Gr(4,8) and Gr(4,9) inputs

Inputs to the independent calculation are the reported displacement vectors.
It uses product-of-Grassmannians localization on the actual star, including
noninjective ambient arrows, then modular rank witnesses to count neighbors
for every reported displacement, without a wreath or component hypothesis.
See docs/ValencyAudit.md for the mathematical basis and scope.
"""
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path
from time import perf_counter
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from checks import schubert_group as sg

stats = Counter()
P = 65521
rng = np.random.default_rng(20261227)


def divide(x, y):
    assert y > 0 and x % y == 0, (x, y)
    return x // y


def idx(sub):
    return sum(1 << i for i in sub)


@lru_cache(maxsize=24)
def fixed(n, k):
    # Masks plus the reciprocal tangent Euler class with denominator cleared.
    c = prod(factorial(i) for i in range(n))
    w = {}
    for t in combinations(range(n), k):
        tbar = [j for j in range(n) if j not in t]
        denominator = prod(j - i for i in t for j in tbar)
        assert c % denominator == 0
        w[idx(t)] = c // denominator
    return c, w


@lru_cache(maxsize=100)
def push(chain):
    """Contributions at each fixed point of a terminal vertex, excluding its denominator."""
    n, k = chain[-1]
    if len(chain) == 1:
        return dict.fromkeys(fixed(n, k)[1], 1)
    m, r = chain[-2]
    prior = push(chain[:-1])
    if (n, k) == (m, r):
        return prior
    if not prior:
        return {}
    common, weights = fixed(m, r)
    weighted = {s: weights[s] * w for s, w in prior.items()}
    if not r:
        return dict.fromkeys(fixed(n, k)[1], divide(weighted[0], common))
    result = {}
    # Weights are 0,...,n-1, so terms vanish unless the selected
    # source positions inside [0,n) are among the selected target positions.
    for t in combinations(range(n), k):
        cand = [i for i in t if i < m] + list(range(n, m))
        if len(cand) < r:
            continue
        tbar = [j for j in range(n) if j not in t]
        choices = {i: prod(j - i for j in tbar) for i in cand}
        total = 0
        for s in combinations(cand, r):
            w = weighted.get(idx(s), 0)
            if w:
                total += w * prod(choices[i] for i in s)
        if total:
            result[idx(t)] = divide(total, common)
    return result


def sub(x, y):
    return tuple(i - j for i, j in zip(x, y, strict=True))


def add(x, y):
    return tuple(i + j for i, j in zip(x, y, strict=True))


def flat(x):
    return (x.center,) + tuple(z for arm in x.arms for z in arm)


def eye(n):
    return np.eye(n, dtype=np.int64)


def reduce_rows(a):
    """Modular reduced echelon form. Record the pivot columns."""
    a = a % P
    b = 0
    piv = []
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[b:, j])
        if not nz.size:
            continue
        i = b + nz[0]
        if i != b:
            a[[b, i]] = a[[i, b]]
        a[b] = (a[b] * pow(int(a[b, j]), -1, P)) % P
        ix = np.flatnonzero(a[:, j])
        ix = ix[ix != b]
        a[ix] = (a[ix] - a[ix, j, None] * a[b]) % P
        piv.append(j)
        b += 1
        if b == len(a):
            break
    return a, piv


def ker(a):
    n = a.shape[1]
    if n == 0:
        return eye(0)
    if not a.size:
        return eye(n)
    r, piv = reduce_rows(a)
    free = [i for i in range(n) if i not in piv]
    result = eye(n)[:, free]
    result[piv] = (-r[: len(piv), free]) % P
    return result


def span(a):
    if min(a.shape) == 0:
        return a[:, :0]
    return a[:, reduce_rows(a)[1]]


def frames(s):
    """Return left inverse L, complementary inclusion E and quotient Q for S."""
    n, r = s.shape
    if not r:
        return s.T, eye(n), eye(n)
    aug, piv = reduce_rows(np.hstack([s.T, eye(r)]))
    assert len(piv) == r and max(piv) < n
    free = [i for i in range(n) if i not in piv]
    l = aug[:, n:].T @ eye(n)[piv]
    e = eye(n)[:, free]
    q = (e.T - aug[:, free].T @ eye(n)[piv]) % P
    return l, e, q


def dims(m):
    return tuple(a.shape[1] for a in m)


def random_matrix(rows, cols):
    return rng.integers(P, size=(rows, cols), dtype=np.int64)


class CriticalPair(Exception):
    """The sampled original pair has a singular single-incidence point."""


class Star:
    def __init__(self, k, f):
        self.arms = [tuple(range(k * i + 1, k * i + k + 1)) for i in range(f)]
        self.vertices = tuple(range(k * f + 1))
        self.edges = self.vertices[1:]
        self.parent = tuple(0 if i % k == 0 else i + 1 for i in self.vertices)
        self.count_cache = {}

    def euler(self, u, v):
        return sum(i * j for i, j in zip(u, v, strict=True)) - sum(
            u[i] * v[self.parent[i]] for i in self.edges
        )

    def degree(self, u, n):
        """Exact quiver degree without pivot compression or LR products."""
        if (u, n) in self.count_cache:
            return self.count_cache[u, n]
        assert self.euler(u, sub(n, u)) == 0
        assert all(0 <= a <= b for a, b in zip(u, n, strict=True))
        stats["integrals"] += 1
        common, w = fixed(n[0], u[0])
        total = w.copy()
        for arm in self.arms:
            chain = tuple((n[i], u[i]) for i in arm + (0,))
            contribution = push(chain)
            total = {s: a * contribution[s] for s, a in total.items() if s in contribution}
        ans = divide(sum(total.values()), common)
        assert ans >= 0
        self.count_cache[u, n] = ans
        return ans

    def random(self, n):
        return [eye(n[0])] + [random_matrix(n[self.parent[i]], n[i]) for i in self.edges]

    def pair(self, h, q, b):
        # At every vertex H=A+U, P=A+W; A,U,W,D in that order.
        a = sub(h, b)
        n = add(h, q)
        m = self.random(n)
        left = [eye(v)[:, :u] for u, v in zip(h, n)]
        right = [
            eye(v)[:, list(range(x)) + list(range(u, u + j))] for x, u, v, j in zip(a, h, n, b)
        ]
        for i in self.edges:
            j = self.parent[i]
            m[i][a[j] :, : a[i]] = 0
            m[i][h[j] :, a[i] : h[i]] = 0
            m[i][a[j] : h[j], h[i] : h[i] + b[i]] = 0
            m[i][h[j] + b[j] :, h[i] : h[i] + b[i]] = 0
        return m, left, right

    def adapted(self, m, s):
        frames_all = [frames(z) for z in s]
        lower, upper, ext = [eye(s[0].shape[1])], [eye(m[0].shape[1] - s[0].shape[1])], [None]
        for i in self.edges:
            j = self.parent[i]
            l, _, q = frames_all[j]
            _, e, _ = frames_all[i]
            a, b = m[i] @ s[i] % P, m[i] @ e % P
            assert not (q @ a % P).any()
            lower.append(l @ a % P)
            upper.append(q @ b % P)
            ext.append(l @ b % P)
        return lower, upper, ext, [z[1] for z in frames_all]

    def hom(self, u, v, need_maps=False):
        """Dimension of Hom(u,v), optionally the projection spaces of Hom at all vertices.

        Eliminate the unknown maps inward along each arm. Store the local
        relations, then pull back the allowable central maps along the arms.
        """
        du, dv = dims(u), dims(v)
        rel = {}
        allowed = {}
        center = []
        dim = 0
        for arm in self.arms:
            i = arm[0]
            allowed[i] = eye(du[i] * dv[i])
            for i in arm:
                j = self.parent[i]
                left = np.kron(v[i], eye(du[i])) @ allowed[i] % P
                right = np.kron(eye(dv[j]), u[i].T)
                constraints = ker(left.T).T
                dim += left.shape[1] - (left.shape[0] - constraints.shape[0])
                if need_maps:
                    rel[i] = left, right
                condition = constraints @ right % P
                if j:
                    allowed[j] = ker(condition)
                else:
                    center.append(condition)
        allowed[0] = ker(np.vstack(center))
        dim += allowed[0].shape[1]
        if not need_maps:
            return dim
        for arm in self.arms:
            for i in reversed(arm):
                j = self.parent[i]
                left, right = rel[i]
                lifts = ker(np.hstack([left, -right @ allowed[j] % P]))[: left.shape[1]]
                allowed[i] = span(allowed[i] @ lifts % P)
        return dim, [allowed[i].T.reshape(allowed[i].shape[1], dv[i], du[i]) for i in self.vertices]

    def largest(self, h, c):
        # Repeated common kernels against an independently sampled C.
        layer = h
        s = [eye(v) for v in dims(h)]
        while True:
            rank, ff = self.hom(layer, c, True)
            assert rank == self.euler(dims(layer), dims(c))
            if rank == 0:
                return s
            z = [ker(f.reshape(f.shape[0] * f.shape[1], f.shape[2])) for f in ff]
            prior = dims(layer)
            s = [a @ b % P for a, b in zip(s, z)]
            layer = self.adapted(h, s)[0]
            assert sum(dims(layer)) < sum(prior)

    def smallest(self, q, a, alpha):
        # Grow the subspace by both Hom images into its current quotient.
        s = [eye(v)[:, :0] for v in dims(q)]
        while True:
            _, layer, _, lift = self.adapted(q, s)
            old = sum(dims(s))
            for source in (a, alpha):
                rank, ff = self.hom(source, layer, True)
                assert rank == self.euler(dims(source), dims(layer))
                if rank:
                    imgs = [
                        span(f.transpose(1, 0, 2).reshape(f.shape[1], f.shape[0] * f.shape[2]))
                        for f in ff
                    ]
                    s = [np.hstack([u, e @ b % P]) for u, e, b in zip(s, lift, imgs)]
                    break
            if sum(dims(s)) == old:
                return s

    def splitting(self, x, y, ext):
        # Solve x_e G_i - G_j y_e = -ext_e. The square matrix must be invertible.
        dx, dy = dims(x), dims(y)
        n = sum(a * b for a, b in zip(dx, dy))
        if not n:
            assert not any(m.size for m in ext[1:])
            return [np.zeros((a, b), dtype=np.int64) for a, b in zip(dx, dy)]
        cuts = np.cumsum([0] + [a * b for a, b in zip(dx, dy)])
        mat = np.zeros((n, n + 1), dtype=np.int64)
        start = 0
        for i in self.edges:
            j = self.parent[i]
            end = start + dx[j] * dy[i]
            mat[start:end, cuts[i] : cuts[i + 1]] = np.kron(x[i], eye(dy[i]))
            mat[start:end, cuts[j] : cuts[j + 1]] = -np.kron(eye(dx[j]), y[i].T)
            mat[start:end, n] = -ext[i].ravel()
            start = end
        assert start == n
        solved, piv = reduce_rows(mat)
        assert piv == list(range(n))
        vec = solved[:, -1]
        assert not ((mat[:, :-1] @ vec - mat[:, -1]) % P).any()
        return [vec[cuts[i] : cuts[i + 1]].reshape(dx[i], dy[i]) for i in self.vertices]

    def transform(self, m, h0, a, c):
        # Construct the transform from the actual sampled matrices.
        h, q, ext, eq = self.adapted(m, h0)
        if self.hom(h, q):
            raise CriticalPair
        astar = self.largest(h, self.random(c))
        alpha, x, _, ex = self.adapted(h, astar)
        assert self.hom(alpha, x) == 0
        ysub = self.smallest(q, self.random(a), self.random(dims(alpha)))
        y, rest, _, _ = self.adapted(q, ysub)
        assert self.hom(y, rest) == 0
        xproj = [frames(s)[2] for s in astar]
        cross = [None] + [(xproj[self.parent[i]] @ ext[i] % P) @ ysub[i] % P for i in self.edges]
        g = self.splitting(x, y, cross)
        t = []
        for i in self.vertices:
            first = h0[i] @ astar[i] % P
            second = (eq[i] @ ysub[i] + h0[i] @ ex[i] % P @ g[i]) % P
            t.append(np.hstack([first, second]))
        lower, upper, _, _ = self.adapted(m, t)
        assert self.hom(lower, upper) == 0
        return t, dims(alpha), dims(y)


@lru_cache(maxsize=50000)
def pivots(n, z, u, v):
    """Compute the maximal feasible central pivots by enumerating all z-subsets."""
    assert all(0 <= x <= n for x in v)
    valid = [
        p
        for p in combinations(range(1, n + 1), z)
        if all(sum(j <= b for j in p) >= a for a, b in zip(u, v, strict=True))
    ]
    assert valid
    p = tuple(map(max, zip(*valid)))
    assert p in valid
    return tuple(n - z + i - j for i, j in enumerate(p, 1))


def all_compressions(n_max=6, length=4):
    t = perf_counter()
    for n in range(n_max + 1):
        for z in range(n + 1):
            for u in combinations_with_replacement(range(z + 1), length):
                for v in combinations_with_replacement(range(n + 1), length):
                    if all(a <= b for a, b in zip(u, v)):
                        assert sg._partition(z, n - z, u, v) == pivots(n, z, u, v)
                        stats["synthetic arms"] += 1
    print(
        "compression",
        stats["synthetic arms"],
        "cases",
        round(perf_counter() - t, 2),
        "s",
        flush=True,
    )
    pivots.cache_clear()


def check_hom(count=40):
    """Independent dense systems with no tree elimination."""
    star = Star(3, 3)
    for _ in range(count):
        xs, ys = (tuple(map(int, rng.integers(4, size=len(star.vertices)))) for _ in range(2))
        u, v = star.random(xs), star.random(ys)
        d, maps = star.hom(u, v, True)
        sz = [a * b for a, b in zip(xs, ys)]
        cuts = np.cumsum([0] + sz)
        equations = []
        for i in star.edges:
            j = star.parent[i]
            for a in range(ys[j]):
                for b in range(xs[i]):
                    row = np.zeros(sum(sz), dtype=np.int64)
                    for l in range(ys[i]):
                        row[cuts[i] + l * xs[i] + b] += v[i][a, l]
                    for l in range(xs[j]):
                        row[cuts[j] + a * xs[j] + l] -= u[i][l, b]
                    equations.append(row)
        basis = ker(np.array(equations, dtype=np.int64).reshape(len(equations), sum(sz)))
        assert d == basis.shape[1]
        for i in star.vertices:
            block = basis[cuts[i] : cuts[i + 1]]
            got = maps[i].reshape(len(maps[i]), sz[i]).T
            assert span(block).shape == span(np.hstack([got, block])).shape == got.shape
        stats["dense hom comparisons"] += 1


def comp(star, u, n):
    parts = tuple(
        pivots(n[0], u[0], tuple(u[i] for i in arm), tuple(n[i] for i in arm)) for arm in star.arms
    )
    return u[0], n[0] - u[0], parts


def displacement(left, right):
    assert dims(left) == dims(right)
    return tuple(span(np.hstack([l, r])).shape[1] - l.shape[1] for l, r in zip(left, right))


def witness(star, h, q, b, d):
    """Certify the image displacement on the d-pairs for the transform of b."""
    a, c = sub(h, b), sub(q, b)
    n = add(h, q)
    assert star.euler(sub(h, d), sub(q, d)) == 0
    for attempt in range(4):
        m, left, right = star.pair(h, q, d)
        assert displacement(left, right) == d
        try:
            lt, alpha, y = star.transform(m, left, a, c)
            rt, alpha1, y1 = star.transform(m, right, a, c)
            break
        except CriticalPair:
            stats["singular original pairs discarded"] += 1
    else:
        raise ArithmeticError("No regular pair witness obtained")
    assert (alpha, y) == (alpha1, y1)
    t = dims(lt)
    assert t == add(alpha, y)
    dp = displacement(lt, rt)
    assert star.euler(sub(t, dp), sub(sub(n, t), dp)) == 0
    stats["pair witnesses"] += 1
    return dp, alpha, y


def orbit(star, h, q, b, previous, total):
    """Compute one valency via a triangular count, with no group assumption."""
    dp, alpha, y = witness(star, h, q, b, b)
    n = add(h, q)
    a, c = sub(h, b), sub(q, b)
    x = sub(h, alpha)
    beta = sub(sub(alpha, a), y)
    t = add(alpha, y)
    z = sub(n, t)
    assert all(i >= 0 for i in beta)
    assert dp == beta
    assert star.degree(alpha, h) == star.degree(y, q) == 1
    for u in (a, y, beta):
        for w in (beta, x, c):
            assert star.euler(u, w) == 0
    dt = star.degree(t, n)
    f = divide(total, dt)
    r = star.degree(sub(t, beta), t)
    s = star.degree(beta, z)
    assert r > 0 and s > 0
    # Pull the beta relation back along H -> T_H. Its valency includes
    # this displacement b and may include the diagonal or shorter displacements.
    size = f * r * s
    if beta[0] and (x[0] or y[0]):
        stats["nonzero beta with center change"] += 1
    if not beta[0]:
        assert not any(beta)
        size -= 1
        stats["collapsed"] += 1
    if x[0] or y[0]:
        for d, v in previous.items():
            if any(k > l for k, l in zip(d, b)):
                stats["excluded by inequality"] += 1
                continue
            dp, alpha1, y1 = witness(star, h, q, b, d)
            assert (alpha, y) == (alpha1, y1)
            if dp == beta:
                size -= v
                stats["subtractions"] += 1
    assert size > 0
    return size, (t, beta, r, s, dt)


def step(k, m, parts, levels, all_orbits, depth=0):
    star = Star(k, len(parts))
    d, profiles = sg.sp.solve(k, m, parts)
    h = (k,) + tuple(range(1, k + 1)) * len(parts)
    n = (k + m,) + tuple(m + i - l for p in parts for i, l in enumerate(p, 1))
    q = sub(n, h)
    assert star.euler(h, q) == 0
    assert d == star.degree(h, n)
    assert d == prod(comb(n, j) for n, j in levels)
    assert len(profiles) == sum(j for n, j in levels)
    stats["recursive stars"] += 1
    if not profiles:
        return ()
    vals = {}
    nearest = None
    for profile in reversed(profiles):
        t, inds = profile
        a = (t,) + tuple(sum(j <= i for j in p) for p in inds for i in range(1, k + 1))
        b = sub(h, a)
        assert star.euler(a, sub(q, b)) == 0
        assert b[0] >= max([d[0] for d in vals] + [0]) + 2
        assert tuple(map(flat, sg._dimensions(k, m, parts, profile))) == (h, q, a)
        if all_orbits or nearest is None:
            val, current = orbit(star, h, q, b, vals, d)
            vals[b] = val
            if nearest is None:
                nearest = profile, current
    if all_orbits:
        predicted = []
        scaled = 1
        for nletters, j in levels:
            predicted.extend(scaled * comb(j, i) * comb(nletters - j, i) for i in range(1, j + 1))
            scaled *= comb(nletters, j)
        assert sum(vals.values()) == d - 1
        assert predicted == list(vals.values()), (predicted, vals)
        assert sg.from_valencies(vals.values()) == sg.Group(d, levels)
        stats["orbit counts"] += len(vals)
    profile, (t, beta, r, s, dt) = nearest
    hs, qs, aa = sg._dimensions(k, m, parts, profile)
    bs = hs - aa
    assert bs.euler(bs) == star.euler(flat(bs), flat(bs))
    ts, betas = sg._transform(hs, qs, aa)
    assert (flat(ts), flat(betas)) == (t, beta)
    reduced, N, j, e = sg._component(d, ts, betas, hs + qs)
    if not beta[0]:
        assert (N, j) == (divide(d, dt), 1)
        assert reduced == comp(star, t, n)
        assert e == dt
        stats["zero beta reduction"] += 1
    else:
        assert dt == d
        minus = star.degree(sub(t, beta), n)
        plus = star.degree(add(t, beta), n)
        assert (d * r, d * s) == (minus * (s + 1), plus * (r + 1))
        assert (N, j) == (r + s, min(r, s))
        reduced_u = sub(t, beta) if r <= s else add(t, beta)
        assert reduced == comp(star, reduced_u, n)
        assert e == (minus if r <= s else plus)
        stats["minus" if r <= s else "plus"] += 1
    assert levels[0] == (N, j)
    assert vals[flat(bs)] == j * (N - j)
    tail = levels[1:] if j == 1 else ((N, j - 1),) + levels[1:]
    if len(profiles) > 1:
        stats["checked reductions"] += 1
        step(*reduced, tail, all_orbits, depth + 1)
    return tuple((v[0], count) for v, count in vals.items())


def classify(k, m, parts, expected=None, all_orbits=True, verbose=True):
    start = perf_counter()
    pp = tuple(p + (0,) * (k - len(p)) for p in parts)
    result = sg.classify(k, m, parts)
    if expected is not None:
        assert result.levels == expected, (result, expected, k, m, parts)
    assert result.degree >= 1
    factors = result.levels
    order = 1
    for n, j in factors:
        order = order ** comb(n, j) * factorial(n)
    assert result.order == order
    assert result.symmetric == (order == factorial(result.degree))
    vals = step(k, m, pp, factors, all_orbits)
    stats["tested inputs"] += 1
    if verbose:
        print((k, m), result.degree, factors, vals, "%.2fs" % (perf_counter() - start), flush=True)
    return result


def ordinary(b):
    # Degree b by Pieri. The first two rows and b remaining boxes
    # have the budgets for the two types of outer conditions.
    return (2, b, [(b - 1,), (1,)] + [(1,)] * b, ((b, 1),))


def eigen(r, s):
    return (2 * r, 2 * s, [(s,) * r] * 4, ((r + s, min(r, s)),))


def triple(r, s):
    return (3 * r, 3 * s, [(2 * s,) * r + (s,) * r] * 3, ((r + s, min(r, s)),))


def compose(outer, inner, separate=False):
    # SWY composition, only applied to the outer problems ordinary/eigen.
    a, b, pp, base = outer
    c, d, qq, fiber = inner
    assert all(len(p) == 1 or p == (p[0],) * len(p) for p in pp)
    assert sum(map(len, pp[:2])) == a and sum(p[0] for p in pp[2:]) == b
    qq = ([()] * len(pp) if separate else []) + qq + [()] * len(pp)
    ps = [tuple(d + j for j in p) + q for p, q in zip(pp[:2], qq[:2])]
    ps.extend(tuple(p[0] + j for j in q + (0,) * (c - len(q))) + p for p, q in zip(pp[2:], qq[2:]))
    ps.extend(p for p in qq[len(pp) :] if p)
    return a + c, b + d, ps, fiber + base


def dual(problem):
    k, m, parts, levels = problem
    return (
        m,
        k,
        [tuple(sum(x > j for x in p) for j in range(max(p, default=0))) for p in parts],
        levels,
    )


def batch(mode):
    a = ordinary(2)
    b = ordinary(3)
    e = eigen(2, 2)
    g = eigen(2, 3)
    mixed = (3, 3, [(2,), (2,), (1, 1), (1, 1), (1,)], ((2, 1),))
    other = (3, 4, [(3, 2), (2, 1), (1, 1), (1, 1)], ((2, 1),))
    if mode == "quick":
        return [
            e,
            triple(2, 2),
            g,
            dual(g),
            compose(a, b),
            dual(compose(a, b)),
            compose(a, e),
            compose(e, a),
            compose(a, compose(a, b)),
            (5, 5, [(4,)] * 3 + [(1,) * 4, (1,) * 3] + [(2,)] * 2 + [(1,)] * 2, ((2, 1), (3, 1))),
        ]
    return [
        # Eigenline constructions with both choices of the smaller neighbor.
        eigen(2, 4),
        eigen(3, 3),
        eigen(3, 4),
        eigen(4, 3),
        eigen(4, 4),
        triple(2, 3),
        triple(3, 2),
        # Unequal ordinary levels, a middle subset in either position, and three levels.
        compose(a, a, True),
        compose(b, a, True),
        compose(b, b),
        compose(ordinary(4), b),
        compose(b, ordinary(4)),
        compose(a, compose(b, a)),
        compose(b, compose(a, a)),
        compose(a, g),
        compose(g, a),
        compose(a, e, True),
        compose(e, a, True),
        compose(e, e),
        compose(a, compose(a, e)),
        compose(e, compose(a, a)),
        compose(a, compose(e, a)),
        compose(a, compose(a, compose(a, a))),
        # Additional stress cases with beta zero and large local degrees.
        compose(a, (3, 3, [(1,)] * 9, ((42, 1),))),
        dual(compose(a, (3, 3, [(1,)] * 9, ((42, 1),)))),
        compose(a, (3, 3, [(2, 1)] * 3, ((2, 1),))),
        (6, 8, [(7,)] * 4 + [(1,) * 4] * 2 + [(5,)] * 2 + [(1,)] * 2, ((2, 1), (6, 1))),
        (4, 6, [(), (4, 4), (4, 4), (4, 4), ()], ()),
        # Nonzero beta with transformed centers of a different dimension.
        compose(a, mixed),
        compose(a, other),
        compose(a, (4, 4, [(3, 2), (3, 1), (2, 1, 1), (1, 1, 1)], ((2, 1),))),
        compose(a, (3, 5, [(1,)] * 15, ((6006, 1),))),
    ]


def census():
    from checks.verify_census import problems

    for n in (8, 9):
        hist = Counter()
        data = []
        for parts in problems(n - 4):
            d, pr = sg.sp.solve(4, n - 4, parts)
            if len(pr) > 1:
                assert sum(any(x + i > 2 for i, x in enumerate(p) if x) for p in parts) >= 4
                data.append((parts, d))
        assert len(data) == (14 if n == 8 else 236)
        for idx, (ps, d) in enumerate(data):
            if idx % 25 == 0:
                print(n, idx, "of", len(data), flush=True)
            ans = classify(4, n - 4, ps, verbose=False)
            assert ans.degree == d
            hist[ans.levels] += 1
        print("Gr(4,%d)" % n, dict(hist), flush=True)


def main(mode):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert all(P % i for i in range(2, 257))
    start = perf_counter()
    print("mode", mode, "Python", sys.version.split()[0], "numpy", np.__version__, flush=True)
    if mode == "census":
        census()
    elif mode in ("quick", "full"):
        check_hom()
        all_compressions()
        for case in batch("quick") + (batch("full") if mode == "full" else []):
            try:
                classify(*case)
            except Exception:
                print("Failed case", case, flush=True)
                raise
    else:
        raise ValueError(mode)
    print("totals", dict(stats), round(perf_counter() - start, 2), "s")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "quick")

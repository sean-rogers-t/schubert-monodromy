"""Independent two-row live-band and dispatcher regression, standard Python 3.10+.

Run with assertions enabled, e.g. python -B checks/verify_lr_live.py.
No Lean, project module, external input or output file is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from random import Random
from typing import NamedTuple


@lru_cache(maxsize=4096)
def character(labels):
    """An alternant coefficient oracle. Argument order has no significance."""
    poly = [1]
    for a in labels:
        q = [0] * (len(poly) + a)
        for i, x in enumerate(poly):
            for j in range(a + 1):
                q[i + j] += x
        poly = q
    s = len(poly) - 1
    assert all(poly[j] >= poly[j-1] for j in range(1, s//2+1))
    return {s - 2*j: poly[j] - (poly[j-1] if j else 0)
            for j in range(s//2 + 1) if j == 0 or poly[j] > poly[j-1]}


def oracle(t):
    """Suffix-first live rows as true gap -> coefficient maps."""
    full = character(tuple(sorted(t))).get(0, 0)
    rows = []
    for i in range(len(t), -1, -1):
        left = character(tuple(sorted(t[:i])))
        right = character(tuple(sorted(t[i:])))
        live = left.keys() & right.keys()
        assert sum(left[r] * right[r] for r in live) == full
        rows.append({r: right[r] for r in live})
    return full, rows


def add(p, a):
    return p[0] + a, max(p[1], a)


def band(p, q):
    s, m = p
    v, n = q
    lo = max(s % 2, 2*m-s, 2*n-v)
    w = max(0, min(s, v)+2-lo)//2 if s % 2 == v % 2 else 0
    return lo, w


def prepare(t):
    """Plan + estimate. No enumeration of gap values in this function."""
    stack = []
    p = q = (0, 0)
    for a in t:
        stack.append((p, a))
        p = add(p, a)
    base, width = band(p, q)
    spans = [(None, base, width)]
    work = old = width
    for p, a in reversed(stack):
        q = add(q, a)
        base, n = band(p, q)
        spans.append((a, base, n))
        width = max(width, n)
        work += n + (old if n else 0)
        old = n
    return spans, width, work


class Report(NamedTuple):
    result: int | None
    work: int
    widest: int
    largest: int
    stop: str


def scan(spans, cap=None, expected=None, fault=""):
    """Simulate the row code. A refused trial omits the remaining no-op folds."""
    work = widest = largest = 0
    for j, (a, base, n) in enumerate(spans):
        if cap is not None and n > cap:
            return Report(None, work, widest, largest, "width")
        assert n < 100_000, "the test reached an unguarded huge allocation"
        if j == 0:
            y = [1] * n
            work += n
        else:
            old, x = previous, y
            old_mass = sum(x)

            def get(r):
                i, parity = divmod(r - old, 2)
                return x[i] if not parity and 0 <= i < len(x) else 0

            y = []
            for i in range(n):
                if i == 0:
                    val = 0
                    for k, c in enumerate(x):
                        work += 1
                        h = old + 2*k
                        if (h <= base+a and base <= h+a and a <= base+h
                                and (base+h+a) % 2 == 0):
                            val += c
                    if fault == "seed":
                        val = get(a)
                else:
                    r = base + 2*(i-1)
                    hi = get(r+2+a)
                    lo = get(a-r-2) if r+2 <= a else 0
                    rm = get(r-a) if a <= r else 0
                    if fault == "add" and r+2 == a:
                        lo = 0
                    if fault == "remove" and a == r:
                        rm = 0
                    if fault == "high":
                        hi = get(r+a)
                    if fault == "crossover" and a == r+1:
                        rm = get(1)
                    partial = y[-1] + hi + lo
                    if not fault:
                        assert rm <= y[-1] and partial <= old_mass
                    val = max(0, partial - rm)
                y.append(val)
                work += 1
        if expected is not None:
            assert {base+2*k: c for k, c in enumerate(y)} == expected[j]
        previous = base
        mass = sum(y)
        if not fault:
            assert mass >= largest
        widest = max(widest, n)
        largest = max(largest, mass)
        if cap is not None and mass > cap:
            return Report(None, work, widest, largest, "mass")
    return Report(y[0] if y and previous == 0 else 0, work, widest, largest, "ok")


def expected_trial(d, rows, cap):
    built = []
    stop = "ok"
    for row in rows:
        if len(row) > cap:
            stop = "width"
            break
        built.append(row)
        if sum(row.values()) > cap:
            stop = "mass"
            break
    # Every true row is nonempty if d is positive. All are empty otherwise.
    visits = sum(map(len, built)) + sum(map(len, built[:-1]))
    return Report(d if d <= cap else None, visits,
                  max(map(len, built), default=0),
                  max((sum(r.values()) for r in built), default=0), stop)


def routes(t):
    """Plan.solve filters zeros. Plan.route and Plan.charge take their input as-is."""
    t = tuple(a for a in t if a > 0)
    p = len(t)
    spans, _, live = prepare(t)
    groups = sorted(Counter(t).items(), reverse=True)
    loads = [1, 1]
    for _, mult in groups:
        loads[0 if loads[0] <= loads[1] else 1] *= mult + 1
    w, traffic = prod(loads), sum(loads)
    assert w == prod(m+1 for _, m in groups)
    k = max((m+1 for _, m in groups), default=1)
    assert k*traffic**2 <= (k+1)**2*w
    policy = live, p*w, p*traffic
    route = ("scan", "grouped", "split")[policy.index(min(policy))]
    return t, spans, policy, route


def signed(t):
    """An independent signed expansion checks the selected degree on wide fixtures."""
    if not t:
        return 1
    if len(t) == 1:
        return int(t[0] == 0)
    if sum(t) % 2:
        return 0
    groups = sorted(Counter(t).items())
    d = len(t)-2
    ans = 0
    for indices in product(*(range(m+1) for a, m in groups)):
        arg = sum(t)//2 - sum(i*(a+1) for (a, m), i in zip(groups, indices))
        if arg >= 0:
            ans += (-1)**sum(indices) * prod(comb(m, i) for (_, m), i in
                                             zip(groups, indices)) * comb(arg+d, d)
    return ans


def meet(t):
    """Split evaluator using the exact binomials, without the streamed row recurrence."""
    assert len(t) >= 2 and sum(t) % 2 == 0
    sides = [[(0, 1)], [(0, 1)]]
    for a, m in sorted(Counter(t).items(), reverse=True):
        z = 0 if len(sides[0]) <= len(sides[1]) else 1
        sides[z] = [(x+i*(a+1), c*(-1)**i*comb(m,i))
                    for x, c in sides[z] for i in range(m+1)]
    w, d = sum(t)//2, len(t)-2
    asks = sorted((w-x, c) if w >= x else (0, 0) for x, c in sides[0])
    shifts = sorted(sides[1])
    moments = [0]*(d+1)
    j = total = 0
    for x, c in asks:
        while j < len(shifts) and shifts[j][0] <= x:
            q, z = shifts[j]
            for i in range(d+1):
                moments[i] += z*(-1)**i*comb(q,i)
            j += 1
        total += c*sum(moments[i]*comb(x+d-i, d-i) for i in range(d+1))
    return total


def check(t, stats, faults):
    d, rows = oracle(t)
    spans, width, live = prepare(t)
    assert width == max(map(len, rows)) <= min(d, sum(t)//4+1)
    assert live == 2*sum(map(len, rows)) - int(d > 0)
    assert live <= (2*len(t)+1)*width
    assert prepare(t[::-1])[1:] == (width, live)
    full = scan(spans, expected=rows)
    assert full == Report(d, live, width, d, "ok")
    stats["cases"] += 1
    stats["cuts"] += len(rows)
    for cap in {0, 1, 2, 3, 4, max(width-1, 0), width, width+1, max(d-1, 0), d, d+1}:
        trial = scan(spans, cap)
        assert trial == expected_trial(d, rows, cap)
        assert trial.work <= (2*len(t)+1)*min(cap, d)
        assert trial.widest <= cap and trial.largest <= cap**2
        assert (cap if trial.result is None else trial.result) == min(cap, d)
        limited = full.result if width <= cap else None
        assert limited == d if width <= cap else limited is None and cap < d
        stats["trials"] += 1
        stats["stop_"+trial.stop] += 1
        if limited is not None and trial.result is None:
            stats["limited_over_cap"] += 1
    u, compact, policy, route = routes(t)
    p, c = len(u), min(policy)
    assert c <= (2*p+1)*min(d, sum(u)//4+1)
    assert c <= p*(sum(u)+1)
    assert c <= min(live, *(policy[1:]))
    stats[route] += 1
    if route == "scan":
        assert scan(compact).result == d
    else:
        assert signed(u) == d
        if route == "split":
            assert meet(u) == d
    for name in tuple(faults):
        if scan(spans, fault=name).result != d:
            faults[name] = t
    return {f: None for f, case in faults.items() if case is None}


def fixtures():
    n = 10**120
    for t, d, policy, route in (
        ((), 1, (1, 0, 0), "grouped"),
        ((0, 0), 1, (1, 0, 0), "grouped"),
        ((1, 7, 8, 8, 8), 16, (29, 80, 40), "scan"),
        ((7, 8, 1, 8, 8), 16, (41, 80, 40), "split"),
        ((6, 6, 2, 6, 6), 18, (35, 50, 35), "scan"),
        ((6, 6, 6, 6), 7, (21, 20, 24), "grouped"),
        ((n, n, 1, 1), 2, (11, 36, 24), "scan"),
        ((n, n, n, 3*n-2), 2, (11, 32, 24), "scan"),
        ((n, n, n, 3*n-1), 0, (0, 32, 24), "scan"),
        ((n, n, n, 3*n+2), 0, (0, 32, 24), "scan"),
        ((n,)*4, n+1, (2*n+9, 20, 24), "grouped"),
        ((n, n, n, n+2), n, (2*n+7, 32, 24), "split"),
    ):
        u, spans, charges, chosen = routes(t)
        assert (charges, chosen) == (policy, route), (t, charges, chosen)
        assert signed(u) == d, (t, d, signed(u))
        if route == "split":
            assert meet(u) == d
        if route == "scan":
            assert scan(spans).result == d
    spans, width, _ = prepare((n,)*4)
    assert width == n+1
    assert scan(spans, 16) == Report(None, 3, 1, 1, "width")
    for k in (2, 3, 11, 23, 255):
        r = k-1
        t = (2*r, r, 2*r, 2*r, r)
        spans, w, charge = prepare(t)
        assert (w, charge) == (k, 4*k+7)
        assert scan(spans, k) == Report(None, 3*k+4, k, k*k, "mass")
        assert scan(spans).result == k*k
    t = (1,)*500 + (480,)
    spans, width, _ = prepare(t)
    d = comb(500, 10)-comb(500, 9)
    assert width == 11 and scan(spans).result == d > 2**64
    assert scan(spans, 11).stop == "mass"
    print("500 unit weights plus 480, width, degree", width, d)
    cat = comb(1000, 500)//501
    spans, width, live = prepare((1,)*1000)
    assert (width, live) == (251, 251501)
    assert scan(spans).result == cat
    assert scan(spans, 5) == Report(None, 15, 3, 6, "mass")
    for p in (8, 16, 64, 256, 1024):
        t = tuple(2**p+2*i for i in range(1, p+1))
        _, levels, policy, chosen = routes(t)
        assert levels[p//2][2] >= p*2**(p-2)+1
        assert min(policy) == p*2**(p//2+1) and chosen == "split"
    print("1000 units, width, charge, degree bits", width, live, cat.bit_length())


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions are checked.")
    stats = Counter()
    faults = {key: None for key in ("seed", "add", "remove", "crossover", "high")}
    for n in range(7):
        for t in product(range(5), repeat=n):
            missing = check(t, stats, faults)
            for key in sorted(faults.keys() - missing.keys()):
                print("detected mutation", key, faults[key])
            faults = missing
    assert not faults
    print("exhaustive", dict(stats))
    stats = Counter()
    for n in range(7):
        for t in product((0, 1, 7, 8), repeat=n):
            check(t, stats, {})
    assert stats["grouped"] and stats["scan"] and stats["split"]
    print("route fixtures, overlaps first family", dict(stats))
    rng = Random(234507)
    stats = Counter()
    for _ in range(256):
        t = tuple(rng.randrange(13) for _ in range(rng.randrange(7, 21)))
        check(t, stats, {})
    print("additional ordered cases", dict(stats))
    fixtures()
    print("OK")


if __name__ == "__main__":
    main()

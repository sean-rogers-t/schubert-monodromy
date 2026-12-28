"""Independent two-row controls. Python 3.10+, stdlib only. No file I/O.
Default: audit. --guards: print Lean checks for the streamed sweep.
--guards-old: checks for the earlier, per-binomial sweep.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
from math import comb, prod
import sys


# Oracle. No binomial, inclusion-exclusion, grouped shift or path recurrence.
@cache
def digit(caps):
    """Positive upper bounds. Count choices of the low bit at each position."""
    states = {(0, ()): 1}
    for cap in caps:
        nxt = Counter()
        for (s, tail), count in states.items():
            for bit in (0, 1):
                q = (cap - bit) // 2
                nxt[s + bit, tuple(sorted(tail + (q,))) if q else tail] += count
        states = nxt
    return states


@cache
def coeff(caps, s):
    """Coefficient of t^s in the product of 1 + t + ... + t^cap."""
    if s < 0 or s > sum(caps):
        return 0
    if s == 0 or s == sum(caps):
        return 1
    return sum(
        count * coeff(tail, (s - r) // 2)
        for (r, tail), count in digit(caps).items()
        if (s - r) % 2 == 0
    )


def compositions(xs, s):
    return coeff(tuple(sorted(x for x in xs if x)), s)


def degree(xs):
    w, odd = divmod(sum(xs), 2)
    return 0 if odd else compositions(xs, w) - compositions(xs, w - 1)


# Diagnostics and fault injection. Never used to compute expected degrees.
def split(xs):
    bins, sizes = [[], []], [1, 1]
    for a, m in sorted(Counter(xs).items(), reverse=True):
        k = int(sizes[0] > sizes[1])
        bins[k].append((a, m))
        sizes[k] *= m + 1
    return bins, sizes


def profile(xs, old=False):
    """Charge for the exact list passed, before any optional filtering."""
    p, s = len(xs), sum(xs)
    factors = [m + 1 for m in Counter(xs).values()]
    k, w = max(factors, default=1), prod(factors)
    _, (a, b) = split(xs)
    t = a + b
    assert a * b == w <= 2 ** p and max(a, b) <= k * min(a, b)
    assert k * t * t <= (k + 1) ** 2 * w and t * t <= 4 * k * w
    gate = t * p if old else t
    if gate <= min(w, s):
        route, cost = "meet", gate * p
    elif w <= s:
        route, cost = "group", w * p
    else:
        route, cost = "scan", p + sum(i * x for i, x in enumerate(xs, 1))
    assert cost <= min(gate, s + 1, w) * p
    assert cost**2 <= 4 * k * w * p ** (4 if old else 2)
    return w, t, gate, cost, route


def events(groups, fault):
    es = [(0, 1)]
    for x, m in groups:
        es = [
            (q + i * (x + (fault != "step")), c * (-1) ** i * (1 if fault == "mult" else comb(m, i)))
            for i in range(m + 1)
            for q, c in es
        ]
    return es


def row(x, d, fall):
    c, out = 1, []
    for i in range(d + 1):
        out.append((-1) ** i * c if fall else c)
        c, rem = divmod(c * (max(0, x - i) if fall else x + i + 1), i + 1)
        assert rem == 0 and c == comb(x if fall else x + i + 1, i + 1)
    return out


def sweep(xs, fault=""):
    w, odd = divmod(sum(xs), 2)
    if len(xs) < 2 or (odd and fault != "parity"):
        return int(not sum(xs))
    d = len(xs) - 2 + (fault == "degree")
    (left, right), loads = split(xs)
    a = [
        (max(0, w - q), c if q <= w - (fault == "edge") or fault == "clip" else 0)
        for q, c in events(left, fault)
    ]
    b = events(right, fault)
    assert [len(a), len(b)] == loads
    if fault == "dedup":
        b = list(set(b))
    if fault != "left":
        a.sort(key=lambda e: e[0])
    if fault != "right":
        b.sort(key=lambda e: e[0])
    m, j, acc = [0] * (d + 1), 0, 0
    for h, (x, c) in enumerate(a):
        while j < len(b) and b[j][0] <= x - (fault == "strict"):
            q, f = b[j]
            v = row(q, d, True)
            m = [u + f * (abs(z) if fault == "sign" else z) for u, z in zip(m, v)]
            j += 1
        if fault == "fuel" and h + j + 1 == sum(loads):
            break
        v = row(x, d, False)
        acc += c * sum(u * z for u, z in zip(m, v if fault == "index" else v[::-1]))
    return acc


N = 2**70
base = list(range(1, 10))
cases = {
    "empty": [],
    "zero": [0],
    "lone": [7],
    "pair": [1, 3],
    "double": [2, 2],
    "below": base + [17],
    "under": base + [18],
    "edge": base + [19],
    "above": base + [21],
    "odd": base + [20],
    "tie8": list(range(25, 41, 2)),
    "tie9": list(range(44, 53)),
    "odd9": list(range(44, 52)) + [53],
    "tie12": [46, 46, 46, 47, 47, 47, 48, 48, 49, 49, 50, 53],
    "cross12": [46, 46, 46, 47, 47, 47, 48, 48, 49, 50, 50, 52],
    "padded": [0, 19, 1, 9, 2, 8, 3, 7, 4, 6, 5, 0],
    "near": list(range(25, 33)) + [226],
    "sat": list(range(25, 33)) + [228],
    "over": list(range(25, 33)) + [230],
    "wild": [1, 2, 4, 8, 16, 32, 64, 128, N, N + 3],
    "cluster": [N + i for i in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10)],
    "repeat": [N + i for i in (0, 1, 2, 3, 1, 0, 4, 1, 2, 3, 0, 7)],
}

margins = [
    ([], 0),
    ([0, 0], 0),
    ([0, 2, 0, 5, 3], 4),
    ([2, 2, 2], 3),
    ([1, 2, 3], 6),
    ([N, N + 1, N + 2, N + 3, 0, 1, 2], 2 * N + 1),
]


@cache
def paths(r, xs):
    if not xs:
        return int(r == 0)
    x = xs[0]
    return sum(paths(r + x - 2 * i, xs[1:]) for i in range(min(r, x) + 1))


def check():
    checks = Counter()
    for p in range(9):
        for xs in combinations_with_replacement(range(6), p):
            assert degree(xs) == paths(0, xs) == sweep(xs)
            profile(xs)
            profile(xs, True)
            checks["small"] += 1
            if p > 5 or 5 in xs:
                continue
            direct = Counter(map(sum, product(*(range(x + 1) for x in xs))))
            for a in range(sum(xs) + 1):
                b = sum(xs) - a
                assert 0 < direct[a] == compositions(xs, a) == degree((a,) + xs + (b,))
                checks["tables"] += 1
            for r in range(9):
                for s in range(r + 1):
                    b = r + sum(xs) - 2 * s
                    if b >= 0:
                        assert paths(r, xs + (b,)) == direct[s]
                        checks["bridge"] += 1
    for p in range(1, 15):
        for boundaries in product((0, 1), repeat=p - 1):
            xs = tuple(accumulate((1, *boundaries)))
            profile(xs)
            profile(xs, True)
            checks["ordered multiplicities"] += 1
    assert paths(0, (1, 1, 0)) == 1 < compositions((1, 1), 1) == 2  # omit s <= r
    assert degree([2, 5, 3, 6]) == degree([4, 2, 5, 3]) == 3 < compositions([2, 5, 3], 4) == 11
    # The two largest weights in wild cancel to a single small coefficient.
    poly = [1]
    for x in cases["wild"][:-2]:
        row_values = [0] * (len(poly) + x)
        for i, c in enumerate(poly):
            for j in range(x + 1):
                row_values[i + j] += c
        poly = row_values
    assert poly[129] == degree(cases["wild"]) == 9845549
    print(dict(checks))
    print("case p sum work traffic charge route old-charge old-route degree")
    for name, xs in cases.items():
        ys = list(filter(bool, xs))
        d = degree(xs)
        assert sweep(xs) == sweep(ys) == d
        w, t, _, cost, route = profile(ys)
        _, _, _, old, prev = profile(ys, True)
        print(name, len(ys), sum(ys), w, t, cost, route, old, prev, d)
    for xs, a in margins:
        b = sum(xs) - a
        assert 0 < compositions(xs, a) == degree([a, *xs, b]) == sweep([a, *xs, b])
        print("margin", xs, a, b, compositions(xs, a))
    for fault in "step mult strict clip edge sign index degree parity left right dedup fuel".split():
        bad = [
            (name, degree(xs), max(0, sweep(xs, fault)))
            for name, xs in cases.items()
            if profile(list(filter(bool, xs)), True)[4] == "meet" and len(xs) > 1
        ]
        hits = [r for r in bad if r[1] != r[2]]
        assert hits, fault
        print("fault", fault, len(hits), hits[0])
def guards(old=False):
    print(
        """import ThreeGlobal.ExchangeLRMeetBound
import ThreeGlobal.ExchangeLRMarginsAction
import ThreeGlobal.ExchangeLRPlan
namespace LRMeet
open ThreePlane.Compute ThreePlane.Compute.LR
private def check (xs : List Nat) (w t g c d : Nat) : Bool :=
  let u := xs.filter (fun x => decide (0 < x))
  Signed.work u == w && Signed.MITM.traffic u == t && Signed.MITM.splitCharge u == g &&
    Signed.MITM.cost u == c && Signed.MITM.meet xs == d && Signed.MITM.adaptive xs == d &&
    Plan.solve xs == d"""
    )
    for name, xs in cases.items():
        w, t, g, c, route = profile(list(filter(bool, xs)), old)
        print(f"#guard check {xs} {w} {t} {g} {c} {degree(xs)} -- {name} {route}")
    print("#guard Signed.MITM.atCenter [2,2] 3 0 == (-1 : Int)")
    print("#guard Signed.MITM.request 2 (3,-4) == (0,0)")
    print("#guard Signed.MITM.request 2 (2,-4) == (0,-4)")
    if not old:
        print("#guard Signed.MITM.falling 2 5 == #[1,-2,1,0,0]")
        print("#guard Signed.MITM.rising 3 5 == #[1,4,10,20,35]")
    a, b = [(2, -3), (5, -1), (2, 4), (0, 2)], [(5, -2), (2, 4), (2, -3), (0, 3), (6, 7)]
    for d in (0, 4):
        z = sum(c * f * comb(x - q + d, d) for x, c in a for q, f in b if q <= x)
        print(f"#guard Signed.MITM.evaluate {d} {a} {b} == ({z} : Int)")
    for xs, a in margins:
        b, d = sum(xs) - a, compositions(xs, a)
        levels = "[]" if d == 1 else f"[({d},1)]"
        print(f"#guard algorithm 2 {a+b} (Margins.labels {xs} {a} {b}) == .positive {d} {levels}")
    print("#guard algorithm 2 3 (Margins.labels [2,1] 1 1) == .invalid (.area 5 6)")
    xs = cases["edge"]
    rows = [[x + i, i] for i, x in enumerate(xs, 1)]
    d = degree(xs)
    print(f"#guard algorithm 2 87 {rows} == .positive {d} [({d},1)]")
    print(f"#guard algorithm 32 2 ({xs}.map fun x => List.replicate x 1) == .positive {d} [({d},1)]")
    print("end LRMeet")
    print('run_cmd Lean.logInfo "Matched LR split sweep controls"')


if __name__ == "__main__":
    if sys.argv[1:] in (["--guards"], ["--guards-old"]):
        guards(sys.argv[1] == "--guards-old")
    else:
        assert not sys.argv[1:], "use --guards, --guards-old, or no arguments"
        check()

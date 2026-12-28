"""Exact local checks. Run python -B checks/verify_lr_signed.py without -O."""
from bisect import bisect_right
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from random import Random


def grouped(d):
    """Independent product expansion at the middle coefficient."""
    n, s = len(d), sum(d)
    if s % 2:
        return 0
    if n <= 1:
        return int(s == 0)
    rows = [[(i * (a + 1), (-1)**i * comb(m, i)) for i in range(m + 1)]
            for a, m in Counter(d).items()]
    ans = 0
    for t in product(*rows):
        j = s // 2 - sum(shift for shift, _ in t)
        if j >= 0:
            ans += prod(c for _, c in t) * comb(j + n - 2, n - 2)
    return ans


def check_sweep(d, target):
    """Mirror the traversal only for checking its bookkeeping and bounds."""
    n, s = len(d), sum(d)
    if not n or s % 2:
        return
    blocks = sorted(Counter(d).items())
    work = prod(m + 1 for _, m in blocks)
    k, N = max(0, n - 2), s + n + 2
    calls = edges = 0

    def visit(j, x, remaining):
        nonlocal calls, edges
        assert abs(x) <= s + n
        if j == len(blocks):
            calls += 1
            if n == 1:
                return int(x == 0)
            if x < 0:
                return 0
            numerator = prod(range(x + 1, x + k + 1))
            denominator = factorial(k)
            assert denominator <= numerator <= N**k
            assert numerator % denominator == 0
            return numerator // denominator
        a, m = blocks[j]
        c = sign = 1
        total = 0
        for i in range(m + 1):
            edges += 1
            assert c == comb(m, i)
            total += sign * c * visit(j + 1, x, remaining - m)
            assert abs(total) <= 2**remaining * N**k
            assert c * (m - i) <= n * 2**n
            c, rem = divmod(c * (m - i), i + 1)
            assert rem == 0
            sign = -sign
            x -= a + 1
            assert abs(x) <= 2*N
        return total

    assert visit(0, s // 2, n) == target
    assert calls == work <= 2**n
    assert edges <= 2*work - 2


def direct(d):
    """Enumerate every gap transition. Small cases only."""
    counts = Counter({0: 1})
    for a in d:
        nxt = Counter()
        for r, c in counts.items():
            for x in range(abs(r - a), r + a + 1, 2):
                nxt[x] += c
        counts = nxt
    return counts


def differences(v):
    c = []
    while v:
        c.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    while c and c[-1] == 0:
        c.pop()
    return c


def partial(c, t):
    # Sum the first t entries of a Newton interpolation row.
    return sum(v * comb(t, j) for j, v in enumerate(c, 1))


class Fusion:
    """A gap row stored on integer intervals, independent of grouped()."""
    def __init__(self, area, cuts, pieces):
        self.area, self.cuts, self.pieces = area, cuts, pieces
        self.totals = [0]
        for l, h, c in zip(cuts, cuts[1:], pieces):
            self.totals.append(self.totals[-1] + partial(c, h - l))

    def prefix(self, i):
        if i < 0:
            return 0
        if i >= self.cuts[-1]:
            return self.totals[-1]
        k = bisect_right(self.cuts, i) - 1
        return self.totals[k] + partial(self.pieces[k], i + 1 - self.cuts[k])

    def entry(self, gap):
        if (gap - self.area) % 2:
            return 0
        i = gap // 2
        return self.prefix(i) - self.prefix(i - 1)

    def adjoin(self, a, degree):
        area = self.area + a
        p, stop = area % 2, area // 2 + 1

        def value(i):
            x = 2 * i + p
            return self.prefix((x + a) // 2) - self.prefix(abs(x - a) // 2 - 1)

        # Break at x >= a and at every crossing of an old prefix boundary.
        cuts = {0, stop, (a - p + 1) // 2}
        for h in self.cuts:
            cuts.update([h - (p + a) // 2,
                         h - (p - a) // 2 + 1,
                         (a - p) // 2 - h])
        cuts = sorted(x for x in cuts if 0 <= x <= stop)
        pieces = []
        for l, h in zip(cuts, cuts[1:]):
            c = differences([value(i) for i in range(l, min(l + degree + 1, h))])
            for i in {(l + h) // 2, h - 1}:
                assert sum(b * comb(i - l, j) for j, b in enumerate(c)) == value(i)
            pieces.append(c)
        return Fusion(area, cuts, pieces)


def fusion(d):
    row = Fusion(0, [0, 1], [[1]])
    for stage, a in enumerate(d, 1):
        row = row.adjoin(a, stage)
    return row


def check(d, small=False, show=False):
    row = fusion(d)
    answer = row.entry(0)
    assert answer == grouped(d) == grouped([x for x in d if x]), (d, answer)
    check_sweep(d, answer)
    if small:
        oracle = direct(d)
        assert all(row.entry(i) == oracle[i] for i in range(sum(d) + 3)), d
    if show:
        w = prod(m + 1 for a, m in Counter(d).items() if a)
        print(f"{dict(Counter(d))}   S={sum(d)}   W={w}   degree={answer}")
    return answer


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    ns = 0
    for n in range(8):
        for d in combinations_with_replacement(range(7), n):
            check(d, small=True)
            ns += 1
    print("Small multisets verified against every gap:", ns)
    rng = Random(841900)
    for _ in range(128):
        check([rng.randrange(17) for _ in range(rng.randrange(1, 12))], small=True)
    print("Extra ordered small cases verified against every gap: 128")
    A, B = 10**12, 7 * 10**11
    rows = [(A + 1, 1), (B + 2, 2), (2*A + 3, 3), (A + 4, 4), (B + 5, 5)]
    m = 2*A + B + 15
    assert all(0 <= q <= p <= m for p, q in rows)
    assert sum(p + q for p, q in rows) == 2*m
    assert check([p - q for p, q in rows], show=True) == (B + 1)*(B + 2)//2
    check([A + 7, 2*A + 2, 3*A + 5, 4*A + 4, 5*A + 9, 6*A + 3], show=True)
    C = 10**18
    check([C + 1]*8 + [2*C + 3]*6 + [3*C + 5]*6, show=True)
    assert check([5*A, A, A, A, A], show=True) == 0
    assert check([4*A, A, A, A, A], show=True) == 1
    for _ in range(64):
        d = [rng.getrandbits(80) for _ in range(rng.randrange(5, 10))]
        d[0] += sum(d) % 2
        v = check(d)
        rng.shuffle(d)
        assert check(d + [0]) == v
    print("Even-total 80-bit cases and shuffled versions with a zero gap: 64 pairs")

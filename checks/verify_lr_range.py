"""Partition zeta, row restrictions and batched strips. Python 3.8+, stdlib only.

Run python -B checks/verify_lr_range.py. No project imports or Lean invocation.
The reference tests containment and interlacing directly. The second method
counts visits, table reads and exact natural subtractions as it runs.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb


def inside(x, t):
    return all(a <= b for a, b in zip(x, t))


def across(x, z):
    return inside(x, z) and all(x[i] >= z[i + 1] for i in range(len(z) - 1))


def direct(data, z):
    return sum(weight for x, weight in data.items() if across(x, z))


class Box:
    def __init__(self, k, m):
        self.k, self.m = k, m
        self.parts = sorted((x[::-1] for x in combinations_with_replacement(range(m + 1), k)),
                            key=sum)
        self.layers = defaultdict(list)
        for x in self.parts:
            self.layers[sum(x)].append(x)
        assert len(self.parts) == comb(k + m, k)

    def zeta(self, data, check_passes=False):
        """One top-to-bottom pass per row. Predecessors must already exist."""
        visits = 0
        base = data
        mass = sum(data.values())
        for i in range(self.k):
            out = {}
            for z in self.parts:
                visits += 1
                value = base.get(z, 0)
                below = z[i + 1] if i + 1 < self.k else 0
                if below < z[i]:
                    y = z[:i] + (z[i] - 1,) + z[i + 1:]
                    assert sum(y) + 1 == sum(z)
                    value += out[y]
                assert 0 <= value <= mass
                out[z] = value
                if check_passes:
                    expected = sum(w for x, w in data.items()
                                   if x[i + 1:] == z[i + 1:] and inside(x, z))
                    assert value == expected, (self.k, self.m, i, z, expected, value)
            base = out
        assert visits == self.k * comb(self.k + self.m, self.k)
        assert base.get((self.m,) * self.k, 0) == mass
        return base, visits

    def query(self, table, z):
        lower = z[1:] + (0, 0)
        rows = tuple((i, lower[i]) for i in range(self.k) if lower[i] > lower[i + 1])
        assert len(rows) == len(set(z[1:]) - {0}) <= min(max(self.k - 1, 0), self.m)
        value, reads, subs = differences(table, z, rows)
        assert reads + subs <= 2 ** min(self.k, self.m + 1)
        return value, reads + subs


def differences(table, upper, rows):
    """Allow any list of (row, positive lower bound) pairs, including repeats."""
    reads = subs = 0

    def visit(t, j):
        nonlocal reads, subs
        if j == len(rows):
            reads += 1
            if t:
                return table[t]  # A malformed suffix cap must not silently default to zero.
            return table.get((), 0)  # No passes at height zero.
        i, lower = rows[j]
        assert 0 <= i < len(t) and lower > 0
        smaller = t[:i] + tuple(min(v, lower - 1) for v in t[i:])
        a = visit(t, j + 1)
        b = visit(smaller, j + 1)
        assert 0 <= b <= a, (upper, rows, j, t, a, b)
        subs += 1
        return a - b

    value = visit(upper, 0)
    assert reads == 2 ** len(rows) and subs == reads - 1
    return value, reads, subs


def restrictions(box):
    """Cover arbitrary lower vectors in small boxes, plus lists with repeated rows."""
    k, m = box.k, box.m
    for lower in product(range(m + 1), repeat=k):
        yield tuple((i, a) for i, a in enumerate(lower) if a)
    if k and m:
        rows = tuple((i, m) for i in reversed(range(k)))
        yield rows + rows[:1]
        yield ((0, 1), (0, m), (0, 1))


def small(box, stats):
    # Spaced unit bits encode labels separately. The oracle intersects sets of
    # labels using bitwise AND, without clipping, differences or prefix sums.
    tags = {x: 1 << (i * (box.k + 2)) for i, x in enumerate(box.parts)}
    table, visits = box.zeta(tags, check_passes=True)
    stats["intermediate zeta entries"] += visits
    uppers = {t: sum(bit for x, bit in tags.items() if inside(x, t)) for t in box.parts}
    assert table == uppers
    lowers = {(i, a): sum(bit for x, bit in tags.items() if x[i] >= a)
              for i in range(box.k) for a in range(1, box.m + 1)}
    for rows in restrictions(box):
        for t, mask in uppers.items():
            for row in rows:
                mask &= lowers[row]
            actual = differences(table, t, rows)[0]
            assert actual == mask, (box.k, box.m, rows, t, mask, actual)
            stats["independent upper and lower queries"] += 1
    for z in box.parts:
        assert box.query(table, z)[0] == direct(tags, z)
        stats["dense interlacing queries"] += 1
    # Each grade, including an absent one. Keep other grades nonzero in f.
    f = {x: (2 ** 100 + i ** 3 if i % 5 else 0) for i, x in enumerate(box.parts, 1)}
    for area in range(box.k * box.m + 2):
        data = {x: f[x] for x in box.layers[area]}
        table, _ = box.zeta(data)
        for z in box.parts:
            expected = sum(w for x, w in f.items() if sum(x) == area and across(x, z))
            assert box.query(table, z)[0] == expected, (box.k, box.m, area, z)
            stats["graded interlacing queries"] += 1
    stats["small rectangles"] += 1


def batch(box, f, area, target, plan):
    """Check every requested output and price both plans, even on a tie."""
    src = box.layers[area]
    zs = box.layers[target]
    a, b = len(src), len(zs)
    data = {x: f.get(x, 0) for x in src}
    width = comb(max(box.k - 1, 0) + box.m, max(box.k - 1, 0))
    assert max(a, b) <= width
    assert sum(data.values()) <= width * max(data.values(), default=0)
    scan = a * b
    reserve = a + box.k * comb(box.k + box.m, box.k) + b * 2 ** min(box.k, box.m + 1)
    assert (scan > reserve) - (scan < reserve) == plan, (scan, reserve, plan)
    table, visits = box.zeta(data)
    spent = a + visits
    answer = {}
    for z in zs:
        value, steps = box.query(table, z)
        spent += steps
        reference = direct(data, z)
        assert value == reference, (box.k, box.m, area, z, value, reference)
        answer[z] = reference if scan <= reserve else value
    assert spent <= reserve
    cap = min(width ** 2, width + visits + width * 2 ** min(box.k, box.m + 1))
    assert min(scan, reserve) <= cap
    name = {-1: "scan", 0: "scan on tie", 1: "table"}[plan]
    print(f"{box.k}x{box.m} grades {area}->{target}, {a}x{b} pairs, choose {name}, "
          f"scan {scan}, table reserve {reserve}, observed table units {spent}")
    return answer, min(scan, reserve)


def tableaux21(x, z):
    """Classical skew LR tableaux of content (2,1), independent of strips."""
    if not inside(x, z):
        return 0
    cells = [(i, c) for i in range(len(z)) for c in reversed(range(x[i], z[i]))]
    assert len(cells) == 3
    count = 0
    for word in [(1, 1, 2), (1, 2, 1)]:
        labels = dict(zip(cells, word))
        count += all(labels.get((i, c - 1), 0) <= a and labels.get((i - 1, c), 0) < a
                     for (i, c), a in labels.items())
    return count


def weights(box):
    return {x: (2 ** 96 + i if i % 7 else 0) for i, x in enumerate(box.parts)}


def wide():
    # plan = 1 for strict table wins, -1 for strict scan wins, 0 on a genuine tie.
    box = Box(3, 53)
    batch(box, weights(box), 50, 72, 0)
    box = Box(10, 7)  # The min(k, m + 1) refinement changes this decision.
    batch(box, weights(box), 34, 35, 1)
    box = Box(3, 60)
    f = weights(box)
    batch(box, f, 89, 90, 1)
    batch(box, f, 89, 149, -1)

    # A non-row multiplier. Both children and both parent lifts select a
    # table, even for the width-zero strip. Compare to literal LR tableaux.
    base = {x: f[x] for x in box.layers[87]}
    one, c1 = batch(box, base, 87, 88, 1)
    zero, c0 = batch(box, base, 87, 87, 1)
    assert zero == base
    pos, cp = batch(box, one, 88, 90, 1)
    neg, cn = batch(box, zero, 87, 90, 1)
    for z in box.layers[90]:
        expected = sum(w * tableaux21(x, z) for x, w in base.items())
        assert pos[z] - neg[z] == expected, (z, pos[z], neg[z], expected)
    charge = c1 + c0 + cp + cn + 2 * len(pos)
    assert charge == 494779
    print(len(pos), "signed (2,1) outputs checked against tableaux, charge", charge)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for k, m in list(product(range(5), repeat=2)) + [(2, 7), (5, 2), (6, 2), (9, 1)]:
        small(Box(k, m), stats)
    for name, count in stats.items():
        print(count, name)
    wide()
    print("All range checks passed.")


if __name__ == "__main__":
    main()

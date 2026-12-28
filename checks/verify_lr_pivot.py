"""Independent checks for the pivot formula, equality criterion and live width.

Run python -B checks/verify_lr_pivot.py with assertions enabled.
The oracle counts chains of two-row skew tableaux in a rectangle and
traces their intermediate shapes backwards. Only the standard library
is used. No project modules, Lean processes or data files are needed.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from random import Random


def kernel(n, x):
    """The denominator depends on the full number of non-pivot labels."""
    assert n >= 1
    if n == 1:
        return int(x == 0)
    return 0 if x < 0 else comb(x + n - 2, n - 2)


def diff(n, gaps, h):
    """Include each shift once per occurrence, including repeated zeros."""
    def visit(i, x):
        if x < 0 or i == len(gaps):
            return kernel(n, x)
        return visit(i + 1, x) - visit(i + 1, x - gaps[i] - 1)

    return visit(0, h)


def chains(contents):
    """Count skew fillings and recover the actual live gaps at every cut.

    A ballot filling with p ones and q twos puts every two at the
    right end of the bottom row. Writing j for the bottom ones, the
    top adds p-j boxes, so it must add at least q. The bottom ones
    must all fit under the old top row. Both new rows must fit in
    the final rectangle. These bounds also work for huge labels when
    the first one nearly fills the top row.
    """
    side = sum(p + q for p, q in contents) // 2
    counts = {(0, 0): 1}
    history = []
    for p, q in contents:
        assert p >= q >= 0
        parents = defaultdict(list)
        nxt = Counter()
        for (x, y), multiplicity in counts.items():
            lo = max(0, x + p - side)
            hi = min(p - q, x - y, side - y - q)
            for j in range(lo, hi + 1):
                shape = x + p - j, y + q + j
                nxt[shape] += multiplicity
                parents[shape].append((x, y))
        counts = nxt
        history.append(parents)

    rectangle = side, side
    answer = counts.get(rectangle, 0)
    live = {rectangle} if answer else set()
    cuts = [{0} if answer else set()]
    for parents in reversed(history):
        live = {parent for shape in live for parent in parents[shape]}
        gaps = {x - y for x, y in live}
        assert len(gaps) == len(live)  # Fixed prefix area determines the shape.
        cuts.append(gaps)
    return answer, cuts[::-1]


def band(left, right):
    """Return the base and size of the predicted parity interval."""
    a, b = sum(left), sum(right)
    lo = max(a % 2, 2 * max(left, default=0) - a, 2 * max(right, default=0) - b)
    size = max(0, min(a, b) + 2 - lo) // 2 if a % 2 == b % 2 else 0
    return lo, size


def check_bound(a, tail, h, answer, stats):
    """Compare the sharp bound directly with the skew count for any pivot.

    Fuse the tail from zero. Its first step has no contraction. The
    remaining contractions must sum to h, giving a weak composition.
    Placing all h on one step tests each tail gap, including the first
    gap via the second step. The maximum assumption is unnecessary.
    """
    assert len(tail) >= 2 and h >= 0 and sum(tail) == a + 2 * h
    limit = comb(h + len(tail) - 2, len(tail) - 2)
    assert 0 <= answer <= limit, (a, tail, h, answer, limit)
    assert (answer == limit) == (min(tail) >= h), (a, tail, h, answer, limit)
    kind = "maximum" if a >= max(tail) else "nonmaximum"
    result = "sharp" if answer == limit else "strict"
    stats[f"{kind} pivot, {result}"] += 1
    if 0 < answer < limit:
        stats["positive strict cases"] += 1


def check_pivot(a, tail, answer, stats, expand=True):
    assert tail and (sum(tail) - a) % 2 == 0
    h = (sum(tail) - a) // 2
    n = len(tail)
    if h >= 0 and n >= 2:
        check_bound(a, tail, h, answer, stats)
    if not expand:
        return
    assert diff(n, tail, h) == answer, (a, tail, h, answer)
    if h < 0:
        assert answer == 0
        stats["negative slack"] += 1
        return
    active = tuple(b for b in tail if b < h)
    actual = diff(n, active, h)
    assert actual == answer, (a, tail, h, active, actual, answer)
    stats["pivot identities"] += 1
    if n == 1:
        assert actual == int(a == tail[0])
        stats["single tail"] += 1
    elif not active:
        assert answer == comb(h + n - 2, n - 2)
        stats["binomial chamber"] += 1
    if h and h in tail and h - 1 in active:
        stats["both sides of cutoff"] += 1
    if len(active) >= 2 and len(set(active)) < len(active):
        stats["repeated shifts"] += 1


def check(contents, stats, expand_all=True):
    gaps = tuple(p - q for p, q in contents)
    answer, cuts = chains(contents)
    total = sum(gaps)
    width = max(map(len, cuts))
    cap = max(0, total // 2 + 1 - max(gaps, default=0))
    assert width <= cap, (contents, width, cap)
    for i, live in enumerate(cuts):
        base, size = band(gaps[:i], gaps[i:])
        assert len(live) == size and all(
            base <= r < base + 2 * size and (r - base) % 2 == 0 for r in live
        ), (contents, i, live, base, size)
    stats["ordered inputs"] += 1
    stats["live cuts"] += len(cuts)
    if width == cap and width > 1:
        stats["sharp widths above one"] += 1
    if total % 2:
        assert answer == width == 0
        stats["odd totals"] += 1
    elif len(gaps) < 2:
        assert answer == int(total == 0)
    else:
        for i, a in enumerate(gaps):
            check_pivot(a, gaps[:i] + gaps[i + 1:], answer, stats, expand_all or i == 0)
    return answer, width


def directed(stats):
    # The first case crosses the strict threshold with h=3.
    for gaps, expected in (
        ((7, 2, 3, 3, 5), 9),
        ((3, 3, 3, 3), 4),
        ((0, 1, 1, 1, 1, 0), 2),
        ((11, 2, 4, 5), 1),
        ((13, 2, 4, 5), 0),
        ((2, 6), 0),
        ((0, 0), 1),
    ):
        contents = tuple((a + i, i) for i, a in enumerate(gaps))
        assert check(contents, stats)[0] == expected
    for a in (0, 1, 2, 13, 77):
        assert check(((a, 0),) * 4, stats) == (a + 1, a + 1)

    # Preserve the slack while moving one tail gap just below h. The
    # answer then misses the bound by exactly one, even at a tied maximum.
    for n in (2, 3, 4, 7, 10):
        for h in (1, 2, 7):
            a = (n - 2) * h + 3
            rest = (h,) * (n - 2) + (h + 3,)
            limit = comb(h + n - 2, n - 2)
            for loss in (0, 1):
                gaps = (a - loss, h - loss) + rest
                assert check(tuple((b, 0) for b in gaps), stats)[0] == limit - loss


def large(stats):
    # Keep the oracle's top-row room small while forcing multiword arithmetic.
    rng = Random(83041)
    big = tuple(rng.getrandbits(160) + 2**160 for _ in range(32))
    h = 41
    for small in ((), (2, 7, 40)):
        tail = big[:11] + small + big[11:]
        a = sum(tail) - 2 * h
        gaps = (a,) + tail
        assert len(set(gaps)) == len(gaps)
        assert tuple(b for b in tail if b < h) == small
        # Test the bound at every pivot. Expand only the sparse one here.
        answer, width = check(tuple((b, 0) for b in gaps), stats, expand_all=False)
        assert width == h + 1 and answer > 2**64
        print(len(gaps), "distinct gaps,", len(small), "active shifts, width", width,
              "count", answer)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for n in range(7):
        for gaps in product(range(5), repeat=n):
            check(tuple((a, 0) for a in gaps), stats)
    rng = Random(492015)
    for _ in range(384):
        gaps = tuple(rng.randrange(15) for _ in range(rng.randrange(2, 12)))
        diagonals = tuple(rng.randrange(9) for _ in gaps)
        lifted = tuple((a + q, q) for a, q in zip(gaps, diagonals))
        plain = tuple((a, 0) for a in gaps)
        assert check(lifted, stats) == check(plain, stats)
    directed(stats)
    large(stats)
    for kind in ("maximum", "nonmaximum"):
        assert stats[f"{kind} pivot, sharp"] and stats[f"{kind} pivot, strict"]
    for name, value in stats.items():
        print(value, name)
    print("All pivot and live-width checks passed.")


if __name__ == "__main__":
    main()

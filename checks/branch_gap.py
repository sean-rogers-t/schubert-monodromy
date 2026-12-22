"""Exact finite checks for BranchGap.md and the distinguished row in Gap/Bound.lean.

Run python -B checks/branch_gap.py. Enumerate each partition T in a 6 by 6
box and each decreasing content b of size |T|-1, with at most nine positive
parts, each at most six. Include every corresponding two-slot comparison
with 2 <= k,m <= 6. This check uses only integer counts of horizontal strips.
"""

from collections import Counter
from functools import cache, lru_cache
from itertools import product, zip_longest


def partitions(size, width, height):
    """Weakly decreasing positive parts, with no trailing zero rows."""
    if size == 0:
        yield ()
    elif size <= width * height:
        for first in range(1, min(width, size) + 1):
            for rest in partitions(size - first, first, height - 1):
                yield (first,) + rest


@cache
def removals(shape, size):
    """Remove a horizontal strip. Return the predecessor and rows touched."""
    if not shape or size > shape[0]:
        return ()
    caps = [a - b for a, b in zip(shape, shape[1:] + (0,))]
    result = []
    for strip in product(*(range(min(c, size) + 1) for c in caps)):
        if sum(strip) == size:
            prev = tuple(a - n for a, n in zip(shape, strip) if a > n)
            result.append((prev, len(strip) - strip.count(0)))
    return tuple(result)


# Bound the two larger caches so the check can run alongside a Lean build.
@lru_cache(maxsize=32768)
def ordinary(shape, b):
    """K(shape,b) by the final letter of the tableau."""
    if not b:
        return int(not shape)
    return sum(ordinary(prev, b[:-1]) for prev, _ in removals(shape, b[-1]))


@lru_cache(maxsize=16384)
def marked(shape, b):
    """F(shape,b) enlarges one strip and marks a touched row below its first."""
    if not b:
        return 0
    earlier = sum(marked(prev, b[:-1]) for prev, _ in removals(shape, b[-1]))
    last = sum((rows - 1) * ordinary(prev, b[:-1])
               for prev, rows in removals(shape, b[-1] + 1))
    return earlier + last


def chi(shape, b):
    return ordinary(shape, b + (1,)) - marked(shape, b)


def delete_corner(shape, i):
    row = shape[i]
    return shape[:i] + ((row - 1,) if row > 1 else ()) + shape[i + 1:]


def check_shape(shape, b, counts):
    """Check dominance, the common upper factor, and every permitted corner."""
    counts["instances"] += 1
    h, f = ordinary(shape, b + (1,)), marked(shape, b)
    value = h - f
    diff = 0
    prefixes = []
    for row, part in zip_longest(shape, b, fillvalue=0):
        diff += row - part
        prefixes.append(diff)
    assert diff == 1
    if min(prefixes) < 0:
        counts["failed dominance"] += 1
        assert h == f == 0, (shape, b, h, f)
    elif 0 not in prefixes:
        counts["strict"] += 1
        assert value <= 1, (shape, b, value)
    else:
        counts["saturated"] += 1
        p = max(j + 1 for j, v in enumerate(prefixes) if v == 0)
        assert p <= len(b)
        top = ordinary(shape[:p], b[:p])
        counts["multiple upper fillings"] += top > 1
        lower = chi(shape[p:], b[p:])
        assert top > 0 and lower <= 1 and value == top * lower, (shape, b, p)

    # After rotating the complement, Lean row l becomes i = k-1-l here.
    # Prefix with cutoff l requires strict dominance from length i+1 onward.
    for i, row in enumerate(shape):
        if i + 1 < len(shape) and shape[i + 1] == row:
            continue
        if min(prefixes[i:]) > 0:
            counts["corners"] += 1
            assert value <= ordinary(delete_corner(shape, i), b), (shape, b, i)
    return value, min(prefixes) >= 0


def degree(rect, a):
    return ordinary(rect, tuple(sorted((t for t in a if t), reverse=True)))


def pencil(rect, a, i):
    """Compute genus and branch count directly from BGen.g and BGen.half."""
    b = a[:i] + (a[i] - 1,) + a[i + 1:]
    h = degree(rect, b + (1,))
    q = [degree(rect, b[:j] + (t + 1,) + b[j + 1:]) for j, t in enumerate(b)]
    common = (len(b) - len(rect)) * h - sum(q)
    return 1 + common, 2 * (common + q[i])


def check_pair(k, m, x, y, b, shape, value, dominates, counts):
    """Compute the degree loss independently from the two rectangle degrees."""
    rect = (m,) * k
    a = (x, y) + b
    assert 1 <= y < x <= m and sum(a) == k * m and max(a) <= m
    d = degree(rect, a)
    delta = d - degree(rect, (x + 1, y - 1) + b)
    gx, bx = pencil(rect, a, 0)
    gy, by = pencil(rect, a, 1)
    case = (k, m, a, d, delta, gx, gy, bx, by, value)
    assert d > 0 and delta == ordinary(delete_corner(shape, k - 1), b), case
    assert dominates == (delta > 0) and value <= 1, case
    assert gx >= gy >= 0 and gx - gy == delta - value >= delta - 1, case
    assert bx - by == 2 * (gx - gy) >= 2 * (delta - 1), case
    assert (bx > by) == (delta >= 2), case
    counts["pairs"] += 1
    counts["x=m"] += x == m
    counts["stationary full width"] += m in b
    counts["y=1"] += y == 1
    counts["x=y+1"] += x == y + 1
    counts["delta=0"] += delta == 0
    counts["delta=1"] += delta == 1
    counts["delta>=2"] += delta >= 2
    counts["sharp lower bound"] += value == 1


def check():
    # A saturated prefix can contribute twice for an arbitrary starting shape.
    assert chi((3, 2, 1, 1), (2, 2, 2)) == 2
    shapes, pairs = Counter(), Counter()
    for area in range(1, 37):
        contents = tuple(partitions(area - 1, 6, 9))
        for shape in partitions(area, 6, 6):
            k = len(shape)
            for b in contents:
                value, dominates = check_shape(shape, b, shapes)
                # Invert T = (m^(k-2), m-y, m-x+1). For k=2 more than
                # one width can give the same T. Check each allowed width.
                if k < 2:
                    continue
                for m in range(max(shape[-2] + 1, max(b, default=0)), 7):
                    if shape[:-2] == (m,) * (k - 2):
                        x, y = m + 1 - shape[-1], m - shape[-2]
                        check_pair(k, m, x, y, b, shape, value, dominates, pairs)
    print("Tableaux:", dict(shapes))
    print("Two-slot comparisons:", dict(pairs))
    print("All branch gap checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()

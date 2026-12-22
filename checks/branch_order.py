"""Exact horizontal-strip checks for the one-input order criterion.

Run python -B checks/branch_order.py, or add --large for k <= 6 and m <= 7.
Here x > y are two moving choices and c contains all the other conditions.
D = d - d_shift is the difference of ordinary rectangle degrees. The extra
bound g_x - g_y >= D - 1 is an experimental check, not a proof.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product


@cache
def extensions(m, shape, p):
    """A strip can reach at most the previous length of the row above."""
    caps = (m,) + shape[:-1]
    choices = [range(min(p, cap - old) + 1) for cap, old in zip(caps, shape)]
    return tuple((tuple(a + b for a, b in zip(shape, inc)), len(shape) - inc.count(0))
                 for inc in product(*choices) if sum(inc) == p)


@cache
def tables(k, m, parts):
    """Count ordinary trails and trails with one weighted enlarged strip.

    Apply the sizes in reverse order, sharing the tables for common suffixes.
    An enlarged strip contributes the number of rows it touches minus one.
    """
    if not parts:
        return {(0,) * k: 1}, {}
    p = parts[0]
    ordinary, excess = tables(k, m, parts[1:])
    new, extra = defaultdict(int), defaultdict(int)
    for shape, count in ordinary.items():
        for target, _ in extensions(m, shape, p):
            new[target] += count
        for target, rows in extensions(m, shape, p + 1):
            if rows > 1:
                extra[target] += count * (rows - 1)
    for shape, count in excess.items():
        for target, _ in extensions(m, shape, p):
            extra[target] += count
    return dict(new), dict(extra)


def degree(k, m, a):
    assert sum(a) == k * m
    if max(a) > m:
        return 0
    ordinary, _ = tables(k, m, tuple(sorted(p for p in a if p)))
    return ordinary.get((m,) * k, 0)


@cache
def genus(k, m, b):
    """Compare the excess formula with the ordinary-degree formula."""
    assert sum(b) + 1 == k * m
    ordinary, excess = tables(k, m, b)
    n = ordinary.get((m,) * (k - 1) + (m - 1,), 0)
    e = excess.get((m,) * k, 0)
    g = 1 - n + e
    raised = 0
    for p, multiplicity in Counter(b).items():
        j = b.index(p)
        raised += multiplicity * degree(k, m, b[:j] + (p + 1,) + b[j+1:])
    assert n == degree(k, m, b + (1,))
    assert g == 1 + (len(b) - k) * n - raised and g >= 0, (k, m, b)
    return g


def from_shape(k, m, start, c):
    """Compute D, N, E from a start one box short of filling with c.

    Reversing every trail and rotating its complement gives growth from
    the empty shape. D places the extra box in row one, N allows any row,
    and E enlarges a strip of c with its row weight.
    """
    assert len(start) == k and sum(start) + sum(c) + 1 == k * m
    assert start[0] < m
    ordinary, excess = tables(k, m, c)
    target = tuple(m - p for p in reversed(start))
    counts = []
    for j, width in enumerate(target):
        if width > (target[j+1] if j+1 < k else 0):
            smaller = target[:j] + (width - 1,) + target[j+1:]
            counts.append(ordinary.get(smaller, 0))
    return counts[-1], sum(counts), excess.get(target, 0)


def threshold(k, m, x, c):
    """Remove all full stationary strips. Sum the smallest n+1-r parts."""
    full = c.count(m)
    r, n = k - full, len(c) - full
    if r < 2 or n < r or (r == 2 and (x == m or n == 2)):
        return False
    return sum(c[:n+1-r]) > m - x


def compare(k, m, x, y, c):
    assert 1 <= y < x <= m and c == tuple(sorted(c))
    d = degree(k, m, (x, y) + c)
    shifted = degree(k, m, (x + 1, y - 1) + c)
    D = d - shifted
    gx = genus(k, m, tuple(sorted((x - 1, y) + c)))
    gy = genus(k, m, tuple(sorted((x, y - 1) + c)))
    gain = gx - gy
    case = (k, m, x, y, c, d, shifted, gx, gy)
    assert d >= 1 and D >= 0 and gain >= 0, case
    assert (gain > 0) == (D > 1) == threshold(k, m, x, c), case
    assert gain >= D - 1, case
    if k >= 2:
        start = (x - 1, y) + (0,) * (k - 2)
        direct, n, e = from_shape(k, m, start, c)
        assert D == direct and gain == e + direct - n, case
    return d, shifted, D, gy, gx


def examples():
    # Expected entries are d, d_shift, D, and the two genera in increasing order.
    cases = [
        (2, 5, 3, 2, (1, 4), (2, 2, 0, 0, 0)),
        (2, 3, 2, 1, (1, 2), (2, 1, 1, 0, 0)),
        (3, 2, 2, 1, (1, 1, 1), (2, 0, 2, 0, 1)),
        (3, 4, 3, 2, (1, 1, 2, 3), (7, 3, 4, 4, 7)),
    ]
    for k, m, x, y, c, expected in cases:
        result = compare(k, m, x, y, c)
        assert result == expected
        print(f"k={k} m={m} x={x} y={y} c={c}  (d,d_shift,D,g_y,g_x)={result}")

    # A three-row start breaks the proposed extension to arbitrary shapes.
    start, c = (2, 2, 1, 0), (2, 2, 2)
    D, n, e = from_shape(4, 3, start, c)
    assert (D, n, e) == (2, 2, 0) and e + D - n == 0
    print(f"Negative control k=4 m=3 start={start} c={c}  (D,N,E)={(D,n,e)}, gain=0")


def problems(total, cap):
    """Enumerate each multiset once in nondecreasing order."""
    if total == 0:
        yield ()
    for p in range(1, min(cap, total) + 1):
        for rest in problems(total - p, p):
            yield rest + (p,)


def check(max_k, max_m):
    examples()
    lists = strict = ties_zero = ties_one = 0
    for k, m in product(range(1, max_k + 1), range(1, max_m + 1)):
        for a in problems(k * m, m):
            lists += 1
            for y, x in combinations(sorted(set(a)), 2):
                c = list(a)
                c.remove(x)
                c.remove(y)
                _, _, D, gy, gx = compare(k, m, x, y, tuple(c))
                strict += gx > gy
                ties_zero += D == 0
                ties_one += D == 1
        # Tables for different rectangles need not coexist.
        tables.cache_clear()
        extensions.cache_clear()
        genus.cache_clear()
    pairs = strict + ties_zero + ties_one
    print(f"1 <= k <= {max_k}, 1 <= m <= {max_m}. {lists} multisets, "
          f"{pairs} distinct unequal size pairs.")
    print(f"{strict} strict, {ties_zero} ties at D=0, {ties_one} ties at D=1.")
    print("Degree, prefix threshold, genus and experimental lower bound checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="extend to k <= 6 and m <= 7")
    args = parser.parse_args()
    check(6, 7) if args.large else check(5, 5)

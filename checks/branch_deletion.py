"""Independent numerical check by deleting horizontal strips from a rectangle.

Run python -B checks/branch_deletion.py. For 1 <= k <= 7, 1 <= m <= 8,
k*m <= 25, enumerate the 3,763 multisets of positive parts at most m with
sum k*m. Compute ordinary degrees by recursively shrinking partitions.
Check the degree-one test, agreement of the canonical and genus formulas,
nonnegative genus, the positive-genus criterion after lowering one part,
the all-divisor branch count, monotonicity and the strictness criterion.

There are 12,325 choices of moving size up to repetitions, 95,283 pairs of
positions with unequal sizes counting repetitions, and 42 all-divisor cases.
Branch counts here come from canonical degree plus twice the cover degree.
These checks concern the numerical identities only.
"""

from collections import Counter
from functools import cache


def parts(total, cap):
    """Enumerate each multiset in nonincreasing order."""
    if not total:
        yield ()
        return
    for width in range(min(cap, total), 0, -1):
        for rest in parts(total - width, width):
            yield (width,) + rest


@cache
def peel(shape, n):
    """Delete n boxes, leaving each row at least as long as the next old row."""
    if not shape:
        return ((),) if n == 0 else ()
    head, tail = shape[0], shape[1:]
    lower = tail[0] if tail else 0
    return tuple(
        ((head - i,) if head > i else ()) + rest
        for i in range(min(head - lower, n) + 1)
        for rest in peel(tail, n - i)
    )


@cache
def count(shape, a):
    if not shape:
        return int(not a)
    if not a or a[0] > shape[0]:
        return 0
    return sum(count(smaller, a[1:]) for smaller in peel(shape, a[0]))


def degree(k, m, a):
    return count((m,) * k, tuple(sorted(filter(bool, a), reverse=True)))


def change(a, i, delta):
    return a[:i] + (a[i] + delta,) + a[i + 1:]


def invariants(k, m, b, d):
    """Keep any zero part in b when computing the length and the raised degrees."""
    h = degree(k, m, b + (1,))
    q = [degree(k, m, change(b, j, 1)) for j in range(len(b))]
    canonical = (len(b) - k - m) * h + sum((w - 1) * v for w, v in zip(b, q))
    g = 1 + (len(b) - k) * h - sum(q)
    B = canonical + 2 * d
    assert g >= 0 and canonical == 2 * g - 2, (k, m, b, d, g, canonical)

    r = k - b.count(m)
    n = sum(0 < w < m for w in b)
    positive = (r >= 3 and n >= r + 2) or (
        r == 2 and n >= 5 and not any(0 < w == m - 1 for w in b)
    )
    assert positive == (g > 0), (k, m, b, d, g, positive)
    return g, B


def check(k, m, a, tally, examples):
    tally["problems"] += 1
    d = degree(k, m, a)
    assert (d == 1) == (len(a) <= k + 1 or k <= 1 + a.count(m)), (k, m, a, d)
    values = {x: invariants(k, m, change(a, a.index(x), -1), d) for x in set(a)}
    tally["moving_sizes"] += len(values)
    if a[0] == 1:
        assert values[1][1] == (k - 1) * (m - 1) * d, (k, m, a, d, values)
        tally["divisors"] += 1

    for j, y in enumerate(a):
        for i, x in enumerate(a[:j]):
            shifted = degree(k, m, change(change(a, i, 1), j, -1))
            gx, bx = values[x]
            gy, by = values[y]
            case = (k, m, a, d, x, y, shifted, (gx, bx), (gy, by))
            loss = d - shifted
            if x == y:
                if loss > 1:
                    examples.setdefault("equal sizes with loss > 1", case)
                continue
            tally["unequal_pairs"] += 1
            assert gx >= gy and bx >= by, case
            assert (bx > by) == (gx > gy) == (loss > 1), case
            if loss == 0 and d > 1:
                examples.setdefault("loss zero in degree > 1", case)
            if loss == 1 and gy > 0:
                examples.setdefault("loss one at positive genus", case)
            if loss > 1 and x < m and y > 1:
                examples.setdefault("strict with interior sizes", case)
            if loss > 1 and x == m:
                examples.setdefault("strict with maximal size", case)
            if loss > 1 and gx - gy != loss - 1:
                examples.setdefault("genus gain differs from loss minus one", case)


def main():
    tally = Counter()
    examples = {}
    for k in range(1, 8):
        for m in range(1, 9):
            if k * m <= 25:
                for a in parts(k * m, m):
                    check(k, m, a, tally, examples)
    assert tally == dict(problems=3763, moving_sizes=12325, unequal_pairs=95283, divisors=42), tally
    print("k, m, a, d, x, y, shifted degree, (g_x, B_x), (g_y, B_y)")
    for label, case in examples.items():
        print(label, case)
    print("Checked", dict(tally))


if __name__ == "__main__":
    main()

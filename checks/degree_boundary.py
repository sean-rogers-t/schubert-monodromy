"""Independent checks for BoundaryDegree and DoubleColor.

Count tableaux by the ordinary Pieri recurrence for a k by m rectangle.
For this check multiplicities above one are immaterial, so truncate at two.
Separately enumerate arbitrary equal-size row families, independently of
the cyclic construction. Repeating a row changes neither the set predicates
nor the cardinality of the union or the common core.
"""
from functools import cache
from itertools import combinations, product


def partitions(n, top):
    if n == 0:
        yield ()
        return
    for first in range(min(n, top), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


@cache
def strips(shape, count):
    """Delete a horizontal strip, i.e. interlace consecutive row lengths."""
    lowers = shape[1:] + (0,)
    return tuple(mu for mu in product(*(range(lo, hi + 1) for hi, lo in zip(shape, lowers)))
                 if sum(shape) - sum(mu) == count)


@cache
def pieri(shape, sizes):
    if not sizes:
        return int(sum(shape) == 0)
    total = 0
    for mu in strips(shape, sizes[0]):
        total += pieri(mu, sizes[1:])
        if total >= 2:
            return 2
    return total


def check_degrees():
    fixed = short = both = interior = 0
    for k, m in product(range(1, 7), repeat=2):
        for a in partitions(k*m, m):
            n = pieri((m,)*k, a)
            many_fixed = k <= a.count(m) + 1
            few_marks = len(a) <= k + 1
            assert n == (1 if many_fixed or few_marks else 2), (k, m, a, n)
            if many_fixed and few_marks:
                both += 1
            elif many_fixed:
                fixed += 1
            elif few_marks:
                short += 1
            else:
                interior += 1
    print(f"Pieri through 6 by 6: {fixed} fixed-only, {short} short-only, "
          f"{both} both, {interior} interior.")


def check_rows():
    families = nonempty = 0
    for k in range(1, 8):
        available = tuple(map(frozenset, combinations(range(7), k)))
        for size in range(1, 5):
            for rows in combinations(available, size):
                families += 1
                marks = frozenset.union(*rows)
                fixed = frozenset.intersection(*rows)
                pairs = [(a, b) for a, b in combinations(rows, 2)
                         if len(a-b) >= 2 and len(b-a) >= 2]
                assert bool(pairs) == (len(marks) >= k+2 and len(fixed)+2 <= k)
                if pairs:
                    nonempty += 1
                    a, b = pairs[0]
                    for i, j in product(a-b, b-a):
                        left, right = a-{i}, b-{j}
                        assert len(left) == len(right) == k-1
                        assert left != right and not (left | right) & {i, j}
    print(f"Seven labels and at most four distinct rows: {families} families, "
          f"{nonempty} with exchanges.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    check_rows()
    check_degrees()


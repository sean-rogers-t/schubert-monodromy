"""Independent consistency tests for the reduction by boxes.

Run python -B -m checks.verify_components from the repository root.
"""

from collections import Counter
from math import factorial, prod
from itertools import combinations, combinations_with_replacement, groupby, product
from checks import schubert_components as sc, verify_curve_euler as ve
from checks.verify_census import integer_partitions


def inputs(k, m):
    shapes = [[] for _ in range(k * m + 1)]
    for pivot in combinations(range(1, k + m + 1), k):
        part = tuple(m + j - a for j, a in enumerate(pivot, 1))
        shapes[sum(part)].append(part)
    yield ()
    for area in range(1, k * m):
        for sizes in integer_partitions(area, area):
            yield from (
                sum(seq, ())
                for seq in product(
                    *(
                        combinations_with_replacement(shapes[a], len(list(g)))
                        for a, g in groupby(sizes)
                    )
                )
            )


def run(k, m):
    stats = Counter()
    sample = None
    for p in inputs(k, m):
        t = k * m - sum(map(sum, p))
        cut = p + ((1,) + (0,) * (k - 1),) * (t - 1)
        result = ve.check(k, m, cut)
        if result is None:
            stats["empty"] += 1
            try:
                sc.connected(k, m, p)
            except ValueError as e:
                assert str(e) == "empty general intersection"
            else:
                raise AssertionError(p)
            continue
        d, chi, _ = result
        r = sc.describe(k, m, p)
        assert r.degree == d and r.dimension == t
        assert r.components * (1 - r.sectional_genus_each) == chi
        assert sc.connected(k, m, p) == r.connected
        assert sc.describe(k, m, cut) == sc.Section(
            1,
            d,
            r.connected,
            r.components,
            r.degree_each,
            r.sectional_genus_each,
            r.branch_values,
            r.component_group_inner_first,
        )
        dual = [tuple(sum(x >= j for x in part) for j in range(1, m + 1)) for part in p]
        assert r == sc.describe(m, k, dual)
        stats["connected" if r.connected else "disconnected"] += 1
        if t > 1 and not r.connected:
            stats["disconnected above curves"] += 1
            if sample is None or sample[1].dimension < t:
                sample = (p, r)
    print(k, m, stats, sample, flush=True)


def mixed_family():
    """Two disjoint smaller Grassmannians, compared to the hook formula."""
    for k, m in product(range(3, 7), repeat=2):
        parts = ((m - 1,),) * 2 + ((1,) * (k - 1),) * 2
        report = sc.describe(k, m, parts)
        p, q = k - 2, m - 2
        size = factorial(p * q) * prod(factorial(i) for i in range(p))
        size //= prod(factorial(q + i) for i in range(p))
        assert report.dimension == p * q and report.degree_each == size
        assert report.components == 2 and report.component_group_inner_first == (
            (2, 1),
        )
        assert not sc.connected(k, m, parts)
        assert report.branch_values == 2 * size * (p - 1) * (q - 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    mixed_family()
    for k, m in [(1, 5), (2, 5), (3, 4), (4, 4)]:
        run(k, m)

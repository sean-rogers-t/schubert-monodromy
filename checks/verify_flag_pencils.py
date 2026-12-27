"""Reproduce the flag-pencil audit, Python 3.11+. No network access.

python -B checks/verify_flag_pencils.py
python -B checks/verify_flag_pencils.py --census  # optional, several minutes
"""
from collections import Counter
from itertools import product
from math import comb
import sys

if __package__:
    from . import branch_euler as special, flag_pencil as fp, profile_census
    from .test_schubert_group import dual, build
else:
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from checks import branch_euler as special, flag_pencil as fp, profile_census
    from checks.test_schubert_group import dual, build

stats = Counter()


def compare(k, m, parts):
    pp = fp.sp._validate(k, m, parts)
    d = fp.sp.degree(k, m, pp)
    totals = fp.ramification(k, m, parts)
    other = fp._localized(k, m, pp, d)
    assert totals == other, (k, m, parts, totals, other)
    stats["pencils checked by localization"] += len(other)
    table = fp.branch_table(k, m, parts)
    opposite = fp.branch_table(*dual((k, m, parts)))
    assert table == {(i, k + m - p): item for (i, p), item in opposite.items()}
    for t, item in table.items():
        assert totals[t] == item.total_ramification
        assert 2 * (item.genus_each - 1) * item.components == totals[t] - 2 * d
        # Nested support is a theorem to test here, never an assumption
        # for inferring a missing degree or filling in a group.
        assert item.full_global_action == (item.components == 1)
        assert not item.missing_signs_per_component
        assert all(b % 2 == 0 for b in item.branches)
        for a, b in enumerate(item.branches):
            for r in range(a + 1, len(item.levels)):
                n, j = item.levels[r]
                assert 2*j*(n-j)*b >= comb(n-2, j-1)*item.branches[r]
        if pp[t[0]-1] == (1,) + (0,)*(k-1):
            assert item.distinct == item.total_ramification
        stats["missing signs"] += item.missing_signs_per_component > 0
        stats["split pencils"] += item.components > 1
        stats["full pencils"] += item.full_global_action
    stats["degrees and tables"] += 1
    stats["corners"] += len(table)
    if d > 1:
        assert len({i for (i, _), r in table.items() if r.full_global_action}) >= 3
    return table


def rows():
    for k, m in product(range(1, 5), range(1, 5)):
        for parts in special.problems(k * m, m):
            table = fp.branch_table(k, m, [(x,) for x in parts])
            for i, x in enumerate(parts):
                if i and parts[i - 1] == x:
                    continue
                d, genus, b, *_ = special.evaluate(k, m, parts, i)
                item = table[i + 1, m + 1 - x]
                assert item.full_global_action and item.components == 1
                assert (item.degree, item.genus_each, item.distinct, item.total_ramification) == (
                    d,
                    genus,
                    b,
                    b,
                )
                stats["row pencils checked by K-Pieri"] += 1


def controls():
    for k, m, p in [
        (2, 2, [(1,)] * 4),
        (3, 2, [(2,)] + [(1,)] * 4),
        (4, 5, [(4, 1), (3, 1), (2, 1, 1), (2, 1, 1), (1, 1, 1)]),
        (4, 5, [(4, 2), (4, 1), (2, 1, 1), (2, 1, 1), (1,)]),
        (5, 5, [(4, 3, 1), (4, 2, 1, 1), (3, 2, 2, 1), (1,)]),
        (5, 5, [(4,)] * 3 + [(1,) * 4, (1,) * 3] + [(2,)] * 2 + [(1,)] * 2),
        (3, 4, [(2, 1), (2, 1), (2, 1), (2, 1)]),
        (3, 4, [(3, 2)] + [(1, 1)] * 3 + [(1,)]),
        (3, 3, [(2, 1)] * 3),
        (3, 3, [(3, 3, 3)]),
    ]:
        compare(k, m, p)
    assert fp.pencil(3, 4, [(3, 2)] + [(1, 1)] * 3 + [(1,)], 5, 4).components == 2
    assert fp.pencil(3, 2, [(2,)] + [(1,)] * 4, 1, 2).distinct == 0
    for n, j in [(4, 2), (5, 2), (6, 3)]:
        prob = build(((n, j),))[0]
        table = compare(*prob)
        for entry in table.values():
            assert entry.distinct == 2 * (n - 1)
            assert entry.swaps == (comb(n - 2, j - 1),)
    for levels in [
        ((2, 1), (2, 1)),
        ((2, 1), (3, 1)),
        ((3, 1), (2, 1)),
        ((2, 1), (4, 2)),
        ((4, 2), (2, 1)),
        ((2, 1),) * 3,
    ]:
        compare(*build(levels)[0])


def census():
    for m in (4, 5):
        found = 0
        for parts in profile_census._problems(m):
            d, pr = fp.sp.solve(4, m, parts)
            if len(pr) > 1:
                compare(4, m, parts)
                found += 1
                if found % 25 == 0:
                    print(m, found, dict(stats), flush=True)
        assert found == (14 if m == 4 else 236)
        print("Gr", 4, m + 4, found, dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    if sys.argv[1:] == ["--census"]:
        census()
    else:
        controls()
        print("controls", dict(stats), flush=True)
        rows()
        print("completed", dict(stats), flush=True)

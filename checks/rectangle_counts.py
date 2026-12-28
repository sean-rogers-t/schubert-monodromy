"""Count inverse-search candidates by area, without running a classifier.

These counts describe one unsuccessful search with the full area as
label budget. They are not timings. Run python -B checks/rectangle_counts.py.
"""
from functools import lru_cache
from math import comb


@lru_cache(None)
def area(k, m):
    """One entry per partition with trailing zeros suppressed, including []."""
    if not k or not m:
        return (1,)
    # Separate top rows of length m from partitions fitting width m-1.
    out = list(area(k, m - 1)) + [0] * k
    for j, count in enumerate(area(k - 1, m)):
        out[j + m] += count
    assert sum(out) == comb(k + m, k)
    return tuple(out)


def counts(k, m):
    limit = k * m
    # Raw labels: padding to supplied length h corresponds to height at most h.
    raw = [0] * (limit + 1)
    for h in range(k + 1):
        for j, count in enumerate(area(h, m)):
            raw[j] += count
    level = [1] + [0] * limit
    all_raw = level.copy()
    for _ in range(limit):
        level = [sum(raw[i] * level[a - i] for i in range(a + 1))
                 for a in range(limit + 1)]
        all_raw = [x + y for x, y in zip(all_raw, level)]
    # Product of geometric series for positive trimmed partitions.
    canonical = [1] + [0] * limit
    for j, count in enumerate(area(k, m)):
        if j == 0:
            continue
        for _ in range(count):
            for a in range(j, limit + 1):
                canonical[a] += canonical[a - j]
    return sum(all_raw), sum(canonical), all_raw[-1], canonical[-1]


def main():
    checks = {
        (0, 0): (1, 1, 1, 1),
        (2, 2): (3559, 17, 1458, 8),
        (2, 3): (419120, 62, 194703, 27),
        (3, 2): (2964160, 62, 1396042, 27),
        (4, 4): (411505487811693221351, 31985, 238454066434925493766, 12800),
    }
    print("k m | raw prefixes | sorted prefixes | raw full area | sorted full area")
    for (k, m), expected in checks.items():
        row = counts(k, m)
        if row != expected:
            raise ValueError((k, m, row, expected))
        print(k, m, *row)
    if counts(6, 6)[1::2] != (1708711479, 641278588):
        raise ValueError("6 by 6 mismatch")


if __name__ == "__main__":
    main()

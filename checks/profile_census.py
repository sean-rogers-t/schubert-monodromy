"""Optional census regression. Run python -B checks/profile_census.py.

Compare counts of problems with multiple off-diagonal profiles against the
published counts of exceptional problems. The code compares totals by degree
and checks the spacing of centers in each test pool. It does not identify
the groups or match individual cases to the papers. Run verify_census.py
to independently check all multisets, including those outside both pools.

* Sottile and White, Definition 5 and Section 6, arXiv:1312.5987v2.
* Martín del Campo, Sottile and Williams, (5), Table 1 and Section 2.2.3,
  arXiv:1902.06809v4. The authors' accompanying Maple runs give the degree
  splits of the two test pools in Vakil/Small.txt and Vakil/G49.txt at
  https://franksottile.github.io/research/stories/GIVIX/index.html

For the wider Gr(4,9) pool, the authors' Williams/Unknown_Galois_Group.txt
contains 174 distinct problems, including 25 nonessential. Section 2.2.3
and Williams/Schubert_Stats.txt report 154, including five nonessential.
The extra 20 degree-four cases in the first file all fail (5d). We use
174 for the pool. Both lists contain the same 149 essential cases.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement

if __package__:
    from . import schubert_profiles as sp
else:
    import schubert_profiles as sp


EXPECTED = {
    8: {
        "pool (degrees 0, 1, >=2)": (121, 180, 3501),
        "essential, degree >=2": 2987,
        "pool exceptions by degree": {4: 13, 6: 1},
        "essential exceptions by degree": {4: 13, 6: 1},
    },
    9: {
        "all, degree >=2": 81533,
        "pool (degrees 0, 1, >=2)": (1048, 945, 36767),
        "essential, degree >=2": 31806,
        "pool exceptions by degree": {4: 119, 6: 46, 10: 9},
        "essential exceptions by degree": {4: 95, 6: 45, 10: 9},
    },
}


def _problems(m):
    """Each multiset of nonempty shapes of total area 4m exactly once."""
    shapes = sorted(
        ((sum(p), p[::-1]) for p in combinations_with_replacement(range(m + 1), 4) if any(p)),
        reverse=True,
    )

    def extend(start, remaining):
        if not remaining:
            yield ()
            return
        # Nondecreasing indices allow repetitions and fix one flag order.
        for i in range(start, len(shapes)):
            size, part = shapes[i]
            if size <= remaining:
                for tail in extend(i, remaining - size):
                    yield (part,) + tail

    yield from extend(0, 4 * m)


def _passes_pairs(m, parts):
    """Conditions (5c,d) for distinct positions, including equal shapes."""
    for a, b in combinations(parts, 2):
        if any(a[i] + b[3 - i] >= m for i in range(4)):
            return False
        if any(a[i] + b[2 - i] > m for i in range(3)):
            return False
    return True


def census(n):
    """Compare the Maple input pool with the fully reduced census in Gr(4,n)."""
    m = n - 4
    pool = [0, 0, 0]
    essential = outside = 0
    multiple = Counter()
    reduced_multiple = Counter()
    for parts in _problems(m):
        # The Maple template requires first pivot > 1 and last pivot n,
        # i.e. (5a,b) only. The 81,533 count also needs the excluded shapes.
        if any(p[0] == m or p[-1] for p in parts):
            if n == 9:
                outside += sp.degree(4, m, parts) >= 2
            continue
        d, profiles = sp.solve(4, m, parts)
        pool[min(d, 2)] += 1
        # solve omits the diagonal. Restore it for every nonempty fiber.
        centers = tuple(t for t, _ in profiles) + ((4,) if d else ())
        if (bool(profiles) != (d >= 2) or any(t < 0 for t in centers)
                or any(y - x < 2 for x, y in zip(centers, centers[1:]))):
            raise AssertionError((n, parts, d, profiles))
        if d < 2:
            continue
        reduced = _passes_pairs(m, parts)
        essential += reduced
        if len(profiles) == 2:
            multiple[d] += 1
            if reduced:
                reduced_multiple[d] += 1

    result = {
        "pool (degrees 0, 1, >=2)": tuple(pool),
        "essential, degree >=2": essential,
        "pool exceptions by degree": dict(sorted(multiple.items())),
        "essential exceptions by degree": dict(sorted(reduced_multiple.items())),
    }
    if n == 9:
        result["all, degree >=2"] = outside + pool[2]
    return result


def main():
    for n, expected in EXPECTED.items():
        result = census(n)
        print(f"Gr(4,{n})")
        for label, value in result.items():
            print(f"  {label} = {value}")
        if result != expected:
            raise AssertionError(f"Gr(4,{n}) census mismatch. Expected {expected}")


if __name__ == "__main__":
    main()

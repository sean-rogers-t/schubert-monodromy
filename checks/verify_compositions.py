"""Check the staircase and two counterexamples using independent exact formulas.

Run python -B checks/verify_compositions.py from the repository root.
The interpolation check has no dependence on the LR code.
"""

from collections import Counter

if __package__:
    from . import profile_census, schubert_profiles, verify_profiles
else:
    import profile_census
    import schubert_profiles
    import verify_profiles


def staircase():
    counts = Counter()
    for partitions in profile_census._problems(4):
        degree, pairs = schubert_profiles.solve(4, 4, partitions)
        fits = all(row + j <= 4 for p in partitions for j, row in enumerate(p, 1))
        disjoint = any(t == 0 for t, _ in pairs)
        if disjoint != (fits and degree > 0):
            raise AssertionError((partitions, degree, pairs))
        counts[bool(degree), fits] += 1
    print(f"Gr(4,8) staircase on {sum(counts.values())} multisets: {dict(counts)}")


def compare(k, m, partitions, expected, ranks):
    padded = tuple(p + (0,) * (k - len(p)) for p in partitions)
    n = verify_profiles.degree(k, m, padded)
    d, profiles = schubert_profiles.solve(k, m, padded)
    if n != expected or d != expected or tuple(t for t, _ in profiles) != ranks:
        raise AssertionError((k, m, padded, expected, ranks, n, d, profiles))
    print(f"Gr({k},{k+m}) degree {n}, off-diagonal intersection ranks {ranks}")


def main():
    staircase()
    for a in (3, 4):
        # Outer problem on Gr(a,a+2), inner on Gr(2,a+2).
        compare(a, 2, ((1,),) * (a + 1) + ((1,) * (a - 1),), a, (a - 2,))
        compare(2, a, ((a - 1,),) * 2 + ((1,),) * 2, 2, (0,))
    compare(5, 5, ((4,),) * 3 + ((1,) * 4, (1,) * 3) + ((2,),) * 2 + ((1,),) * 2, 6, (0, 3))

    # A rectangular example with a separate geometric proof.
    compare(4, 2, ((1,),) * 4 + ((1, 1),) * 2, 6, (2,))
    compare(2, 6, ((5,),) * 2 + ((1,),) * 2, 2, (0,))
    compare(6, 8, ((7,),) * 4 + ((1,) * 4,) * 2 + ((5,),) * 2 + ((1,),) * 2, 12, (0, 4))


if __name__ == "__main__":
    main()

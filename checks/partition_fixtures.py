"""Independent LR-recursion controls for checks/PartitionExamples.lean.

Run python -B -m checks.partition_fixtures at the repository root.
The Python calculator is a cross-check, never a dependency of a Lean proof.
"""
from . import schubert_group as g


def run():
    cases = [
        (2, 2, [[2], [1, 1]], 0, (), None, None),
        (2, 2, [[1, 1], [], [1, 1]], 1, (), (), 1),
        (4, 4, [[2, 2]] * 4, 6, ((4, 2),), (4, 1), 24),
        (4, 6, [[2, 2, 2], [1], [4]] * 2 + [[1], [1]], 6,
         ((2, 1), (3, 1)), (1, 4), 48),
        (4, 6, [[1, 1, 1], [2], [5]] * 2 + [[2], [2]], 6,
         ((3, 1), (2, 1)), (2, 3), 72),
        (6, 4, [[2, 2, 2]] * 4, 10, ((5, 2),), (6, 3), 120),
        (6, 6, [[2, 2], [2, 2], [5], [1] * 5] * 2, 12,
         ((4, 2), (2, 1)), (4, 1, 6), 1152),
        (6, 6, [[1]] * 4 + [[4, 4]] * 2 + [[2] * 4] * 2, 12,
         ((2, 1), (4, 2)), (1, 8, 2), 1536),
        (6, 6, [[3, 3, 3, 0]] * 4, 20, ((6, 3),), (9, 9, 1), 720),
        (4, 5, [[4, 2], [4, 1], [2, 1, 1], [1, 1, 1], [1], [1]], 6,
         ((3, 1), (2, 1)), (2, 3), 72),
    ]
    for k, m, raw, degree, tower, counts, order in cases:
        group = g.classify(k, m, raw)
        assert (group.degree, group.levels, group.valencies, group.order) == (
            degree, tower, counts, order
        ), group
        print(k, m, group, counts, order)

    for k, m, raw, *_ in (cases[5], cases[-1]):
        parts = g.sp._validate(k, m, raw)
        d, profiles = g.sp.solve(k, m, parts)
        h, q, a = g._dimensions(k, m, parts, profiles[-1])
        t, beta = g._transform(h, q, a)
        ambient = h + q
        smaller, n, j, e = g._component(d, t, beta, ambient)
        assert g.sp.degree(*smaller) == e < d
        if k == 4:
            assert not beta.center
            assert ambient.arms[3] == (5, 6, 7, 9)
            assert t.arms[3] == (0, 2, 3, 4)
            assert (d, n, j, e) == (6, 3, 1, 2)
            assert g.classify(*smaller).levels == ((2, 1),)
        else:
            dm = g.sp.degree(*g._compress(t - beta, ambient))
            dp = g.sp.degree(*g._compress(t + beta, ambient))
            assert (d, dm, dp, n, j, e) == (10, 10, 5, 5, 2, 5)
            assert smaller == g._compress(t + beta, ambient)
    print("Verified decreasing quotient-arm and asymmetric degree controls.")


if __name__ == "__main__":
    run()

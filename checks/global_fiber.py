"""Independent scheme-level tests in Gr(2,4), exact over QQ.

Compare determinant equations and explicit line incidences. A normalized
pair in the basis of H gives each mark, so the marked calculation has
no independent determinantal equations. All pivot charts are tested.
Run as python checks/global_fiber.py from the Lean project directory.
"""
from itertools import combinations, product
from sympy import Matrix, QQ, groebner, symbols
from descent import E, H0, X, graph, meets


def check(inputs, excess):
    a, b, c, d = X
    double = [a-d, b, c, d**2]
    for pivots in combinations(range(4), 2):
        H = graph(pivots, X)
        basis = groebner(list(meets(H, inputs)), *X, order="lex", domain=QQ)
        assert list(basis) == (double if pivots == (0, 1) else [1])

    H = graph((0, 1), X)
    # The other five H-charts are empty even set-theoretically.
    # A line in H lying in P forces det[H,P]=0 on each line chart.
    U = symbols("u0:4")
    normals = [Matrix.hstack(*P.T.nullspace()).T for P in inputs]
    assert all(A.shape == (2, 4) and A.rank() == 2 and (A*P).is_zero_matrix
               for A, P in zip(normals, inputs, strict=True))
    live = 0
    for pivots in product(range(2), repeat=4):
        lines = [Matrix([1, u] if p == 0 else [u, 1])
                 for p, u in zip(pivots, U, strict=True)]
        eqs = [v for A, L in zip(normals, lines, strict=True) for v in A*H*L]
        G = groebner(eqs, *U, *X, domain=QQ, order="lex")
        if excess:
            valid = pivots[1:3] == (0, 1)
            # The first mark is free. The other three are 0, infinity and 1.
            expected = [U[1], U[2], U[3]-1, a, b, c, d]
        else:
            valid = pivots[0] == 0
            # A unique line lifts at each input, even on the double point.
            expected = double
        assert (list(G) != [1]) == valid
        if not valid:
            continue
        live += 1
        if excess:
            assert list(G) == expected
        else:
            assert list(G)[4:] == expected and len(G) == 8
            for i, u in enumerate(U):
                # Each line parameter is a uniquely determined function of d.
                remainder = G.reduce(u)[1]
                assert remainder.free_symbols <= {d}
                assert remainder.subs(d, 0) == (i if pivots[i] == 0 else QQ(1, i))
                assert G[i] == u - remainder
    assert live == (4 if excess else 8)


def local_ring_test():
    """All maps R^2 -> R^3 over Z/4, including the residue-rank-zero boundary.

    For a rank-two H and a codimension-three input, the restricted
    quotient map has this shape. Any matrix occurs: use H=R^2 in
    R^2 + R^3 and take the input to be the graph of its negative.
    """
    from collections import Counter

    rows = list(product(range(4), repeat=2))
    # Primitive vectors modulo multiplication by a unit (1 or 3).
    lines = [(1, t) for t in range(4)] + [(t, 1) for t in (0, 2)]
    tally = Counter()
    for A in product(rows, repeat=3):
        minors = [(a*d - b*c) % 4 for (a, b), (c, d) in combinations(A, 2)]
        rank = 2 if any(x % 2 for x in minors) else int(any((a | b) % 2 for a, b in A))
        marks = [(x, y) for x, y in lines if all((a*x+b*y) % 4 == 0 for a, b in A)]
        tally[rank, len(marks)] += 1
        if rank > 0:
            assert len(marks) == int(not any(minors))
            if marks:
                x, y = marks[0]
                kernel = {(s, t) for s, t in rows if all((a*s+b*t) % 4 == 0 for a, b in A)}
                assert kernel == {((c*x) % 4, (c*y) % 4) for c in range(4)}
        else:
            assert not any(minors)
            if A == ((2, 0), (0, 2), (0, 0)):
                assert not marks  # determinants vanish but no primitive kernel vector
    assert sum(tally.values()) == 4096 and tally[0, 0] and tally[0, 6]
    print("Z/4: 4096 matrices of size 3 by 2 verified by exhaustive line enumeration.")
    print("  Counts (residue rank, number of markings):", sorted(tally.items()))


def main():
    local_ring_test()
    check([Matrix([[1, 0], [i, i**3], [0, 1], [0, i]]) for i in range(4)], False)
    print("Finite example: both fibers equal Spec QQ[d]/(d^2). Unique marks lift.")
    e, f, g, h = [E[:, i] for i in range(4)]
    inputs = [H0, e.row_join(g), f.row_join(h), (e+f).row_join(g+h)]
    assert [4-H0.row_join(P).rank() for P in inputs] == [2, 1, 1, 1]
    check(inputs, True)
    print("Boundary example: unmarked double point, marked projective line.")
    print("Verified all six solution charts and all 16 marking charts over the support in each case.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    main()

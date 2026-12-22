"""Independent exact examples. Run with python checks/exact.py (requires SymPy).

Differentiate the polynomial map on input frames before substituting any
coordinates. Compare with a separately assembled augmented matrix. Pluecker
tests use only the resulting ambient frames. These examples do not verify
Lean or prove genericity, descent to a quotient, or global ramification.
"""

from itertools import combinations

from sympy import Matrix, Symbol, diag, expand, eye, factor, kronecker_product, zeros


def compare(X, marks, equations, lifts, shifts):
    """Return the input frames, full Jacobian and augmented matrix at a point."""
    m, k = X.shape
    assert sum(m - N.rows for N in equations) == k * m
    values = {}

    def variables(A):
        # Every entry, even a zero or pivot in the example, varies independently.
        prefix = f"u{len(values)}"
        U = Matrix(A.rows, A.cols, lambda i, j: Symbol(f"{prefix}_{i}_{j}"))
        values.update(zip(U, A))
        return U

    x = variables(X)
    shear = eye(k + m)
    shear[k:, :k] = x
    source = list(x.T)  # Column-major order for the graph variables.
    first_bottom = []
    passive_in, passive_out, frames = [], [], []
    for v, N, G, shift in zip(marks, equations, lifts, shifts, strict=True):
        d = N.rows
        assert N.cols == m and N.rank() == d and v.rank() == 1
        w, g, b, l = map(variables, (v, G, N.T, shift))
        # Form the entire ambient input frame by two changes of basis.
        # Column zero is the graph mark plus the remaining columns times l.
        change = eye(1 + d)
        if d:
            change[1:, 0] = l
        basis = w.row_join(g).col_join(zeros(m, 1).row_join(b))
        F = shear * basis * change
        frames.append(F.xreplace(values))
        source.extend(l)
        first_bottom.extend(F[k:, 0])
        passive_in.extend([*w, *g, *b])
        passive_out.extend([*F[:k, 0], *F[:k, 1:], *F[k:, 1:]])

    target = Matrix(first_bottom + passive_out)
    J = target.jacobian(source + passive_in).xreplace(values)
    # Columns are indexed by (mark coordinate, quotient coordinate), then
    # by (input, equation). This ordering fixes the determinant sign.
    V = Matrix.hstack(*marks)
    A = kronecker_product(V.T, eye(m)).row_join(diag(*(N.T for N in equations)))
    assert J.is_square and A.is_square
    assert expand(J.det(method="domain-ge") - A.det()) == 0
    return frames, J, A


def relation(A, marks, equations, support):
    """Check the actual tensor relation, its support and its active span."""
    (y,) = A.T.nullspace()
    m = equations[0].cols
    U = y.reshape(len(marks), m)
    assert [i for i in range(U.rows) if not U.row(i).is_zero_matrix] == support
    assert all((N * U.row(i).T).is_zero_matrix for i, N in enumerate(equations))
    V = Matrix.hstack(*marks)
    assert (V * U).is_zero_matrix
    return V[:, support].rank()


def meeting_matrix(frames):
    """Restrict the Klein quadric to the common linear meeting locus."""
    # Coefficients of det([h1,h2,K_i]) as a linear form in the six
    # minors of [h1,h2], computed by substituting coordinate planes.
    E = eye(4)
    meets = Matrix([[E[:, [a, b]].row_join(K).det()
                     for a, b in combinations(range(4), 2)] for K in frames])
    return meets


def pluecker(frames, P):
    meets = meeting_matrix(frames)
    assert all(K.rank() == 2 for K in frames)
    assert meets.rank() == 4 and P.rank() == 2 and (meets * P).is_zero_matrix
    # P spans the entire projective line, including points at infinity.
    p01, p02, p03, p12, p13, p23 = P * Matrix([s, t])
    return factor(p01 * p23 - p02 * p13 + p03 * p12)


s, t, z = map(Symbol, ("s", "t", "z"))


def branch_order(frames):
    """A local branch equation independent of the differential computation.

    Move one entry of the fourth target frame by u, keeping the other entries
    fixed. For u=0, z varies in the source. Use a fixed minor to eliminate the
    four linear equations, then take the discriminant of the Klein quadric.
    """
    u = Symbol("u")
    moved = [B.copy() for B in frames]
    moved[3][3, 0] += u
    M = meeting_matrix(moved)
    pivot = M.subs({z: 3, u: 0}).rref()[1]
    assert len(pivot) == 4
    free = [j for j in range(6) if j not in pivot]
    B = M[:, list(pivot)]
    det = factor(B.det())
    assert det.subs({z: 3, u: 0}) != 0
    # Clear denominators by a unit in this chart.
    P = zeros(6, 2)
    C = -B.adjugate() * M[:, free]
    for row, j in enumerate(pivot):
        P[j, :] = C[row, :]
    for col, j in enumerate(free):
        P[j, col] = det
    assert (M * P).applyfunc(expand).is_zero_matrix
    a, b, c, d, e, f = P * Matrix([s, t])
    Q = expand(a * f - b * e + c * d)
    disc = factor(Q.coeff(s, 1).coeff(t, 1)**2 - 4 * Q.coeff(s, 2) * Q.coeff(t, 2))
    restricted = factor(disc.subs(u, 0))
    slope = disc.diff(u).subs({z: 3, u: 0})
    assert slope != 0
    assert restricted.subs(z, 3) == restricted.diff(z).subs(z, 3) == 0
    assert restricted.diff(z, 2).subs(z, 3) != 0
    print(f"  Local discriminant pulls back to {restricted}.")
    print(f"  Its target derivative at the double solution is {slope}.")


def four_lines():
    marks = [Matrix([1, i]) for i in range(4)]
    rows = [Matrix([[1, i]]) for i in (0, 1, 2, z)]
    lifts = [Matrix([0, i**3]) for i in range(4)]
    frames, J, A = compare(zeros(2), marks, rows, lifts,
                           [Matrix([i]) for i in (1, -1, 2, -3)])
    det = factor(A.det())
    slope = det.subs(z, 1) - det.subs(z, 0)
    assert slope == 2 and -det.subs(z, 0) / slope == 3
    assert expand(det - slope * (z - 3)) == 0
    assert all(F.row_join(G).subs(z, 3).det() != 0
               for F, G in combinations(frames, 2))
    assert J.subs(z, 3).rank() == J.rows - 1 and J.subs(z, 4).rank() == J.rows
    assert relation(A.subs(z, 3), marks, [N.subs(z, 3) for N in rows],
                    [0, 1, 2, 3]) == 2

    # At z=3 the only point is [s:t]=[1:0], the plane span(e0,e1).
    # Its affine equation on s=1 is -t^2. At z=4 there are two simple points.
    E = eye(6)
    double = pluecker([F.subs(z, 3) for F in frames], E[:, 0].row_join(E[:, 2] - E[:, 3]))
    split = pluecker([F.subs(z, 4) for F in frames],
                     E[:, 0].row_join(Matrix([0, 3, -1, 3, 0, 1])))
    assert double == -t**2 and expand(split - t * (s - 3*t)) == 0
    print(f"For four lines, det J = det A = {det}. Slope {slope} recovers z=3.")
    print("  All four marks are active and span the plane at z=3.")
    print(f"  The Pluecker restrictions at 3 and 4 are {double} and {split}.")
    branch_order(frames)


def mixed_weights():
    # Gr(2,5), weights (3,1,2). Includes a maximal condition with no
    # equation rows and a two-row block. Use a nonzero graph and shifts.
    _, J, A = compare(
        Matrix([[1, 3], [-2, 1], [4, 0]]),
        [Matrix([1, i]) for i in (0, 1, -2)],
        [zeros(0, 3), Matrix([[1, 0, 2], [0, 1, -1]]), Matrix([[1, -2, 0]])],
        [zeros(2, 0), Matrix([[1, 2], [3, 4]]), Matrix([-1, 5])],
        [zeros(0, 1), Matrix([2, -1]), Matrix([3])],
    )
    assert A.det() == -16
    print(f"For mixed weights (3,1,2), det J ({J.rows} x {J.cols}) = det A = -16.")


def infinite_fiber():
    # At z=0 the first two conditions share the same mark. All planes
    # span(e0, e1 + t(e2+e3)) meet those two inputs and the third input.
    marks = [Matrix([1, 0]), Matrix([1, z]), Matrix([0, 1])]
    rows = [zeros(0, 2), Matrix([[1, 0]]), Matrix([[1, 1]])]
    frames, J, A = compare(zeros(2), marks, rows, [zeros(2, N.rows) for N in rows],
                           [zeros(N.rows, 1) for N in rows])
    assert A.det() == -z and J.subs(z, 0).rank() == J.rows - 1
    assert relation(A.subs(z, 0), [v.subs(z, 0) for v in marks], rows, [0, 1]) == 1
    H = Matrix([[1, 0], [0, 1], [0, t], [0, t]])
    assert H[:2, :].det() == 1 and H[[0, 2], :].det() == t  # Distinct planes.
    for F in frames:
        K = F.subs(z, 0)
        assert K.rank() == K.cols
        # Every maximal minor vanishes identically, including at special t.
        M = H.row_join(K)
        assert all(M[list(I), :].det() == 0 for I in combinations(range(4), M.cols))
    print("For the infinite fiber, det J = det A = -z. At 0 two active marks span a line.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    four_lines()
    mixed_weights()
    infinite_fiber()

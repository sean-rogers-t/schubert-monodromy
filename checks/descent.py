"""Exact unframed four-line examples. Run with python checks/descent.py.

Use only the equations det[H,K_i] on Grassmannian charts. No marked
parameters or framed Jacobian enter the calculation. These rational
examples test coordinate changes, criticality and recovery, not the
generic theorem, scheme-theoretic descent or the Lean proofs.
"""

from itertools import combinations

from sympy import Matrix, QQ, Rational, eye, groebner, hessian, linsolve, symbols, zeros


E = eye(4)
H0 = E[:, :2]
X = Matrix(2, 2, symbols("a:d"))
U = [Matrix(2, 2, symbols(f"u{i}_0:4")) for i in range(4)]
ORIGIN = dict.fromkeys([*X, *(v for block in U for v in block)], 0)


def graph(pivots, block):
    """Basis with pivot rows equal to the identity, remaining rows free."""
    complement = [i for i in range(4) if i not in pivots]
    return E[:, list(pivots)] + E[:, complement] * block


def chart(F, pivots):
    """Return normalized basis G and quotient Q in the same coordinates."""
    p = E[list(pivots), :]
    q = E[[i for i in range(4) if i not in pivots], :]
    G = F * (p * F).inv()
    Q = q - q * G * p
    assert p * G == eye(2) and Q * G == zeros(2)
    return G, Q


def meets(H, inputs):
    return Matrix([H.row_join(K).det(method="berkowitz").expand() for K in inputs])


def fiber(inputs, z):
    """Check all six charts over QQ, hence also over its algebraic closure."""
    a, b, c, d = X
    for pivots in combinations(range(4), 2):
        H = graph(pivots, X)
        equations = list(meets(H, inputs))
        if pivots != (0, 1):
            # Only test the locus missed by the first chart.
            equations.append(H[:2, :].det())
            expected = [1]
        elif z == 3:
            expected = [a - d, b, c, d**2]
        else:
            expected = [a - 3*d, b + 3*d, c, d**2 + d/3]
        basis = groebner(equations, *X, order="lex", domain=QQ)
        assert list(basis) == expected


def nilpotent_test(inputs):
    """Work in QQ[t]/(t^3) using the original incidence determinants."""
    t, s = symbols("t s")
    # Keep the velocity fixed, allow all second-order changes of H.
    H = graph((0, 1), t * eye(2) + t**2 * X)
    lifted = list(inputs)
    # Only the last plane changes, by the ambient shear I+s*t^2*E_41.
    lifted[3] = (eye(4) + s * t**2 * E[:, 3] * E[0, :]) * inputs[3]
    eqs = meets(H, lifted)
    assert all(p.coeff(t, 0) == p.coeff(t, 1) == 0 for p in eqs)
    order_two = [p.coeff(t, 2) for p in eqs]
    # A nontrivial first-order solution with fixed inputs cannot lift.
    assert linsolve([p.subs(s, 0) for p in order_two], list(X)).is_empty
    # Solve directly for the unique required shear, without any Hessian.
    ((_, _, _, _, required),) = linsolve(order_two, [*X, s])
    assert required == 6
    return required


def check(z, pivots, changes):
    # Same ambient planes as checks/exact.py, with arbitrary basis changes.
    frames = [Matrix([[1, 0], [i, i**3], [0, 1], [0, s]]) * changes[i]
              for i, s in enumerate((0, 1, 2, z))]
    charts = [chart(F, p) for F, p in zip(frames, pivots, strict=True)]
    inputs = [G for G, _ in charts]
    fiber(inputs, z)

    # Move all 16 independent input-plane coordinates. All pivots stay fixed.
    moving = [G + graph(p, u) - graph(p, zeros(2))
              for G, p, u in zip(inputs, pivots, U, strict=True)]
    equations = meets(graph((0, 1), X), moving)
    assert equations.xreplace(ORIGIN) == zeros(4, 1)
    source = equations.jacobian(X.reshape(4, 1))
    A = source.xreplace(ORIGIN)
    B = equations.jacobian(Matrix.vstack(*U).reshape(16, 1)).xreplace(ORIGIN)
    assert B.rank() == 4  # Smooth incidence, independent input directions.
    if z == 4:
        other = Matrix([[-1, 1], [0, -Rational(1, 3)]])
        point = ORIGIN | dict(zip(X, other))
        assert equations.xreplace(point) == zeros(4, 1)
        assert A.rank() == source.xreplace(point).rank() == 4
        return

    required = nilpotent_test(inputs)
    assert A.rank() == 3
    (v,) = A.nullspace()
    (w,) = A.T.nullspace()
    assert all(w) and v == Matrix([1, 0, 0, 1])
    # A source velocity along v has zero first derivative but its second
    # derivative cannot be cancelled by any acceleration A*x''.
    second = (v.T * hessian(w.dot(equations), list(X)).xreplace(ORIGIN) * v)[0]
    assert second != 0

    # Apply an ambient infinitesimal shear to just the fourth input.
    # In these graph coordinates its velocity is Q*shear*G.
    G, Q = charts[3]
    shear = E[:, 3] * E[0, :]
    motion = zeros(12, 1).col_join((Q * shear * G).reshape(4, 1))
    transverse = w.dot(B * motion)
    assert transverse != 0

    # The coordinate covector C pairs with delta by tr(C^T delta).
    # A deformation induced by an ambient L has delta=Q*L*G. Thus the
    # intrinsic conormal is the endomorphism G*C^T*Q under trace duality.
    covector = B.T * w / transverse
    maps = []
    for i, (G, Q) in enumerate(charts):
        C = covector[4*i:4*i+4, :].reshape(2, 2)
        conormal = G * C.T * Q
        assert conormal.rank() == 1 and conormal * G == zeros(4, 2)
        assert conormal * H0 == zeros(4, 2)
        assert H0.row_join(G).rank() == 3
        assert G.row_join(conormal).rank() == H0.row_join(conormal).rank() == 2
        maps.append(conormal)
    assert (maps[3] * shear).trace() == 1
    assert sum(maps, zeros(4)) == zeros(4)  # Common ambient motions preserve incidence.
    recovered = Matrix.hstack(*maps)
    assert recovered.rank() == recovered.row_join(H0).rank() == 2
    assert second + 2 * required * transverse == 0
    return second / transverse, maps


def main():
    pivots = [(0, 2)] * 4
    other = [(0, 2), (0, 1), (1, 3), (0, 3)]
    changes = [Matrix([[1, i+1], [1, i+2]]) for i in range(4)]
    for z in (3, 4):
        result = check(z, pivots, [eye(2)] * 4)
        assert check(z, other, changes) == result
        if z == 3:
            ratio, _ = result
            print("z=3: one double plane, rank 3, four active conormal lines recover H.")
            print(f"  Second derivative divided by transverse pairing = {ratio}.")
            print("  Modulo t^3 the first-order plane lift requires input shear 6*t^2.")
            print("  All four normalized ambient conormal maps agree across charts.")
        else:
            print("z=4: both solutions have rank 4 in both choices of input charts.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    main()

"""Exact flag-cell check of the eigenline family from ThreeFinalReview.md.
This is a test of the formulas, not a genericity or height-one proof.
Run python -B ThreeControls/bridge_points.py with SymPy.
"""
from itertools import combinations
from platform import python_version
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")
Y, t, eps = s.symbols("Y t eps")


def check(roots):
    r = len(roots)
    n = 2*r + 1
    p = s.prod(Y-a for a in roots).expand()
    A = s.zeros(r)
    for j in range(r-1):
        A[j+1,j] = 1
    for j in range(r):
        A[j,r-1] = -p.coeff(Y, j)
    assert A.charpoly(Y).as_expr().expand() == p
    I = s.eye(r)
    # Quotient by ell maps (z,w) to w + z*e_r in the 2r-block.
    ell = s.eye(n)
    ell[r, 0] = -1
    P = I[:, [r-1] + list(range(r-1))]
    flags = [ell]
    for M in [s.zeros(r), I, I/2, A*(I+A).inv()]:
        H = s.eye(n)
        H[r+1:, :r] = M*P
        flags.append(H)
    for H in flags:
        assert H.is_lower and list(H.diagonal()) == [1]*n
    # Polynomial eigenvector a(t), including the first-order direction.
    pquot = s.div(p, Y-t, Y)[0].expand()
    a = s.Matrix([pquot.coeff(Y, j) for j in range(r)])
    assert ((A-t*I)*a + p.subs(Y,t)*I[:,0]).applyfunc(s.expand).is_zero_matrix
    W = s.zeros(n,3)
    W[:,0] = ell[:,0]
    W[1:r+1,1] = W[1:r+1,2] = W[r+1:,2] = a
    assert W[[0,r,2*r],:].det() == 1
    # Normalize the common chart to certify distinct points and tangents.
    W = W*W[[0,r,2*r],:].inv()
    assert s.diff(W[r-1, 1], t) == 1
    # All nonautomatic rank tests, using the actual lower-cell flag matrices.
    tested = []
    for H, pivot in zip(flags, [1]+[r]*4):
        D = (H.adjugate()*W)[pivot:,:]
        tested.extend(s.expand(D[list(rows), :].det()) for rows in combinations(range(D.rows),3))
    # The gcd in the normalized chart parameter is the prescribed monic polynomial.
    assert s.Poly(s.gcd_list(tested), t).monic().as_expr() == p.subs(Y,t)
    for a0 in set(roots):
        assert (A-a0*I).rank() == r-1
        assert all(f.subs(t,a0) == 0 for f in tested)
        lifts = all(s.diff(f,t).subs(t,a0) == 0 for f in tested)
        assert lifts == (roots.count(a0)>1)
    print(f"Gr(3,{n}) with roots {roots} has {len(set(roots))} eigenlines, "
          f"{len(tested)} tested minors, gcd {s.factor(p.subs(Y,t))}.")


print("Python", python_version(), "SymPy", s.__version__)
for rank in [2, 3, 4]:
    check(list(range(2, rank+2)))
    check([2, 2] + list(range(3, rank+1)))

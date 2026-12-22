"""Two explicit pencils through the same ordinary tuple on Gr(3,5).
Run python -B checks/branch_pair.py from the project root. Uses SymPy.
The two calculations use a Klein pairing and a Segre parametrization.
"""
from itertools import combinations
from sympy import Matrix, Poly, QQ, expand, eye, symbols

assert __debug__
s, t, u, v, l, r = symbols('s t u v lambda mu')
a, b, c, d, e = [eye(5)[:, j] for j in range(5)]
A, B, C, D = d, a + e, e, a + c
w, z = b + c + e, b + d + e
K = [Matrix.hstack(*cols) for cols in (
    (b + d, a + b + e), (e, a + c), (c, a + b + d), (w, z))]
assert all(L.rank() == 2 for L in K)


def squarefree(form, x, y, degree):
    f = Poly(form.subs(x, 1), y, domain=QQ)
    assert f.degree() == degree and form.subs({x: 0, y: 1}) != 0
    assert f.gcd(f.diff()).degree() == 0
    assert expand(x**degree * f.as_expr().subs(y, y/x) - form) == 0


# Pencil I. H contains a line moving in span(a,b). Passing to the quotient
# gives four lines in projective 3-space. Use the polar pairing of their
# exterior squares. The original determinant calculation in pencil.py is
# independent of this construction.
line = s*a + t*b
gram = Matrix.zeros(4)
for i, j in combinations(range(4), 2):
    gram[i, j] = gram[j, i] = Matrix.hstack(line, K[i], K[j]).det()
quartic = expand(gram.det())
assert quartic == s**4 - 2*s**2*t**2 + 5*t**4
squarefree(quartic, s, t, 4)

# Pencil II. Keep line=b and the first three planes. V/<b> has basis
# A,B,C,D. The first two conditions identify a Segre quadric. The third
# requires a graph with matrix [[0,-1],[1,-1]].
frame = Matrix.hstack(b, A, B, C, D)
assert abs(frame.det()) == 1


def quotient(mat):
    return (frame.inv()*mat)[1:, :]


i, j, k, h = [eye(4)[:, q] for q in range(4)]
assert quotient(K[0]) == Matrix.hstack(i, j)
assert quotient(K[1]) == Matrix.hstack(k, h)
graph = Matrix.hstack(i + h, j - k - h)
assert Matrix.hstack(quotient(K[2]), graph).rank() == 2
assert graph[2:, :].det() == 1
H = Matrix.hstack(u*i + v*j, -v*k + (u-v)*h)
assert all(expand(H.row_join(quotient(P)).det()) == 0 for P in K[:3])
assert Matrix.hstack(w, z, e).rank() == 3
moving = Matrix.hstack(w, l*z + r*e)
assert moving.subs({l: 1, r: 0}) == K[3]
assert quotient(moving) == Matrix.hstack(-j+2*k+h, l*i + (l+r)*k)
f = expand(H.row_join(quotient(moving)).det())
expected = expand((l+r)*u**2 - (3*l+r)*u*v + l*v**2)
assert f in (expected, -expected)
q = Poly(f, u, v)
aa, bb, cc = [q.coeff_monomial(w) for w in (u*u, u*v, v*v)]
delta = expand(bb**2 - 4*aa*cc)
assert delta == 5*l**2 + 2*l*r + r**2
squarefree(delta, l, r, 2)
assert Matrix([aa, bb, cc]).jacobian([l, r]).rank() == 2
assert quartic.subs({s: 0, t: 1}) == delta.subs({l: 1, r: 0}) == 5
print("Gr(3,5), (2,1,1,1,1), same ordinary tuple, both discriminants 5.")
print("Moving 2 gives four distinct branch values:", quartic)
print("Moving 1 gives two distinct branch values:", delta)

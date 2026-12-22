"""Exact degree-five pencil on Gr(2,5), independent of Schubert calculus.

Run with python -B checks/branch_geometry.py. See BranchControl.md for the
geometric interpretation of the identities, including both infinities.
"""
from itertools import combinations

from sympy import (
    Matrix, Poly, QQ, cancel, diff, discriminant, expand, eye, gcd, groebner, rem,
    resultant, symbols, zeros,
)

if not __debug__:
    raise RuntimeError("Run this certificate with assertions enabled")

u, X, Y, Z, W, x, y, t = symbols("u X Y Z W x y t")
indices = range(5)
pairs = list(combinations(indices, 2))
e1, e2, e3, e4, e5 = (eye(5).col(i) for i in indices)


def wedge(a, b):
    """The incidence with ker(a) intersect ker(b), as a Pluecker row."""
    return Matrix([[a[i]*b[j] - a[j]*b[i] for i, j in pairs]])


def ideal_basis(equations, *variables):
    return list(groebner(equations, *variables, domain=QQ, order="lex"))


def reduced_degree(f, variable, degree):
    p = Poly(f, variable, domain=QQ)
    assert p.degree() == degree and p.gcd(p.diff()).degree() == 0


def coefficient_matrix(polys, modulus, size):
    rows = []
    for poly in polys:
        reduced = expand(rem(poly, modulus, x))
        rows.append([reduced.coeff(x, j) for j in range(size)])
    return Matrix(rows)


# The common linear section of the five stationary divisors.
points = [(-1, 1), (0, 1), (0, -1), (1, 1)]
fixed = [(e2, e1 + e3)] + [
    (a*e1 + b*e2 + e4, (a+b)*e1 + (a*a-1)*e2 + a*e3 + e5)
    for a, b in points
]
rows = Matrix.vstack(*(wedge(a, b) for a, b in fixed))
P = Matrix([u, X, Y, Z, u, X, Y, Z-Y, W-Z, u-X])
assert rows.rank() == P.jacobian([u, X, Y, Z, W]).rank() == 5
assert rows*P == zeros(5, 1)
assert Matrix.hstack(e3, e5-e2, e4).rank() == 3
num = (wedge(e3, e5-e2)*P)[0]
den = (wedge(e3, e4)*P)[0]
assert num == W-Z+u and den == Z-Y

# Each displayed ideal is compared over QQ, retaining its scheme structure.
p = dict(zip(pairs, P))
quadrics = [
    expand(p[i, j]*p[k, l] - p[i, k]*p[j, l] + p[i, l]*p[j, k])
    for i, j, k, l in combinations(indices, 4)
]
cubic = x**3-x+1
reduced_degree(cubic, x, 3)
aff = {u: 1, X: x, Y: y}
assert ideal_basis([q.subs(aff) for q in quadrics], Z, W, y, x) == (
    ideal_basis([Z-x**2, W-x*y, y**2-cubic], Z, W, y, x)
)
# u=0 forces X=Y=Z=0. W=1 resolves the local ring at that point.
assert quadrics[0].subs(u, 0) == -X**2
assert quadrics[2].subs({u: 0, X: 0}) == -Y**2
assert quadrics[3].subs({u: 0, X: 0, Y: 0}) == Z**2
local = [X-Y*Z, u-Y**2*Z, Y-Z**2*(1-Y**2+Y**3)]
assert ideal_basis([q.subs(W, 1) for q in quadrics], u, X, Y, Z) == (
    ideal_basis(local, u, X, Y, Z)
)
print("Stationary incidence: smooth y^2=x^3-x+1 with one smooth infinity, genus 1.")

# On the affine chart P is the vector of 2 by 2 minors of H.
aff.update({Z: x**2, W: x*y})
H = Matrix([[1, 0, -1, -x, -y], [0, 1, x, y, x**2]])
assert [rem(expand(H[:, [i, j]].det() - p[i, j].subs(aff)), y**2-cubic, y)
        for i, j in pairs] == [0]*10
# Base divisors of the stationary contractions (see the order check in the note).
assert H*e2 == Matrix([0, 1])
assert (wedge(e2, e5)*P)[0] == Y
for (a, b), (alpha, _) in zip(points, fixed[1:]):
    assert H*alpha == Matrix([a-x, b+y])
    assert b != 0 and b*b == cubic.subs(x, a)
    assert expand((wedge(alpha, e3)*P)[0]) == a*X + b*u - Z + Y
print("Pluecker degree 5, stationary mark degrees 3, moving mark degree 5.")

# t=N/D. The four affine poles are simple and N is nonzero there.
N, D = num.subs(aff), den.subs(aff)
assert N == x*y-x**2+1 and D == x**2-y
pole = x**4-cubic
n = N.subs(y, x**2)
reduced_degree(pole, x, 4)
assert gcd(pole, n) == 1


def tangent(f):
    return 2*y*diff(f, x) + diff(cubic, x)*diff(f, y)


# Critical points from the derivative on the smooth curve.
wr = expand(rem(D*tangent(N) - N*tangent(D), y**2-cubic, y))
A, B = wr.coeff(y, 0), wr.coeff(y, 1)
assert wr == expand(A+B*y)
assert A == x**5+x**4+x**3-2*x**2+4*x-1 and B == -2*(x**3+x+1)
norm = expand(A**2-B**2*cubic)
reduced_degree(norm, x, 10)
assert gcd(norm, B) == 1
Dc, Nc = x**2*B + A, -x*A + (1-x**2)*B  # B times D,N at y=-A/B
assert cancel(Dc - B*D.subs(y, -A/B)) == cancel(Nc - B*N.subs(y, -A/B)) == 0
assert gcd(norm, Dc) == 1
critical = Poly(resultant(norm, t*Dc-Nc, x), t, domain=QQ)
branch = critical.primitive()[1].as_expr()
reduced_degree(branch, t, 10)
assert branch == (
    108*t**10 + 36*t**8 - 544*t**7 + 875*t**6 + 86*t**5 - 101*t**4
    - 4706*t**3 - 1174*t**2 + 464*t + 5519
)
print("Five simple poles. Ten simple branch values, roots of", branch)

# Sections of weights 0,1,1,1,2: 1, 1/D, x/D, y/D, x^2/D^2.
# The leading matrix at the finite poles, scaled by N^2 in each column.
assert coefficient_matrix([n, x*n, x**2*n, x**2], pole, 4).det() == -1

# A separate calculation via the determinant on five sheets.
L = (1+t)*x**2-1
assert expand(t*D-N - (L-(x+t)*y)) == 0
assert expand((x+t)*x**2-L-n) == 0
F = expand((x+t)**2*cubic-L**2)
extra = t**3+t**2-1
assert expand(F.subs(x, -t) + extra**2) == 0
reduced_degree(extra, t, 3)
assert gcd(extra, cubic.subs(x, -t)) == gcd(extra, branch) == 1
disc = discriminant(F, x)
assert expand(disc + extra**2*branch) == 0
nums = [n**2, (x+t)*n, x*(x+t)*n, L*n, x**2*(x+t)**2]
change = coefficient_matrix(nums, F, 5).det(method="domain-ge")
den_prod = resultant(F, n, x)
assert expand(change + extra**3) == 0
assert expand(den_prod + extra**2) == 0
assert expand(disc*change**2 + branch*den_prod**4) == 0
print("Section weights (0,1,1,1,2). Squared evaluation determinant = -branch.")
print("The x-eliminant alone has an extra squared factor (t^3+t^2-1)^2.")

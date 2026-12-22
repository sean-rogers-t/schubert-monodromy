"""Exact controls for the one-input pencil theorem, independent of the Lean charts.

A moving maximal problem uses the dual Grassmannian and the Klein quadric.
The four-line control uses a direct parametrization of the first three
incidence conditions. All identities are polynomial identities over QQ.
Run from the root with python -B checks/pencil.py.
"""
from sympy import Matrix, Poly, QQ, diff, expand, eye, factor, symbols, zeros

assert __debug__
s, t, u, v = symbols("s t u v")


def discriminant(f):
    p = Poly(f, u, v)
    a, b, c = [p.coeff_monomial(w) for w in (u**2, u*v, v**2)]
    assert expand(f - a*u**2 - b*u*v - c*v**2) == 0
    return expand(b*b - 4*a*c)


def check_simple(delta, degree):
    p = Poly(delta.subs(s, 1), t, domain=QQ)
    assert p.degree() == degree and delta.subs({s: 0, t: 1}) != 0
    assert p.gcd(p.diff()).degree() == 0
    assert expand(delta - s**degree*p.as_expr().subs(t, t/s)) == 0


# Gr(3,5) with a moving line ell=(s,t,0,0,0) and four fixed 2-planes.
# H contains ell iff H^perp is a 2-plane in the span of the rows of Q.
ell = Matrix([s, t, 0, 0, 0])
Q = Matrix([[-t,s,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]])
assert Q*ell == zeros(4,1)
assert Q[:,[0,2,3,4]].det() == -t and Q[:,[1,2,3,4]].det() == s
fixed = [
    Matrix([[0,1],[1,1],[0,0],[1,0],[0,1]]),
    Matrix([[0,1],[0,0],[0,1],[0,0],[1,0]]),
    Matrix([[0,1],[0,1],[1,0],[0,1],[0,0]]),
    Matrix([[0,0],[1,1],[1,0],[0,1],[1,1]]),
]
# Coordinates (x,y) in order 01,02,03,23,31,12 have equation x.y=0.
pairs = [(0,1),(0,2),(0,3),(2,3),(3,1),(1,2)]
rows = []
for K in fixed:
    assert K[2:,:].rank() == 2  # disjoint from ell throughout
    B = Q*K
    rows.append([expand(B[[i,j],:].det()) for i,j in pairs])
R = Matrix(rows)
# Solve the four linear conditions for all [s:t], without dividing by s or t.
assert R[:3,3:] == eye(3)
M = -R[:3,:3]
assert (R[3:,:3] + R[3:,3:]*M).applyfunc(expand) == Matrix([[-t,t,s+t]])
x = Matrix([v-(s+t)*u,v,-t*u])
y = M*x
assert (R*x.col_join(y)).applyfunc(expand) == zeros(4,1)
basis = x.jacobian([u,v])
assert basis[[0,1],:].det() == -s-t and basis[[1,2],:].det() == t
f = expand(x.dot(y))
assert expand(f - (-t**2*(s+t)*u**2 + (3*t**2-s**2)*u*v + (s-t)*v**2)) == 0
delta = discriminant(f)
assert delta == s**4 - 2*s**2*t**2 + 5*t**4
check_simple(delta, 4)
# Independent discriminant from the polar pairing on the constraint rows.
gram = R[:,:3]*R[:,3:].T + R[:,3:]*R[:,:3].T
assert expand(gram.det() - delta) == 0
# At every branch the v^2 coefficient is a unit. Complete the square
# on u=1. A simple zero of the right hand side gives a smooth source.
assert delta.subs({s:1,t:1}) != 0
aff = f.subs({s:1,u:1})
assert expand(4*(1-t)*aff - (2*(1-t)*v + 3*t*t-1)**2 + delta.subs(s,1)) == 0
print("Moving maximal (3,2) verified quartic by two routes:", delta)
print("Four simple branch values, transverse infinity, no missing projective parameter.")

# Gr(2,4) with three fixed, pairwise skew coordinate, complementary
# and diagonal 2-planes. The lines meeting all three have the form below.
H = Matrix([[u,0],[v,0],[0,u],[0,v]])
for L in [eye(4)[:,:2], eye(4)[:,2:], eye(2).col_join(eye(2))]:
    assert H.row_join(L).det() == 0
moving = Matrix([[1,0],[0,s+t],[0,s-t],[1,0]])
q = expand(H.row_join(moving).det())
assert q == expand((s+t)*u**2 - (s-t)*v**2)
check_simple(discriminant(q), 2)
print("Four lines verified two simple branch values:", factor(discriminant(q)))

# A special pencil with two sections that cross. The fiber still has
# length two. In the chart u=s=1 the full curve is singular at v=t=0.
special = Matrix([[1,0],[0,0],[0,s],[0,t]])
bad = expand(H.row_join(special).det())
assert bad == expand(v*(t*u-s*v))
assert discriminant(bad) == t**2
g = bad.subs({u:1,s:1})
assert g.subs(t,0) == -v**2
assert all(expr.subs({t:0,v:0}) == 0 for expr in (g,diff(g,t),diff(g,v)))
assert g.subs(v,0) == 0 and g.subs(v,t) == 0
print("Negative control verified a double fiber at a crossing with trivial sheet action.")

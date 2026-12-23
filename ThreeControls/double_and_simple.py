"""Full graph minors for a Gr(3,7) control with two different local factors."""
from itertools import combinations
from platform import python_version
import sympy as sy

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

s, u = sy.symbols("s u")
I, Z = sy.eye(3), sy.zeros(3)
T = sy.Matrix([[1, 1, 0], [s, 1, 0], [0, 0, 3]])
e0 = sy.eye(7)[:1, :]
# Projection mod the first line, then mod A, B, graph(I), graph(T).
quotients = [sy.eye(7)[1:, :]]
for F in [Z.row_join(I), I.row_join(Z), (-I).row_join(I), (-T).row_join(I)]:
    quotients.append(e0.col_join(sy.zeros(3, 1).row_join(F)))

print("Python", python_version(), "SymPy", sy.__version__)
print("Rows of the plane matrix are ordered L, A1,A2,A3, B1,B2,B3.")
print("Invert 4-s by u. Use all 36 maximal minors for the five inputs.")

def chart(j):
    pivots = [0, j + 1, j + 4]
    G = sy.zeros(7, 3)
    coords = []
    for i in range(7):
        if i in pivots:
            G[i, pivots.index(i)] = 1
        else:
            for b in range(3):
                z = sy.Symbol(f'g{i}{b}')
                G[i, b] = z
                coords.append(z)
    minors = []
    for Q in quotients:
        P = Q * G
        minors.extend(sy.expand(P[list(rows), :].det()) for rows in combinations(range(P.rows), 3))
    assert len(minors) == 36
    y = G[2,1] if j == 0 else None
    E = sy.zeros(7,3)
    E[0,0] = E[j+1,1] = E[j+4,2] = 1
    if j == 0:
        E[2,1] = E[5,2] = y
    expect = list(G - E)
    if j == 0:
        expect.append(y**2 - s)
    assert len(coords) == 12
    for special in (True, False):
        if special:
            actual = [f.subs(s,0) for f in minors]
            predicted = [f.subs(s,0) for f in expect]
            variables = coords
        else:
            unit = u*(4-s)-1
            actual, predicted = minors + [unit], expect + [unit]
            variables = coords+[u,s]
        def reduced(gens):
            return list(sy.groebner(gens,*variables,domain=sy.QQ,order='grevlex'))
        B, C = reduced(actual), reduced(predicted)
        assert B == C, (B,C)
        print('pivot',j+1,'special' if special else 'family','ideal matches, basis size',len(B))
    if j == 0:
        print('ramified chart eliminates to y^2=s, with y=g21=g52')
    else:
        print('ordinary chart eliminates to a single copy of the base')

chart(0)
chart(2)
x,y,z = sy.symbols('x y z')
v = sy.Matrix([x,y,z])
pair = v.row_join(T*v)
eq = [sy.expand(pair[list(rows),:].det()) for rows in combinations(range(3),2)]
assert eq == [s*x**2-y**2, 2*x*z-y*z, -s*x*z+2*y*z]
assert sy.expand(2*eq[1]+eq[2]-(4-s)*x*z)==0
print('All solutions have x or z nonzero. The two graph charts are disjoint on the localized base.')
print('Full fiber at s=0 gives lengths 2 and 1. One transposition fixes a third solution.')

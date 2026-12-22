"""Exact checks of the audit examples, over Q except for a second mod-7 test.
Run python verify_branch.py with SymPy and assertions enabled. No network.
"""
from itertools import combinations, combinations_with_replacement
import sympy as S

if not __debug__:
    raise RuntimeError("Run without -O.")

t, x, z, h = S.symbols("t x z h")
data = (5, 4, 3, 1, 1, 1)
def pieri(rows):
    assert sum(rows) == 15
    shapes = [q[::-1] for q in combinations_with_replacement(range(6), 3)]
    counts = {(0, 0, 0): 1}
    for r in rows:
        new = {}
        for (a, b, c), n in counts.items():
            for u, v, w in shapes:
                if u >= a >= v >= b >= w >= c and u+v+w == a+b+c+r:
                    new[u,v,w] = new.get((u,v,w),0)+n
        counts = new
    return counts.get((5,5,5),0)

d, N1, R12, R13 = [pieri(rows) for rows in [
    data, (1,4,4,3,1,1,1), (4,5,3,1,1,1), (4,4,4,1,1,1)]]
assert (d,N1,R12,R13) == (3,12,3,6)
b = 5*d - 2*N1 + 3*R12 + 2*R13
print("Schubert numbers d, N1, R12, R13:",d,N1,R12,R13)
print("Predicted branch count:", b)
assert b == 12

# The restricted cover. The first moving vector is (1,t), the second
# marked vector (1,x). The third is a projective vector in the next block.
blocks = [
    S.Matrix([[-1,-1,1,1],[0,0,0,1],[0,1,1,-1]]),
    S.Matrix([[1,0,-1,1],[1,1,-1,-1],[0,-1,-1,-1]]),
    S.Matrix([[1,0,-1,1],[1,0,-1,0],[0,1,-1,1]])]
C = S.Matrix.vstack(*[(B[:,0]+t*B[:,1]).cross(B[:,2]+x*B[:,3]).T for B in blocks])
# Rebuild independently as 8-dimensional incidence determinants.
E = S.eye(8)
p, w = E[:,0]+t*E[:,1], E[:,2]+x*E[:,3]
u0,u1,u2 = S.symbols("u0 u1 u2")
u = u0*E[:,4]+u1*E[:,5]+u2*E[:,6]
for j,B in enumerate(blocks):
    M = B.row_join(S.eye(3)).row_join(S.zeros(3,1))
    assert M.rank()==3
    K = S.Matrix.hstack(*M.nullspace())
    assert K.shape==(8,5)
    det8 = S.Matrix.hstack(p,w,u,K).det(method="domain-ge")
    det3 = (C*S.Matrix([u0,u1,u2]))[j]
    ratio = S.cancel(det8/det3)
    assert ratio.is_Rational and ratio != 0
F = S.expand(C.det())
assert F == S.expand((t**3-2*t**2+4*t+3)*x**3+(t**3-2*t**2-5*t-4)*x**2+
             (-4*t**3-5*t**2+2*t+1)*x+2*t**3-t**2-t)
print("Determinantal cubic:",F)
# Compute the binary discriminant by two formulas, including infinity.
a,b1,c,e = S.Poly(F,x).all_coeffs()
D = S.expand(b1**2*c**2-4*a*c**3-4*b1**3*e-27*a**2*e**2+18*a*b1*c*e)
assert S.expand(D-S.discriminant(F,x))==0
assert S.degree(D,t)==12 and S.Poly(D,t).LC()==12
assert S.discriminant(S.Poly(F,t).LC(),x)==12
assert S.gcd(D,D.diff(t))==1
assert S.gcd(a,S.gcd(b1,S.gcd(c,e)))==1
D7 = S.Poly(D,t,modulus=7)
assert D7.degree()==12 and S.gcd(D7,D7.diff()).degree()==0
assert int(D7.resultant(D7.diff())) % 7 == 1
print("Binary discriminant:",D)
print("Degree 12, coefficient at infinity 12, gcd over Q is 1, resultant mod 7 is 1.")
# Independently check smoothness by all four affine charts of P^1 x P^1.
for ti in (False,True):
    for xi in (False,True):
        G = F
        if ti: G = S.cancel(t**3*G.subs(t,1/t))
        if xi: G = S.cancel(x**3*G.subs(x,1/x))
        gb = S.groebner([G,G.diff(x),G.diff(t)],x,t,domain=S.QQ)
        assert list(gb)==[1]
print("Jacobian ideal is the unit ideal on each of the four charts.")

# A different 1-parameter test on the ambient marked incidence space.
# These are local frames in H and Q*, not the preceding pencil of data.
v = [S.Matrix(q) for q in [(1,0,0),(0,1,0),(1,1,h),(1,2,1),(1,3,4),(1,5,6)]]
bad = [I for I in combinations(range(6),3)
       if S.Matrix.hstack(*(v[j] for j in I)).det().subs(h,0)==0]
assert bad==[(0,1,2)] and S.Matrix.hstack(*v[:3]).det()==h
U = [[S.Matrix([r**j for j in range(5)]) for r in range(q,q+weight)]
     for weight,q in zip(data,(0,5,9,12,13,14))]
assert [S.Matrix.hstack(*w).rank() for w in U]==list(data)
L = S.Matrix.hstack(*[S.kronecker_product(line,u) for line,group in zip(v,U)
                        for u in group])
assert L.shape==(15,15) and L.subs(h,0).rank()==13
J = S.factor(L.det(method="domain-ge"))
assert S.expand(J+2006581248*h**2*(155*h-36))==0
# Verify by interpolation. Only the three columns for v3 depend on h.
for b0 in (0,1,2,3,4):
    assert J.subs(h,b0)==L.subs(h,b0).det(method="bareiss")
print("Independent frame path, rank at zero 13, determinant:",J)
print("All exact checks passed with SymPy",S.__version__)

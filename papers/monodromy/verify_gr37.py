"""Exact check of the Gr(3,7) pencil in the accompanying audit.
Python 3 with SymPy. Run without -O. All calculations take place over Q.
The geometric deductions (normalization, branching and monodromy) are in the note.
"""
from itertools import combinations_with_replacement
import sympy as S

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are enabled.")

# K1,K2,K3 are the coordinate two-planes in C^6 inside C^7.
# Extend the following covectors by zero in the seventh coordinate.
A = S.Matrix([[-2,-2,-2, 0,-1, 0],
              [ 0, 2,-1, 2,-2, 2],
              [-1, 1, 1, 2, 0, 2]])
B = S.Matrix([[ 1, 2, 0,-2,-2, 0],
              [ 1, 0, 1, 1, 2,-1],
              [ 2,-1,-1,-1,-2,-1]])
R = S.Matrix([[ 0,-1,-1, 2, 2, 0],
              [ 2, 2,-1, 1, 1, 2],
              [ 0, 2, 0, 0, 1,-1],
              [ 1, 1, 2,-1, 1, 0]])
assert (A.rank(), B.rank(), R.rank()) == (3, 3, 4)
x, y, z, t = S.symbols("x y z t")
C = R[:3,:].copy()
C[2,:] += t*R[3,:]
H = S.diag(S.Matrix([1,x]), S.Matrix([1,y]), S.Matrix([1,z]))
assert H.shape == (6,3)
eq = [S.expand((D*H).det()) for D in (A,B,C)]
w = S.Matrix([1,y,z,y*z])
M = S.Matrix([[S.Poly(f,y,z).coeff_monomial(q) for q in w] for f in eq])
assert (M*w-S.Matrix(eq)).applyfunc(S.expand) == S.zeros(3,1)
print("Rows of the three equations in (1,y,z,yz)")
for row in M.tolist():
    print(row)
v = S.Matrix([(-1)**j*M[:,[h for h in range(4) if h!=j]].det() for j in range(4)])
assert (M*v).applyfunc(S.expand) == S.zeros(3,1)
raw = S.expand(v[0]*v[3]-v[1]*v[2])
F = S.Poly(raw,x,t).primitive()[1].as_expr()
assert S.degree(F,x)==6 and S.degree(F,t)==2
assert S.Poly(F,t).content() == 1 and S.Poly(F,x).content() == 1
# Independent reconstruction on the Segre surface. Here the cofactors are
# specialized at the projective kernel line only where its first entry is nonzero.
assert S.degree(v[0],x) < 6 and v[0]!=0
assert S.expand(v[0]*(M[:,0]*v[0]+M[:,1]*v[1]+M[:,2]*v[2])+M[:,3]*v[1]*v[2]+M[:,3]*raw)==S.zeros(3,1)
print("Primitive F(x,t) =",F)
def squarefree_test(poly, var, shape):
    unit, parts = S.sqf_list(poly, var)
    assert sorted((int(S.degree(h,var)),e) for h,e in parts)==shape
    assert S.expand(unit*S.prod(h**e for h,e in parts)-poly)==0
    rad = S.Poly(S.prod(h for h,e in parts),var,domain=S.QQ)
    assert rad.gcd(rad.diff()).degree()==0
    print("Degrees and multiplicities in",var,shape)
    for h,e in parts:
        print("multiplicity",e,":",h)
    return parts
Dt = S.discriminant(F,t)
Dx = S.discriminant(F,x)
squarefree_test(Dt,x,[(4,1),(4,2)])
squarefree_test(Dx,t,[(4,2),(12,1)])
assert S.Poly(S.gcd(Dx,S.Poly(F,x).LC()),t).degree()==0
# Verify the x-discriminant by independent Sylvester determinants at 21
# rational parameters. The discriminant has degree at most 2*(2*6-2)=20.
for a in range(21):
    f = S.Poly(F.subs(t,a),x)
    assert f.degree()==6
    p,q=f.all_coeffs(),f.diff().all_coeffs()
    sylvester=S.Matrix([[0]*i+p+[0]*(4-i) for i in range(5)] +
                       [[0]*i+q+[0]*(5-i) for i in range(6)])
    assert -sylvester.det(method='bareiss') == f.LC()*Dx.subs(t,a)
print("Sylvester checks passed at 21 parameters.")
# Independently eliminate the homogeneous z variable from A and B.
T = S.Matrix([[S.Poly(f,z).coeff_monomial(q) for q in (1,z)] for f in eq[:2]])
G = 30*x*(x+1)*y**2+(17*x**2+75*x+46)*y+18*x**2-7*x-29
assert S.expand(T.det() - 2*G) == 0
assert S.Poly(G,y).content()==1 and S.degree(G,x)==2
quartic = S.Poly(S.discriminant(G,y),x)
assert quartic.degree()==4 and quartic.gcd(quartic.diff()).degree()==0
stack = M[0:2,:].col_join(M[2:3,:].subs(t,0)).col_join(M[2:3,:].diff(t))
h = S.expand(stack.det())
assert S.degree(h,x)==4
assert S.expand(Dt-quartic.as_expr()*h**2/4)==0
print("Eliminating z gives G =",G)
print("y-discriminant of G =",quartic.as_expr())
print("Stacked determinant =",h)
# Independent horizontal-strip Pieri count in the 3-by-4 rectangle.
shapes=[tuple(reversed(q)) for q in combinations_with_replacement(range(5),3)]
counts={(0,0,0):1}
for weight in (3,3,3,1,1,1):
    after={}
    for lam,val in counts.items():
        for mu in shapes:
            if (sum(mu)-sum(lam)==weight and
                    mu[0]>=lam[0]>=mu[1]>=lam[1]>=mu[2]>=lam[2]):
                after[mu]=after.get(mu,0)+val
    counts=after
assert counts == {(4,4,4):6}
print("Pieri count:",counts)
print("All exact checks passed. SymPy version",S.__version__)

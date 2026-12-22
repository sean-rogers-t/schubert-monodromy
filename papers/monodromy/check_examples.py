"""Independent checks of the examples in Section 7 over the rational numbers.
No software beyond Python and SymPy is needed. Run with assertions enabled.
The calculation checks the examples and does not prove the general claims.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import sympy as sp

if not __debug__:
    raise RuntimeError("Use Python without -O")


@lru_cache(None)
def pieri(k, m, rows):
    """Integrate single-row Schubert classes by horizontal-strip addition."""
    assert sum(rows) == k*m
    if max(rows) > m:
        return 0
    shapes = [tuple(reversed(s)) for s in combinations_with_replacement(range(m+1), k)]
    counts = {(0,)*k: 1}
    for a in rows:
        new = {}
        for lam, count in counts.items():
            for mu in shapes:
                if (sum(mu) == sum(lam)+a and
                    all(mu[h] >= lam[h] for h in range(k)) and
                    all(lam[h] >= mu[h+1] for h in range(k-1))):
                    new[mu] = new.get(mu, 0) + count
        counts = new
    return counts.get((m,)*k, 0)


def alternant(k, m, rows):
    """Distinct computation by the Schur alternant coefficient.

    Multiplying by the Vandermonde, the monomial with exponents
    (m+k-1, ..., m) occurs only for the rectangular Schur function.
    """
    x = sp.symbols(f"x0:{k}")
    f = sp.prod(x[i]-x[j] for i,j in combinations(range(k), 2))
    for a in rows:
        complete = sum(sp.prod(term) for term in combinations_with_replacement(x, a))
        f = sp.Poly(f*complete, *x).as_expr()
    return sp.Poly(f, *x).coeff_monomial(tuple(m+k-1-i for i in range(k)))


def degree(k, m, rows, i):
    """Check the right hand side of (10). Index i in this code starts at zero."""
    def number(data):
        part = tuple(sorted(data))
        direct = pieri(k, m, part)
        assert direct == alternant(k, m, part)
        return direct
    d = number(rows)
    b = list(rows)
    b[i] -= 1
    N = number(b+[1])
    R = {}
    for j,a in enumerate(rows):
        if i != j and a>1:
            c = b.copy()
            c[j] += 1
            R[j+1] = number(c)
    branch = rows[i]*d + (len(rows)-k-m)*N + sum((rows[j-1]-1)*v for j,v in R.items())
    assert branch % 2 == 0
    genus = 1-d+branch//2
    print(f"Gr({k},{k+m}), i={i+1}, d={d}, N={N}, R={R}, b={branch}, g={genus}")
    return d, branch, genus


def moving_point():
    """Recover the Gram determinant and the complementary binary discriminant."""
    e = sp.eye(5)
    t = sp.symbols("t")
    p = e[:,0]+t*e[:,4]
    pairs = [("10011","10100"),("01101","00010"),("00101","01110"),("11100","01001")]
    spaces = [sp.Matrix([[int(b) for b in s] for s in pair]).T for pair in pairs]
    assert all(K.rank()==2 for K in spaces)
    G = sp.Matrix([[sp.Matrix.hstack(p,A,B).det() for B in spaces] for A in spaces])
    assert G == sp.Matrix([[0,1-t,1+t,-1],[1-t,0,1,1+t],[1+t,1,0,2+t],[-1,1+t,2+t,0]])
    F = sp.expand(G.det())
    assert F == 4*t**4+12*t**3+5*t**2-4*t+8
    assert sp.discriminant(F,t) == 4211712
    print("Moving point Gram determinant:",F)
    print("Quartic discriminant:",sp.discriminant(F,t))

    # Solve the four incidence equations in the six Plucker coordinates
    # directly. Substitute a nullspace basis into the Plucker relation.
    M = sp.Matrix([[sp.Matrix.hstack(p,e[:,i],e[:,j],A).det()
                    for i,j in combinations(range(1,5),2)] for A in spaces])
    P,Q = M.nullspace()
    z = sp.symbols("z")
    v = z*P+Q
    binary = sp.cancel(v[0]*v[5]-v[1]*v[4]+v[2]*v[3])
    ratio = sp.factor(sp.discriminant(binary,z)/F)
    assert ratio != 0
    for factor in sp.fraction(ratio):
        assert all(e%2 == 0 for _,e in sp.factor_list(factor,t)[1])
    print("Binary discriminant divided by Gram determinant:",ratio)


if __name__ == "__main__":
    assert degree(3,2,(2,1,1,1,1),0)==(2,4,1)
    assert degree(3,4,(3,3,3,1,1,1),5)==(6,12,1)
    moving_point()
    print("All exact checks passed. SymPy version",sp.__version__)

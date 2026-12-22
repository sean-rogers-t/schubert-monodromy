"""Independent exact checks for quotient Grassmannian charts.

Run with python checks/atlas.py. No external packages are needed.
The first ring is finite. For the infinite second ring we verify exact
identities in its fraction field and exhaust all vectors after nonflat
base change to the quotient by 30. Neither test uses the Lean code.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def reduce_vectors(vectors, m):
    return {tuple(c % m for c in v) for v in vectors}


def finite_ring():
    """The row (2,3) is surjective over Z/1800 but neither column is a unit.

    The rings for D(2), D(3), D(6) are Z/225, Z/200, Z/25 respectively.
    Compare the two graph equations with the original quotient kernel.
    """
    n = 1800
    assert gcd(2, 3, n) == 1 and gcd(2, n) > 1 and gcd(3, n) > 1
    a = 3 * pow(2, -1, 225) % 225
    b = 2 * pow(3, -1, 200) % 200
    assert (a, b) == (114, 134) and a * b % 25 == 1

    # Change the second chart by a nilpotent on the overlap. All residue
    # fields on that overlap see the original transition.
    bad = b + 5
    assert a * bad % 5 == 1 and a * bad % 25 == 21
    assert (bad - b) % 25 and (bad - b)**2 % 25 == 0
    glued, wrong, original = set(), set(), set()
    for x, y in product(range(n), repeat=2):
        if (2*x + 3*y) % n == 0:
            original.add((x, y))
        if (x + a*y) % 225 == 0:
            if (b*x + y) % 200 == 0:
                glued.add((x, y))
            if (bad*x + y) % 200 == 0:
                wrong.add((x, y))
    assert glued == original == {((-3*t) % n, (2*t) % n) for t in range(n)}
    assert reduce_vectors(glued, 225) == {(-a*t % 225, t) for t in range(225)}
    assert reduce_vectors(glued, 200) == {(t, -b*t % 200) for t in range(200)}
    assert len(glued) == n and len(wrong) == 360
    assert not any(gcd(x, y, n) == 1 for x, y in wrong)
    assert [len(reduce_vectors(wrong, m)) for m in (225, 200)] == [45, 40]
    print("Z/1800: 3,240,000 pairs checked. Correct charts recover all 1,800 kernel vectors.")
    print("  Residue-only agreement yields 360 vectors and fails to recover either chart.")


# Pairs represent a + b*s with s^2 = -5.
def mul(x, y):
    a, b = x
    c, d = y
    return a*c - 5*b*d, a*d + b*c


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mod(x, m):
    return x[0] % m, x[1] % m


def nonfree_ideal():
    """The quotient R^2 -> I = (2,1+s) for R = Z[s]/(s^2+5).

    Its Z-basis (2,1+s) gives a sublattice of index two, closed under s.
    A generator would have multiplication determinant a^2+5b^2 = 2.
    The search bounds follow from positivity, so the norm test is exact.
    """
    two, w, s = (2, 0), (1, 1), (0, 1)
    assert two[0]*w[1] - two[1]*w[0] == 2
    for z in (two, w):
        a, b = mul(z, s)
        assert (a - b) % 2 == 0
    assert not any(a*a + 5*b*b == 2
                   for a in range(-isqrt(2), isqrt(2) + 1)
                   for b in range(-isqrt(2//5), isqrt(2//5) + 1))

    # A section on I sends z to (-z, (1-s)z/2). Check integrality and
    # the section identity on its two basis elements.
    u = (Fraction(1, 2), Fraction(-1, 2))
    for z in (two, w):
        v = mul(u, z)
        assert all(t.denominator == 1 for t in v)
        assert add(mul((-2, 0), z), mul(w, v)) == z
    a = (Fraction(1, 2), Fraction(1, 2))
    b = (Fraction(1, 3), Fraction(-1, 3))
    assert mul(two, a) == w and mul(w, b) == two and mul(a, b) == (1, 0)
    print("Z[s]/(s^2+5): exact index, norm obstruction, splitting and pivot identities checked.")

    # D(2), D(3), D(6) after base change to R/30R have coefficients
    # modulo 15, 10 and 5. The last ring retains the nonzero nilpotent s.
    a15 = mod(mul(w, (pow(2, -1, 15), 0)), 15)
    b10 = mod(mul((1, -1), (pow(3, -1, 10), 0)), 10)
    assert mod(mul(a15, b10), 5) == (1, 0)
    assert mod(s, 5) != (0, 0) and mod(mul(s, s), 5) == (0, 0)
    glued, original, naive = set(), set(), set()
    for x0, x1, y0, y1 in product(range(30), repeat=4):
        x, y = (x0, x1), (y0, y1)
        t = x + y
        if mod(add(x, mul(a15, y)), 15) == (0, 0) and mod(add(mul(b10, x), y), 10) == (0, 0):
            glued.add(t)
        r, k = add(mul(two, x), mul(w, y))
        # The actual target is I/30I, with coordinates in the basis (2,1+s).
        assert (r - k) % 2 == 0
        if (r - k)//2 % 30 == 0 and k % 30 == 0:
            original.add(t)
        # Composing with I/30I -> R/30R can enlarge the kernel.
        if r % 30 == 0 and k % 30 == 0:
            naive.add(t)
    assert glued == original and len(glued) == 900
    assert original < naive and len(naive) == 1800
    assert reduce_vectors(glued, 15) == {
        mod(mul((-a15[0], -a15[1]), y), 15) + y for y in product(range(15), repeat=2)}
    assert reduce_vectors(glued, 10) == {
        x + mod(mul((-b10[0], -b10[1]), x), 10) for x in product(range(10), repeat=2)}
    print("  Modulo 30: 810,000 pairs checked. Gluing recovers the 900-vector kernel.")
    print("  Replacing I/30I by its image in R/30R would give 1,800 vectors.")


def rank_two():
    """Check ordered pivot changes over Z/4 independently by kernel enumeration.

    All normalized 2 by 4 matrices with first block the identity are
    included. The residue rank test rejects nonzero determinants that
    are not units. A noncommuting example distinguishes matrix order.
    """
    from itertools import permutations

    pairs = list(permutations(range(4), 2))
    I = ((1, 0), (0, 1))
    vectors = list(product(range(4), repeat=4))

    # Matrices are stored by columns. apply(B, A) is the product B A.
    def apply(B, A):
        return tuple(((B[0][0]*x+B[1][0]*y) % 4, (B[0][1]*x+B[1][1]*y) % 4)
                     for x, y in A)

    def kernel(M):
        return {v for v in vectors if all(
            sum(v[j]*M[j][i] for j in range(4)) % 4 == 0 for i in (0, 1))}

    def block(M, p):
        return M[p[0]], M[p[1]]

    def normalize(M, p):
        (a, c), (b, d) = block(M, p)
        det = (a*d-b*c) % 4
        if not det % 2:
            return None, det
        inv = pow(det, -1, 4)
        Q = ((inv*d % 4, -inv*c % 4), (-inv*b % 4, inv*a % 4))
        return apply(Q, M), det

    triples = noncommuting = nonunits = 0
    for a, b, c, d in product(range(4), repeat=4):
        M = I + ((a, c), (b, d))
        K = kernel(M)
        assert len(K) == 16
        charts = {q: normalize(M, q) for q in pairs}
        for q, (N, det) in charts.items():
            restricted = {tuple(v[i] for i in range(4) if i not in q) for v in K}
            assert (len(restricted) == 16) == (N is not None)
            if N is None:
                nonunits += det == 2
                continue
            assert block(N, q) == I and kernel(N) == K
            assert apply(block(M, q), N) == M
            for r, (T, _) in charts.items():
                assert normalize(N, r)[0] == T
                if T is not None:
                    triples += 1
                    assert apply(block(M, q), block(N, r)) == block(M, r)
                    noncommuting += apply(block(N, r), block(M, q)) != block(M, r)
    assert noncommuting and nonunits
    print(f"Rank two over Z/4: 256 matrices, {triples} valid ordered triples, "
          f"{noncommuting} detect reversed matrix order.")
    print(f"  Excluded {nonunits} pivot choices of determinant 2.")


def relative_presentations():
    """Two presentations of the Z-module Z/4 + Z/2, with rank-one quotients.

    Over local Z/2^j the quotient is free. Primitive rows up to scaling
    enumerate its distinct kernels. Adding a redundant generator z=x+y
    must not alter them. Reducing the annihilator (4) to its radical (2)
    would lose lifts at Z/4.
    """
    counts = []
    for m in (2, 4, 8, 16):
        def orbits(d, rel):
            units = range(1, m, 2)
            return {min(tuple(t*x % m for x in row) for t in units)
                    for row in product(range(m), repeat=d)
                    if any(x % 2 for x in row) and rel(*row)}

        def relations(x, y):
            return 4*x % m == 0 and 2*y % m == 0

        small = orbits(2, relations)
        big = orbits(3, lambda x, y, z: relations(x, y) and (x+y-z) % m == 0)
        assert big == {(x, y, (x+y) % m) for x, y in small}
        counts.append(len(small))
        if m == 4:
            assert small == {(1, 0), (1, 2)}
            assert not orbits(2, lambda x, y: 2*x % m == 0 and 2*y % m == 0)
    assert counts == [3, 2, 0, 0]
    print("Z/4 + Z/2: two presentations agree on all rank-one quotients over Z/2^j, j=1..4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    finite_ring()
    nonfree_ideal()
    rank_two()
    relative_presentations()

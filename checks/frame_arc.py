"""Independent exact controls for the local branch and frame-curve lemmas.

Run with python checks/frame_arc.py. These are examples, not a proof of
genericity. Rational arithmetic tests two ways of extracting first and
second coefficients. Matrices are represented here by their columns.
"""

from fractions import Fraction as Q
from itertools import product
from random import Random


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c * a for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


def times(A, x):
    return tuple(sum(a*b for a, b in zip(row, x, strict=True))
                 for row in zip(*A, strict=True))


def compose(A, B):
    return tuple(times(A, col) for col in B)


def rank(A):
    rows = [list(map(Q, r)) for r in zip(*A, strict=True)]
    h = 0
    for j in range(len(A)):
        pivot = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[h], rows[pivot] = rows[pivot], rows[h]
        rows[h] = scale(1 / rows[h][j], rows[h])
        for i in range(h+1, len(rows)):
            rows[i] = sub(rows[i], scale(rows[i][j], rows[h]))
        h += 1
    return h


def determinant(A):
    (a, c), (b, d) = A
    return a*d - b*c


def inverse(A):
    (a, c), (b, d) = A
    r = Q(1, determinant(A))
    return (scale(r, (d, -c)), scale(r, (-b, a)))


def matrix_sum(A, B):
    return tuple(add(u, v) for u, v in zip(A, B, strict=True))


def shift(X, D, t):
    return matrix_sum(X, tuple(scale(t, col) for col in D))


def frame(X, l, v, G, B):
    # Reconstruct the input by adding the indicated combination of all
    # tail columns to the marked vector (v, X v) on the graph.
    tails = tuple(g + add(times(X, g), b) for g, b in zip(G, B, strict=True))
    leading = add(v + times(X, v), times(tails, l))
    return (leading,) + tails


def check_fold():
    # Four lines in P^3. At t=0 the kernel is scalar graph motion.
    I = ((1, 0), (0, 1))
    marks = range(4)
    for t in (Q(0), Q(1, 7), Q(-1, 7), Q(3, 5), Q(11, 13)):
        rows = []
        for s in marks:
            v, g = (1, s), (0, s**3)
            X = shift(I, I, t-1)
            F = frame(X, (-t,), add(v, scale(t, g)), (g,), (sub(v, scale(t, g)),))
            assert F == (v + scale(t**2, g), g + v)
            # For a candidate graph [[a,b],[c,d]], rank drop of projected
            # columns is linear in (c, d-a, b, det-t²).
            row = (1, s, -s**2 + t*t*s**6, s**3)
            rows.append(row)
            for a, b, c, d in product(range(-1, 2), repeat=4):
                A = ((a, c), (b, d))
                projected = tuple(sub(u[2:], times(A, u[:2])) for u in F)
                assert determinant(projected) == sum(p*q for p, q in zip(
                    row, (c, d-a, b, determinant(A)-t*t), strict=True))
        assert rank(tuple(zip(*rows, strict=True))) == 4
        # Therefore c = b = d-a = 0 and a² = t², including as an ideal.
        # The independent linearized system has corank one only at zero.
        J = tuple((1, s, -s**2 + t*t*s**6, 2*t*s**3) for s in marks)
        assert rank(J) == (4 if t else 3)
    print("Four-line fold: direct incidence gives a²=t² at five rational samples.")


def check_shears():
    rand = Random(55109)

    def vector(n):
        return tuple(rand.randrange(-4, 5) for _ in range(n))

    def matrix(m, n):
        return tuple(vector(m) for _ in range(n))

    n = 0
    for k, m, d in ((2, 2, 1), (3, 4, 2), (4, 3, 2)):
        for _ in range(25):
            X, D = matrix(m, k), matrix(m, k)
            l, dl = vector(d), vector(d)
            G, B, v = matrix(k, d), matrix(m, d), vector(k)
            F = frame(X, l, v, G, B)

            def at(t):
                return frame(shift(X, D, t), add(l, scale(t, dl)), v, G, B)

            for j, col in enumerate(F):
                linear = (0,)*k + times(D, col[:k])
                if j == 0:
                    linear = add(linear, times(F[1:], dl))
                # Extract the linear coefficient by four-point interpolation.
                odd1 = sub(at(1)[j], at(-1)[j])
                odd2 = sub(at(2)[j], at(-2)[j])
                assert scale(Q(1, 12), sub(scale(8, odd1), odd2)) == linear
                n += 1
    print(f"Shear velocities: {n} exact column comparisons.")


def check_chart():
    def top(F):
        return tuple(c[:2] for c in F)

    def normalized(F):
        return compose(F, inverse(top(F)))

    F = ((2, 1, 1, 1), (1, 3, 0, 1))
    for x in range(-9, 10):
        H = ((1, x), (-x, 1))
        assert normalized(compose(F, H)) == normalized(F)
    assert top(normalized(F)) == ((1, 0), (0, 1))
    bad = ((1, 0, 1, 1), (2, 0, 0, 1))
    assert rank(bad) == 2 and determinant(top(bad)) == 0
    print("Chart normalization: 19 frame changes and a full-rank bad pivot.")


def check_jets():
    # Use univariate jets instead of the iterated dual numbers used in Lean.
    def mul(x, y):
        return tuple(sum(x[i]*y[n-i] for i in range(n+1)) for n in range(3))

    def inv(x):
        a, b, c = x
        t = Q(1, a)
        return (t, -b*t*t, b*b*t*t*t-c*t*t)

    one = (1, 0, 0)
    tested = 0
    for i in [Q(t, 3) for t in range(-10, 11) if t != -3]:
        for u, v, s, r in product(range(-1, 2), repeat=4):
            x, y = (i, u, s), (i*i, v, r)
            a = sub(y, mul(x, x))
            c, d = add(x, one), add(one, add(mul(x, x), mul(y, y)))
            # z=x³+(y²−2yx²+x⁴)d/(x+1). Parameters: a=y−x² and b=z−x³.
            x2 = mul(x, x)
            quad = add(sub(mul(y, y), scale(2, mul(y, x2))), mul(x2, x2))
            z = add(mul(x, x2), mul(mul(quad, d), inv(c)))
            b = sub(z, mul(x, x2))
            assert mul(c, b) == mul(mul(a, a), d)
            assert b[:2] == (0, 0)
            assert b[2] == (v-2*i*u)**2 * (1+i*i+i**4) / (1+i)
            assert (b[2] != 0) == (v != 2*i*u)
            # A vanishing factor is not a unit and loses the second jet.
            assert mul(b, sub(x, (i, 0, 0))) == (0, 0, 0)
            tested += 1
    print(f"Second jets: {tested} rational arcs with nonzero and vanishing-factor controls.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_fold()
    check_shears()
    check_chart()
    check_jets()

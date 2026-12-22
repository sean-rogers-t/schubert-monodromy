"""Independent exact checks for ordered pair coordinates.

Run python checks/pair_audit.py (SymPy). Construct the four-line
problem and its variants with exactly two conjugate solutions over
Q(sqrt(2)). Solve the original linear incidence equations for each
solution, then compare the recovery formulas on every pivot chart.

Separately count abstract pair strata in the UNFRAMED Grassmannians.
This does not use the number of slots in the Lean proof.
"""
from itertools import combinations, combinations_with_replacement, product
from sympy import Matrix, eye, sqrt, zeros, expand, radsimp


def normalize(M):
    return M.applyfunc(lambda x: expand(radsimp(x)))


def eq(A, B):
    return normalize(A - B) == zeros(*A.shape)


def mul(A, B):
    return normalize(A * B)


def conj(A):
    return A.xreplace({sqrt(2): -sqrt(2)})


def instance(k, m):
    """U and U' are the first and second copies of Q^2.
    Inputs are U, U', graph(I), graph(A), A = [[0,2],[1,0]],
    plus k-2 prescribed lines. Enlarge U and U' by an additional m-2
    coordinates. Modulo prescribed lines the two graph conditions force
    every solution to lie in U+U'. Meeting U and U' there makes it
    a sum of one line in each; graph(I) identifies the lines, and graph(A)
    makes their common line an eigenline. Thus the two solutions below
    are exhaustive. The ambient change of coordinates has rational entries.
    """
    n = k + m
    G = Matrix(n, n, lambda i, j: (i+1)**j)
    e, f, g, h = (G[:, i] for i in range(4))
    fixed = [G[:, i] for i in range(4, k+2)]
    extra = [G[:, i] for i in range(k+2, n)]
    inputs = [
        Matrix.hstack(f, e + sum(extra, zeros(n, 1)), *extra),
        Matrix.hstack(h, g + sum(extra, zeros(n, 1)), *extra),
        Matrix.hstack(f+h, e+g), Matrix.hstack(f+2*g, e+h),
        *fixed,
    ]
    H = Matrix.hstack(f + sqrt(2)*e, h + sqrt(2)*g, *fixed)
    X = mul(H[k:, :], H[:k, :].inv())
    return inputs, X


def read_frame(inputs, X):
    """Direct linear solve on the given ambient incidence data."""
    m, k = X.shape
    records = []
    tangent = zeros(m*len(inputs), k*m + sum(M.cols - 1 for M in inputs))
    offset = k*m
    for i, M in enumerate(inputs):
        A, C, b, Y = M[:k, :1], M[:k, 1:], M[k:, :1], M[k:, 1:]
        B = normalize(Y - X*C)
        d = C.cols
        if d:
            l = normalize(B[:d, :].inv() * (b-X*A)[:d, :])
        else:
            l = zeros(0, 1)
        v = normalize(A - C*l)
        assert eq(X*v, b - Y*l) and B.rank() == d
        for j in range(m):
            tangent[i*m+j, j*k:(j+1)*k] = v.T
        tangent[i*m:(i+1)*m, offset:offset+d] = B
        offset += d
        records.append((v, l, C, B))
    assert tangent.rows == tangent.cols and tangent.det(method='domain-ge') != 0
    return records


def rechart(inputs, X, Y):
    z, w = read_frame(inputs, X), read_frame(inputs, Y)
    m, k = X.shape
    D = normalize(Y-X)
    rank = D.rank()
    assert rank == 2 and eq(conj(X), Y)
    cases = 0
    for J in combinations(range(k), rank):
        rest = sorted(set(range(k)) - set(J))
        A = D[:, J]
        assert A.rank() == rank
        T = normalize(A[:rank, :].inv() * D[:rank, :])
        assert eq(A*T, D) and eq(T[:, J], eye(rank))
        for (v, l, C, B), (u, s, C1, B1) in zip(z, w):
            delta = l - s
            assert eq(u, conj(v)) and eq(s, conj(l)) and eq(C, C1)
            assert eq(B1, B-D*C) and eq(u, v+C*delta)
            if delta == zeros(*delta.shape):
                assert C.cols == 0
                assert eq(u[J, :], -T[:, rest]*u[rest, :])
                cases += 1
            else:
                for j in range(C.cols):
                    assert delta[j] != 0
                    others = sorted(set(range(C.cols)) - {j})
                    lifted = (D*u - B[:, others]*delta[others, :])/delta[j]
                    assert eq(lifted, B[:, j])
                    cases += 1
    return cases


def ambient_counts():
    count = 0
    for k, m in product(range(1, 9), repeat=2):
        for r in range(1, min(k, m)+1):
            for s in range(k-r+1):
                for shared in combinations_with_replacement(range(1, m+1), s):
                    # Complete by codimension-one conditions; they may be
                    # distinct only for m >= 2.
                    if m == 1:
                        continue
                    weights = shared + (1,)*(k*m-sum(shared))
                    n = k+m
                    base = sum((m+1-a)*(n-(m+1-a)) for a in weights)
                    # Pick intersection, then two transverse r-planes in quotient.
                    pair = (k-r)*(n-(k-r)) + 2*r*m
                    for i, a in enumerate(weights):
                        h = m+1-a
                        if i < s:
                            pair += k-r-1 + (h-1)*(n-h)
                        else:
                            pair += 2*(k-1) + (h-2)*(n-h)
                    deficit = (k-r-s)*(m-r) + sum(m-a for a in shared)
                    assert base-pair == deficit
                    assert (deficit == 0) == (r == min(k-s,m) and all(a == m for a in shared))
                    count += 1
    return count


if __name__ == '__main__':
    cases = 0
    for k, m in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        inputs, X = instance(k, m)
        cases += rechart(inputs, X, conj(X))
        cases += rechart(inputs, conj(X), X)
    print(f'{cases} exact pivot recoveries on eight ordered pairs over Q(sqrt(2)).')
    print(f'{ambient_counts()} independent unframed parameter counts.')


"""Audit the single-query two-row reduction using only Python 3.8+.

Run python -B checks/verify_lr_metric.py, or add --guards for a standalone
Lean test block. No project imports, file reads or external commands.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from itertools import combinations, product
from math import comb, factorial


def subset_count(values, target, signed=False):
    # combinations() distinguishes input positions even for equal values.
    return sum((-1)**k if signed else 1 for k in range(len(values) + 1)
               for part in combinations(values, k) if sum(part) == target)


def query(values, t):
    """Use the closed form for suffix sums C_i of the lower tags."""
    n, s = len(values), sum(values)
    blocks = [s + t + 2 + sum(values[i+1:]) for i in range(n)]
    C = [sum(b * 4**j for j, b in enumerate(blocks[i:])) for i in range(n+1)]
    tags = [C[i] - C[i+1] + delta for i, x in enumerate(values) for delta in (0, x)]
    scale = factorial(2*n) * 2**(n+1)
    caps = tuple(scale * e - 1 for e in tags + [1])
    a, m = scale * (C[0] + t), sum(caps)
    return m, (a, *caps, max(0, m-a))


def raw_degree(m, labels):
    """Two-variable alternant at the rectangle, using only the raw labels.

    Extract [z^m] product(1-z^(w+1)) / (1-z)^(len(labels)-1).
    """
    assert len(labels) >= 2 and sum(labels) == 2*m
    numerator = Counter({0: 1})
    for w in labels:
        for k, v in list(numerator.items()):
            if k + w + 1 <= m:
                numerator[k+w+1] -= v
    d = len(labels)-2
    return sum(v * comb(m-k+d, d) for k, v in numerator.items())


def prefix(pieces, x):
    """Sum through x via sum_{i<h} binom(i,j) = binom(h,j+1)."""
    if x < 0:
        return 0
    lo, base, coeff = pieces[bisect_left(pieces, (x+1,)) - 1]
    return base + sum(v * comb(x-lo+1, j) for j, v in enumerate(coeff, 1))


def tables(caps, a):
    """Independent box convolution. Store piecewise polynomial prefix sums.

    Before step i the cumulative count has degree at most i-1 on each
    interval. The exact count after adjoining c is F(x)-F(x-c-1). Split
    at old and shifted starts. At most i samples determine each piece.
    """
    pieces = [(0, 1, ())]  # With no columns the prefix is 1 for all x >= 0.
    for i, c in enumerate(caps, 1):
        old, pieces = pieces, []
        starts = {x for b, _, _ in old for x in (b, b+c+1) if x <= a}
        cuts = sorted(starts | {a+1})
        for lo, hi in zip(cuts, cuts[1:]):
            row = [prefix(old, x) - prefix(old, x-c-1)
                   for x in range(lo, min(lo+i, hi))]
            coeff = []
            while row:
                coeff.append(row[0])
                row = [v-u for u, v in zip(row, row[1:])]
            pieces.append((lo, prefix(pieces, lo-1), coeff))
    return prefix(pieces, a) - prefix(pieces, a-1)


def check_boxes():
    count = 0
    for k in range(5):
        for caps in product(range(4), repeat=k):
            m = sum(caps)
            exact = Counter(map(sum, product(*(range(c+1) for c in caps))))
            for a in range(m+1):
                assert exact[a] == tables(caps, a) == raw_degree(m, (a, *caps, m-a))
                count += 1
    return count


def check_signs():
    count = 0
    for d in range(4):
        for es in product(range(1, 4), repeat=d):
            for p in (1, 3, 4, 6):
                scale = factorial(d) * p
                caps = [scale*e - 1 for e in (*es, 1)]
                for t in range(sum(es)+2):
                    signed = subset_count(es, t, signed=True)
                    assert (tables(caps, scale*t) - signed) % p == 0, (es, t, p)
                    count += 1
    return count


def check(values, t, interpolate=True):
    n, s = len(values), sum(values)
    p = 2**(n+1)
    scale = factorial(2*n) * p
    m, w = query(values, t)
    a, caps, b = w[0], w[1:-1], w[-1]
    assert len(w) == 2*n+3 and m < scale * 4**n * (s+t+2)
    if n or t == 0:
        assert a+b == m
        degree = raw_degree(m, w)
    else:
        assert a > m and b == 0  # Empty source and positive target.
        degree = 0
    if interpolate:
        assert degree == tables(caps, a)
    if n:
        assert all(0 < x < m for x in w) and degree >= scale
        assert (len(set(w)) == len(w)) == all(x > 0 for x in values)
        assert a % scale == 0 and b % scale == scale-(2*n+1)
        assert all(x % scale == scale-1 for x in caps)
    want = subset_count(values, t)
    assert ((-1)**n * degree) % p == want, (values, t, degree, want)
    return w, degree, want


A = 10**20 + 1
# Source, target, literal raw labels (width = sum of the interior labels),
# exact degree, labeled subset count. All entries are integers.
FIXTURES = [
    ((1,), 1, (40, 31, 39, 7, 37), 255, 1),
    ((2,), 1, (48, 39, 55, 7, 53), 320, 0),
    ((1, 1), 1, (5184, 4031, 4223, 959, 1151, 191, 5371), 797394430066, 2),
    ((1, 1, 1), 1, (1532160, 1163519, 1175039, 287999, 299519, 69119,
                    80639, 11519, 1555193), 5914155085710784812612740958909, 3),
    ((A,), A, (2400000000000000000040, 1600000000000000000031,
               2400000000000000000039, 7, 1600000000000000000037),
     12800000000000000000255, 1),
    ((A, A, 2*A), 2*A,
     (160128000000000000002085120, 120960000000000000001578239,
      122112000000000000001589759, 29952000000000000000391679,
      31104000000000000000403199, 6912000000000000000092159,
      9216000000000000000115199, 11519, 160128000000000000002096633),
     75889251587196498133854721123840126400092656383587877446724703094903165713518575244565554674971715946911646734184534036900593856062,
     2),
]


def guards():
    print("import ThreeGlobal.ExchangeLRMetric")
    print("open ThreePlane.Compute ThreePlane.Compute.LR")
    for values, t, w, degree, want in FIXTURES:
        src = list(values)
        m = sum(w[1:-1])
        print(f"\n-- Source {src}, target {t}, labeled subsets {want}")
        print(f"#guard Margins.weights {src} {t} == {list(w)}")
        print(f"#guard (Margins.caps {src} {t}).sum == {m}")
        print(f"#guard algorithm 2 {m} {[[x] for x in w]} ==")
        print(f"  .positive {degree} [({degree},1)]")
        print(f"#guard Margins.extract {src} {degree} == {want}")
    print('run_cmd Lean.logInfo "Matched LR reduction controls"')


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--guards", action="store_true", help="print Lean tests")
    args = parser.parse_args()
    boxes, signs = check_boxes(), check_signs()
    promised = boundary = 0
    for n in range(5):
        for values in product(range(4), repeat=n):
            for t in range(sum(values)+2):
                # Check the full grid by alternants. The slower independent
                # convolution covers lengths through three and all fixtures.
                check(values, t, interpolate=(n <= 3))
                if 0 < t <= sum(values) and all(values):
                    promised += 1
                else:
                    boundary += 1
    for values, t, w, degree, want in FIXTURES:
        assert check(values, t) == (w, degree, want), (values, t)
    if args.guards:
        guards()
    else:
        print(f"Verified {boxes} balanced margins and {signs} signed residues.")
        print(f"Verified {promised} promised and {boundary} boundary inputs.")
        print(f"Matched {len(FIXTURES)} literal degree fixtures. Use --guards for Lean tests.")


if __name__ == "__main__":
    main()

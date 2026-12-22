"""Exact checks for the one-input branch formula in BranchEuler.md.

python -B checks/branch_euler.py
python -B checks/branch_euler.py 3 2 1 2 1 1 1 1

Arguments, if present, are k, m, the ONE-BASED moving position, then a.
No dependencies outside the Python standard library.
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import lcm, prod


@cache
def strips(m, shape, size):
    """All interlacing extensions by size boxes and their nonempty row counts."""
    bounds = (m,) + shape[:-1]
    choices = [range(min(size, upper - old) + 1) for old, upper in zip(shape, bounds)]
    return tuple((tuple(x + y for x, y in zip(shape, added)), len(shape) - added.count(0))
                 for added in product(*choices) if sum(added) == size)


def k_pieri(k, m, b):
    """N and E from Lenart's K-Pieri rule, retaining only excess 0 or 1."""
    assert sum(b) == k * m - 1
    paths = {((0,) * k, 0): 1}
    for p in b:
        if p == 0:
            continue
        following = defaultdict(int)
        for (shape, excess), count in paths.items():
            for target, _ in strips(m, shape, p):
                following[target, excess] += count
            if excess == 0:
                for target, rows in strips(m, shape, p + 1):
                    following[target, 1] += count * (rows - 1)
        paths = following
    near = (m,) * (k - 1) + (m - 1,)
    return paths.get((near, 0), 0), paths.get(((m,) * k, 1), 0)


@cache
def interpolation_grid(k, m):
    """Complete functions h_0,...,h_{m+1} at each subset and scaled weights."""
    grid = []
    scale = 1
    nodes = range(1, k + m + 1)
    for subset in combinations(nodes, k):
        h = [1] + [0] * (m + 1)
        for x in subset:
            for j in range(1, m + 2):
                h[j] += x * h[j - 1]
        denominator = prod(x - y for x in subset for y in nodes if y not in subset)
        scale = lcm(scale, denominator)
        grid.append((h, denominator))
    return scale, tuple((h, scale // den) for h, den in grid)


@cache
def top_degree(k, m, factors):
    """Exact interpolation of a Vandermonde coefficient, independent of strips."""
    assert sum(factors) == k * m and all(1 <= p <= m + 1 for p in factors)
    scale, grid = interpolation_grid(k, m)
    total = sum(weight * prod(h[p] for p in factors) for h, weight in grid)
    value, remainder = divmod(total, scale)
    assert remainder == 0 and value >= 0
    return value


def evaluate(k, m, a, i):
    """Use a zero-based index internally. Check K-theory against ordinary degrees."""
    assert k >= 1 and m >= 1 and 0 <= i < len(a)
    assert sum(a) == k * m and all(1 <= p <= m for p in a)

    def degree(factors):
        return top_degree(k, m, tuple(sorted(p for p in factors if p)))

    b = a[:i] + (a[i] - 1,) + a[i+1:]
    n_paths, excess = k_pieri(k, m, b)
    assert (n_paths, excess) == k_pieri(k, m, b[::-1])
    chi = n_paths - excess
    d = degree(a)
    raised = tuple(degree(b[:j] + (p + 1,) + b[j+1:]) for j, p in enumerate(b))
    assert n_paths == degree(b + (1,)) and raised[i] == d
    assert all(0 <= t <= n_paths and (t == 0) == (p == m)
               for p, t in zip(b, raised))

    # Row and column telescoping, tested with the zero factor retained.
    assert chi == sum(raised) - (len(b) - k) * n_paths
    assert chi == m * n_paths - sum(p * t for p, t in zip(b, raised))
    genus = 1 - chi
    branches = 2 * (d - chi)
    assert 2 * genus - 2 == ((len(b) - k - m) * n_paths
                            + sum((p - 1) * t for p, t in zip(b, raised)))
    assert d >= 1 and genus >= 0 and (branches == 0) == (d == 1)
    assert (d == 1) == (len(a) <= k + 1 or a.count(m) >= k - 1)
    return d, genus, branches, n_paths, excess, raised


def problems(total, maximum):
    """All weakly decreasing lists of positive parts <= maximum with given sum."""
    if total == 0:
        yield ()
    else:
        for p in range(1, min(total, maximum) + 1):
            for tail in problems(total - p, p):
                yield (p,) + tail


def check():
    # Compare the first two counts with the independent equations in pencil.py.
    examples = [
        (2, 2, (1,) * 4, 0, (2, 0, 2)),
        (3, 2, (2, 1, 1, 1, 1), 0, (2, 1, 4)),
        (3, 2, (2, 1, 1, 1, 1), 1, (2, 0, 2)),
        (1, 1, (1,), 0, (1, 0, 0)),
        (4, 3, (3,) * 4, 2, (1, 0, 0)),
    ]
    for k, m, a, i, expected in examples:
        result = evaluate(k, m, a, i)
        assert result[:3] == expected
        print(f"k={k} m={m} a={a} i={i+1}  (d,g,branches)={result[:3]}")

    lists = choices = 0
    for k, m in product(range(1, 6), repeat=2):
        for a in problems(k * m, m):
            lists += 1
            for i, p in enumerate(a):
                if i == 0 or p != a[i-1]:
                    evaluate(k, m, a, i)
                    choices += 1
    print(f"1 <= k,m <= 5: {lists} multisets, {choices} distinct moving choices.")
    print("K-Pieri, interpolation, row and column identities, and degree-one tests passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=int, nargs="*", metavar="integer")
    args = parser.parse_args()
    if not args.data:
        check()
    elif len(args.data) < 4:
        parser.error("Expected k m moving-position a1 ... as.")
    else:
        k, m, position, *parts = args.data
        if (k < 1 or m < 1 or not 1 <= position <= len(parts)
                or sum(parts) != k * m or any(p < 1 or p > m for p in parts)):
            parser.error("Invalid rectangle, one-based moving position or list of parts.")
        d, g, count, n, e, raised = evaluate(k, m, tuple(parts), position - 1)
        print(f"d={d} genus={g} branches={count} N={n} E={e} raised={raised}")

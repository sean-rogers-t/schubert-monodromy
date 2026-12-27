"""Independent comparison on all top-area multisets in Gr(4,8) and Gr(4,9).

Run python -B checks/verify_census.py from the project root. This optional
check uses only the standard library. It includes problems outside the
published test pools. Empty partitions are excluded to keep the census
finite. Repeated partitions label separate arms.

The independent computation uses Jacobi-Trudi and integer interpolation,
all quotient pivot sets, and the vertex and arrow terms of the Euler form.
It tests the same mathematical profile criterion as schubert_profiles.py.
The checks of uniqueness and spacing happen after the search.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement, groupby, product
from math import lcm, prod


# Regression counts from the first independent run, indexed by the tuple
# of central intersection dimensions. Include the diagonal in every
# nonempty problem. An empty tuple means degree zero.
EXPECTED = {
    8: {(): 3101, (4,): 2413, (0, 4): 2662, (1, 4): 3289, (2, 4): 1321, (0, 2, 4): 14},
    9: {(): 26089, (4,): 13942, (0, 4): 45965, (1, 4): 27019, (2, 4): 8313, (0, 2, 4): 236},
}


@cache
def pivots(k, n):
    return tuple(combinations(range(1, n + 1), k))


def partition(indices, n):
    return tuple(n - len(indices) + i - v for i, v in enumerate(indices, 1))


def integer_partitions(total, largest):
    if not total:
        yield ()
        return
    for j in range(min(total, largest), 0, -1):
        for rest in integer_partitions(total - j, j):
            yield (j,) + rest


def problems(m):
    """First partition the total area, then choose a multiset for each size."""
    by_area = defaultdict(list)
    for indices in pivots(4, 4 + m):
        shape = partition(indices, 4 + m)
        by_area[sum(shape)].append(shape)
    for areas in integer_partitions(4 * m, 4 * m):
        blocks = (combinations_with_replacement(by_area[size], len(list(group)))
                  for size, group in groupby(areas))
        for record in product(*blocks):
            yield sum(record, ())


@cache
def complete(xs, j):
    """Complete homogeneous function of degree j on the given nodes."""
    if j <= 0 or not xs:
        return int(j == 0)
    return complete(xs[:-1], j) + xs[-1] * complete(xs, j - 1)


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * determinant(tuple(r[:i] + r[i + 1:] for r in rows[1:]))
               for i, x in enumerate(rows[0]) if x)


@cache
def evaluations(k, n, shape):
    """Jacobi-Trudi determinant at each k-subset of the n nodes."""
    return tuple(determinant(tuple(tuple(complete(xs, p + j - i) for j in range(k))
                                   for i, p in enumerate(shape))) for xs in pivots(k, n))


@cache
def weights(k, n):
    """Clear all signed Lagrange denominators with a single positive integer."""
    denominators = tuple(prod(x - y for x in xs for y in range(1, n + 1) if y not in xs)
                         for xs in pivots(k, n))
    common = lcm(*denominators)
    return common, tuple(common // d for d in denominators)


def integral(k, n, shapes):
    """Top intersection after filling unused codimension with hyperplanes.

    Pieri gives a path from every in-box shape to the rectangle, so this
    integral is positive exactly for a nonzero product. Tensor Lagrange
    extraction on the product times prod_{i != j}(x_i - x_j) gives the
    rectangular coefficient after canceling k! and the differences inside
    each subset. See verify_profiles.degree for the coefficient formula.
    """
    missing = k * (n - k) - sum(map(sum, shapes))
    if missing < 0:
        return 0
    common, numerators = weights(k, n)
    factors = [evaluations(k, n, p) for p in shapes]
    if missing:
        factors.append(tuple(sum(xs)**missing for xs in pivots(k, n)))
    value, rem = divmod(sum(map(prod, zip(numerators, *factors))), common)
    if rem or value < 0:
        raise ArithmeticError((k, n, shapes, value, rem))
    return value


@cache
def extend(k, n, state, shape):
    """Return the new list of factors, or None if their product vanishes."""
    if not any(shape):
        return state
    updated = tuple(sorted(state + (shape,)))
    return updated if integral(k, n, updated) else None


@cache
def options(m, t, shape):
    """Test every pair of complementary arm paths, including t=4."""
    u = 4 - t
    result = []
    for moves in product((0, 1), repeat=4):
        if sum(moves) != t:
            continue
        a = tuple(accumulate(moves))
        b = tuple(i - x for i, x in enumerate(a, 1))
        c = tuple(m - p - y for p, y in zip(shape, b))
        if min(c) < 0:
            continue
        vertices = sum(x * z for x, z in zip(a, c))
        arrows = sum(x * z for x, z in zip(a, c[1:] + (m - u,)))
        indices = tuple(i for i, move in enumerate(moves, 1) if move)
        # Impose every quotient rank inequality directly. The coordinatewise
        # maximum is still strictly increasing and obeys every pivot bound.
        feasible = [xs for xs in pivots(u, m)
                    if all(sum(v <= m - p for v in xs) >= y for p, y in zip(shape, b))]
        if not feasible:
            continue
        largest = tuple(map(max, zip(*feasible)))
        if largest not in feasible:
            raise AssertionError((shape, b, feasible))
        result.append((indices, partition(indices, 4), partition(largest, m), vertices - arrows))
    return tuple(result)


def profiles(m, shapes):
    """Search all five centers. Discard only prefixes with a zero product."""
    for t in range(5):
        u = 4 - t

        def visit(i, left, right, euler, path):
            if i == len(shapes):
                if euler == 0:
                    yield t, path
                return
            for indices, alpha, beta, delta in options(m, t, shapes[i]):
                new_left = extend(t, 4, left, alpha)
                if new_left is None:
                    continue
                new_right = extend(u, m, right, beta)
                if new_right is not None:
                    yield from visit(i + 1, new_left, new_right, euler + delta, path + (indices,))

        yield from visit(0, (), (), t * (m - u), ())


def compare(n):
    """Compare degrees and entire labeled profiles before counting centers."""
    if __package__:
        from .schubert_profiles import solve
    else:
        from schubert_profiles import solve

    m = n - 4
    counts = Counter()
    for shapes in problems(m):
        d = integral(4, n, shapes)
        hits = tuple(sorted(profiles(m, shapes))) if d else ()
        actual, listed = solve(4, m, shapes)
        diagonal = (4, ((1, 2, 3, 4),) * len(shapes))
        if actual != d or hits != listed + ((diagonal,) if d else ()):
            raise AssertionError((n, shapes, d, hits, actual, listed))
        centers = tuple(t for t, _ in hits)
        if ((d > 1) != (len(hits) > 1)
                or any(y - x < 2 for x, y in zip(centers, centers[1:]))):
            raise AssertionError((n, shapes, d, hits))
        counts[centers] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for n, expected in EXPECTED.items():
        counts = compare(n)
        print(f"Gr(4,{n}), all {sum(counts.values())} multisets, centers {counts}", flush=True)
        if counts != expected:
            raise AssertionError((n, counts, expected))

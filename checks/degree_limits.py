"""Cross-check fixed-degree recovery by exhaustive ordered towers and tuples.

This diagnostic uses explicit subsets and distances. It calls no Lean
program, LR calculator, Schubert decoder or group library. Run from root
with python -B checks/degree_limits.py.
"""
from functools import cache
from itertools import combinations, product
from math import comb, isqrt


@cache
def towers(d):
    if d == 1:
        return ((),)
    result = []
    for n in range(2, d+1):
        for j in range(1, n//2+1):
            a = comb(n, j)
            if a > d:
                break
            if d % a == 0:
                result.extend(((n, j),) + tail for tail in towers(d // a))
    return tuple(result)


def view(xs, size):
    if size <= 1:
        return ()
    if size == 2:
        return sum(j for _, j in xs)
    return tuple((min(n, size*j), j) for n, j in xs)


def distances(xs):
    points = list(product(*[
        [frozenset(u) for u in combinations(range(n), j)] for n, j in xs
    ]))

    def distance(p, q):
        offset = ans = 0
        for a, b in zip(p, q):
            if a != b:
                ans = offset + len(a - b)
            offset += len(a)
        return ans
    return tuple(tuple(distance(x, y) for x in points) for y in points)


def support(matrix, t):
    # The action on the first point is transitive. All remaining
    # positions are independent and may repeat, including the first.
    if t == 0:
        return frozenset([()])
    positions = list(combinations(range(t), 2))
    return frozenset(tuple(matrix[z[i]][z[j]] for i, j in positions)
                     for y in product(range(len(matrix)), repeat=t-1)
                     for z in [(0,) + y])


def concrete(max_d=18, max_t=5):
    checked = 0
    examples = [(xs, distances(xs)) for d in range(1, max_d+1) for xs in towers(d)]
    for t in range(max_t+1):
        by_code, by_points = {}, {}
        for xs, mat in examples:
            code = view(xs, t)
            actual = support(mat, t)
            if by_code.setdefault(code, actual) != actual:
                raise AssertionError(("false positive", xs, t))
            if by_points.setdefault(actual, code) != code:
                raise AssertionError(("false negative", xs, t))
            checked += 1
    print(f"Matched {checked} concrete ordered-tuple supports through arity {max_t}.")


def limits(max_d=384):
    total = 0
    for d in range(1, max_d+1):
        labels = towers(d)
        total += len(labels)
        if len(set(labels)) != len(labels):
            raise AssertionError("duplicate tower")
        for size in range(isqrt(d)+3):
            ambiguous = len({view(t, size) for t in labels}) < len(labels)
            if size < 2:
                predicted = any(d % a == 0 for a in range(2, isqrt(d)+1))
            else:
                predicted = any(d % a == 0 and a*a < d for a in range(size, isqrt(d)+1))
            if ambiguous != predicted:
                raise AssertionError(("mismatch", d, size, ambiguous, predicted))
            if not ambiguous:
                break
        else:
            raise AssertionError(("failed to recover", d))
    print(f"Matched the first sufficient arity for {total} towers, degrees 1 to {max_d}.")


if __name__ == "__main__":
    concrete()
    limits()

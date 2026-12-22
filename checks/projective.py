"""Exhaustive controls of the projective rank and rescaling arguments.

Run with python checks/projective.py. Enumerates all projective representatives
in the inputs and, independently, all ambient candidate solution subspaces.
The examples are over finite fields so do not test the characteristic-zero
generic sheet theorem itself.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

if __package__:
    from .maximal import basis, grass, solutions, span, tangent
else:
    from maximal import basis, grass, solutions, span, tangent


def representatives(p, subspace):
    def normalize(row):
        first = next(x for x in row if x)
        return tuple((x * pow(first, -1, p)) % p for x in row)

    points = {normalize(row) for row in subspace if any(row)}
    assert (p-1)*len(points) == len(subspace)-1
    return points


def scale(p, t, i, v):
    return tuple((a*pow(t, i*r, p)) % p for r, a in enumerate(v))


def image(p, t, inputs):
    return tuple(frozenset(scale(p, t, i, v) for v in plane)
                 for i, plane in enumerate(inputs))


def enumerate_tuples(p, t, inputs, k):
    points = [representatives(p, plane) for plane in inputs]
    freq = Counter()
    ranks = Counter()
    for cols in product(*points):
        scaled = [scale(p, t, i, x) for i, x in enumerate(cols)]
        reduced = basis(p, scaled)
        if len(reduced) <= k:
            assert len(reduced) > 0
            ranks[len(reduced)] += 1
            freq[span(p, reduced)] += 1
    return freq, ranks


def verify_regular(p, k, m, weights, planes, transverse, t, inputs):
    freq, ranks = enumerate_tuples(p, t, inputs, k)
    assert ranks == Counter({k: len(transverse)})
    assert freq == Counter(transverse)
    # Check the stronger restriction bound on every subfamily.
    for H in transverse:
        marks = [next(x for x in H & P if any(x)) for P in planes]
        for size in range(1, len(inputs)+1):
            for subset in combinations(range(len(inputs)), size):
                d = len(basis(p, (marks[i] for i in subset)))
                assert m*d >= sum(weights[i] for i in subset)
    # Ambient relabeling and a simultaneous reordering of all inputs.
    order = tuple(reversed(range(len(planes))))
    def move(v):
        return tuple((a + (v[j+1] if j+1 < k+m else 0)) % p
                     for j, a in enumerate(v))
    def change(S):
        return frozenset(move(v) for v in S)
    new = tuple(change(planes[i]) for i in order)
    other = solutions(p, k+m, k, new)
    assert other == {change(h) for h in transverse}
    assert all(tangent(p, k+m, H, new)[0] == 0 for H in other)


def sample(p, k, m, weights, trials, rng):
    assert sum(weights) == k*m
    good = Counter()
    for _ in range(trials):
        inputs = tuple(rng.choice(grass(p, k+m, m+1-a)) for a in weights)
        for t in range(1, p):
            scaled = image(p, t, inputs)
            assert image(p, pow(t, -1, p), scaled) == inputs
            planes = solutions(p, k+m, k, scaled)
            if all(tangent(p, k+m, H, scaled)[0] == 0 for H in planes):
                good[len(planes)] += 1
                verify_regular(p, k, m, weights, scaled, planes, t, inputs)
    assert sum(size*times for size, times in good.items()) > 0
    return dict(sorted(good.items()))


if __name__ == "__main__":
    rng = Random(32348)
    for p, k, m, weights, trials in [
        (2, 2, 2, (1, 1, 1, 1), 24),
        (3, 2, 2, (1, 1, 1, 1), 20),
        (5, 2, 2, (1, 1, 1, 1), 3),
        (3, 2, 3, (1, 2, 3), 6),
        (2, 2, 2, (0, 1, 1, 2), 15),
    ]:
        hist = sample(p, k, m, weights, trials, rng)
        print(f"F_{p}, Gr({k},{k+m}), {weights}: regular counts {hist}")
    # Repeated inputs allow excess and non-full ranks. Even though only
    # one 2-plane is spanned, many projective tuples produce it.
    common = grass(3, 4, 2)[0]
    freq, ranks = enumerate_tuples(3, 1, (common,)*4, 2)
    assert ranks == Counter({1: 4, 2: 4**4-4})
    assert freq[common] == 4**4-4
    print("Singular control: deficient ranks and repeated images detected")

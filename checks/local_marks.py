"""Independent finite tests for local presentations with excess intersections.

Use both length-two local rings of order four. The two-plane inputs and
solution planes live in R^4, with a single positive condition of size one.
Enumerate the submodules independently as kernels of surjective matrices.
"""
from collections import Counter
from itertools import product


def check(dual):
    R = range(4)
    V = tuple(product(R, repeat=4))

    def plus(x, y):
        return (x ^ y) if dual else (x + y) % 4

    # Dual numbers coded a + b*epsilon as a + 2*b. Since epsilon^2=0,
    # their multiplication on these four codes agrees with mod 4.
    def mul(x, y):
        return x * y % 4

    def linear(x, y, a, b):
        return tuple(plus(mul(a, u), mul(b, v)) for u, v in zip(x, y))

    def red(x):
        return tuple(r % 2 for r in x)

    primitive = [x for x in V if any(red(x))]
    lines = {frozenset(tuple(mul(a, t) for t in x) for a in R) for x in primitive}
    assert len(lines) == 120

    def dot(x, y):
        z = 0
        for u, v in zip(x, y):
            z = plus(z, mul(u, v))
        return z

    kernels = {f: frozenset(x for x in V if not dot(f, x)) for f in primitive}
    planes = {kernels[f] & kernels[g] for f in primitive for g in primitive if red(f) != red(g)}
    assert len(planes) == 560 and all(len(H) == 16 for H in planes)

    # Compute every frame and its actual parameter coordinates.
    frames = {}
    for u, v in product(primitive, repeat=2):
        if red(u) == red(v):
            continue
        coeffs = {linear(u, v, a, b): (a, b) for a, b in product(R, repeat=2)}
        assert len(coeffs) == 16
        H = frozenset(coeffs)
        frames[u, v] = H
        # A prescribed basis mod the maximal ideal lifts, and every
        # compatible lift spans the prescribed module.
        assert H in planes
    assert set(frames.values()) == planes
    for H in planes:
        special = {red(x) for x in H if any(red(x))}
        assert len(special) == 3
        for s, t in product(special, repeat=2):
            if s == t:
                continue
            pairs = [(u, v) for u in H if red(u) == s for v in H if red(v) == t]
            assert len(pairs) == 16 and all(frames[pair] == H for pair in pairs)

    counts = Counter()
    for L in lines:
        marks = [x for x in L if any(red(x))]
        assert len(marks) == 2
        containing = [H for H in planes if L <= H]
        assert len(containing) == 28
        for H in containing:
            for z in marks:
                tails = [t for t in H if any(red(t)) and red(t) != red(z)]
                assert len(tails) == 8 and all(frames[z, t] == H for t in tails)
        for H, B in product(containing, repeat=2):
            counts[len(H & B)] += 1
    # Size 8 records a non-free intersection whose special fiber jumps.
    assert counts == Counter({4: 80640, 8: 10080, 16: 3360})
    name = "F2[e]/(e^2)" if dual else "Z/4"
    print(f"{name}: {len(planes)} planes, {len(frames)} frames, {sum(counts.values())} marked triples, "
          f"intersection sizes {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    for is_dual in (False, True):
        check(is_dual)


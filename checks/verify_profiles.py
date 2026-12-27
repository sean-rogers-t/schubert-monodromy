"""Small exact checks of schubert_profiles.solve. Run python -B checks/verify_profiles.py.

Only the comparison imports the solver. The independent calculation uses
Schofield's recursion on the entire star quiver and polynomial interpolation.
It tests the combinatorics of the profile criterion on selected inputs.
Inputs here are top-degree problems with every partition padded to k rows.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from typing import NamedTuple


@cache
def arm_difference(u, v):
    return tuple(x - y for x, y in zip(u, v))


class Vector(NamedTuple):
    center: int
    arms: tuple[tuple[int, ...], ...]

    def __sub__(self, other):
        return Vector(self.center - other.center, tuple(
            arm_difference(u, v) for u, v in zip(self.arms, other.arms)
        ))

    def nonnegative(self):
        return self.center >= 0 and all(x >= 0 for arm in self.arms for x in arm)


@cache
def arm_score(u, v, center):
    """The vertices of one arm, less all its arrows including the last."""
    return (sum(x * y for x, y in zip(u, v))
            - sum(x * y for x, y in zip(u, v[1:] + (center,))))


def euler(x, y):
    return x.center * y.center + sum(
        arm_score(u, v, y.center) for u, v in zip(x.arms, y.arms)
    )


@cache
def weakest_score(bound, v, center):
    """Minimize over ALL weakly increasing arms below bound, independently."""
    if not bound:
        return 0
    return min(arm_score(u, v, center)
               for u in combinations_with_replacement(range(bound[-1] + 1), len(bound))
               if all(x <= y for x, y in zip(u, bound)))


@cache
def arm_options(arm, t):
    # The ambient arm has steps of size 0 or 1. Both u and arm-u must
    # increase weakly, and u must end at the specified central dimension.
    if not arm:
        return ((),) if t == 0 else ()
    return tuple(u for u in combinations_with_replacement(range(t + 1), len(arm))
                 if u[-1] == t and all(x - prev <= y - old
                                      for x, prev, y, old in
                                      zip(u, (0,) + u, arm, (0,) + arm)))


def candidates(e, t):
    for arms in product(*(arm_options(u, t) for u in e.arms)):
        yield Vector(t, arms)


@cache
def bounds(e):
    """Feasible dimensions with both the subspace and quotient arms increasing."""
    return (e,) + tuple(g for r in range(1, e.center)
                        for g in candidates(e, r) if embeds(g, e))


def embeds(e, d):
    """Schofield, as stated in Reineke, arXiv:2202.07334, Thm 2.1.

    Here e has 0/1 steps ending at e.center, while d may have larger steps.
    We need <f,d-e> >= 0 for every f embedding in e. In a general e the
    arrows inject. Intersecting the central f-plane with each ambient arm
    enlarges f to some g in bounds(e). There are finitely many such g, so
    we can take e general for all of them. Conversely any increasing f below
    g with the same center works by taking nested subspaces along its arms.
    Thus it suffices to minimize per arm for each g. The zero vector adds
    no inequality. Recursion in bounds strictly decreases the center.
    """
    c = d - e
    if not c.nonnegative() or euler(e, c) < 0:
        return False
    return all(g.center * c.center + sum(
        weakest_score(u, v, c.center) for u, v in zip(g.arms, c.arms)
    ) >= 0 for g in bounds(e))


def jumps(arm):
    return tuple(i for i, (x, y) in enumerate(zip((0,) + arm, arm), 1) if y > x)


def star(k, m, partitions):
    if any(len(p) != k for p in partitions):
        raise ValueError("expected partitions padded to k rows")
    h = Vector(k, (tuple(range(1, k + 1)),) * len(partitions))
    d = Vector(k + m, tuple(tuple(m + j - r for j, r in enumerate(p, 1)) for p in partitions))
    q = d - h
    if euler(h, q) != 0:
        raise ValueError("expected top degree")
    return h, d, q


def quiver(k, m, partitions):
    h, d, q = star(k, m, partitions)
    if not embeds(h, d):
        return False, ()
    out = []
    for t in range(k):  # t=k is the diagonal
        for a in candidates(h, t):
            b = h - a
            c = q - b
            if c.nonnegative() and euler(a, c) == 0 and embeds(a, h) and embeds(b, q):
                out.append((t, tuple(map(jumps, a.arms))))
    return True, tuple(sorted(out))


@cache
def signed_permutations(k):
    return tuple(((-1)**sum(x > y for x, y in combinations(p, 2)), p)
                 for p in permutations(range(k)))


@cache
def schur(nodes, partition):
    k = len(nodes)
    numerator = sum(sign * prod(x**(partition[j] + k - 1 - j) for x, j in zip(nodes, p))
                    for sign, p in signed_permutations(k))
    return Fraction(numerator, prod(x - y for x, y in combinations(nodes, 2)))


def degree(k, m, partitions):
    """Top Schur coefficient by Lagrange interpolation on k + m nodes.

    Multiply the product by prod_{i != j}(x_i - x_j). Its coefficient of
    prod_i x_i^(k + m - 1) is k! times the rectangular coefficient by the
    alternant formula. Total degree is k*(k + m - 1), so tensor Lagrange
    extraction is exact. Repeated nodes vanish, the internal differences
    cancel, and every k-subset occurs k! times.
    """
    nodes = range(1, k + m + 1)
    return sum(prod((schur(I, p) for p in partitions), start=Fraction(1)) /
               prod(x - y for x in I for y in nodes if y not in I)
               for I in combinations(nodes, k))


# Two degree-two problems with balanced but impossible profiles.
BAD_QUOTIENT = ((2, 2, 0, 0), (1, 1, 1, 0), (2, 2, 0, 0), (2, 2, 1, 0))
BAD_SUBSPACE = ((2, 0, 0, 0), (3, 1, 0, 0), (2, 1, 1, 0), (2, 2, 2, 0))


def check_obstructions():
    # All three Euler pairings vanish. Saturated dimensions alone miss
    # the quotient obstruction. Delay both jumps on arm two to expose it.
    h, _, q = star(4, 4, BAD_QUOTIENT)
    a = Vector(2, ((0, 1, 1, 2), (0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2)))
    b = h - a
    c = q - b
    f = Vector(2, (b.arms[0], (0, 1, 2, 2), *b.arms[2:]))
    if not (euler(a, c) == euler(a, b) == euler(b, c) == 0
            and embeds(a, h) and not embeds(b, q)
            and all(euler(g, c) >= 0 for g in bounds(b))
            and embeds(f, b) and euler(f, c) == -1):
        raise AssertionError("missed the nonsaturated quotient obstruction")

    # Here the quotient test passes. A central line witnesses the failure
    # of the other test, still with all three Euler pairings zero.
    h, _, q = star(4, 4, BAD_SUBSPACE)
    a = Vector(2, ((0, 0, 1, 2), (1, 1, 1, 2), (0, 0, 1, 2), (0, 1, 2, 2)))
    b = h - a
    c = q - b
    f = Vector(1, ((0, 0, 0, 1), (1, 1, 1, 1), (0, 0, 0, 1), (0, 0, 1, 1)))
    if not (euler(a, c) == euler(a, b) == euler(b, c) == 0
            and not embeds(a, h) and embeds(b, q)
            and embeds(f, a) and euler(f, b) == -1):
        raise AssertionError("missed the subspace obstruction")


SQUARE = (2, 2, 0, 0)
CASES = (
    # label, k, m, ordered partitions, degree, off-diagonal intersections
    ("no conditions", 3, 0, (), 1, ()),
    ("empty arms", 0, 2, ((), ()), 1, ()),
    ("empty", 2, 2, ((2, 0), (1, 1)), 0, ()),
    ("single", 3, 3, ((3, 2, 1), (2, 1, 0)), 1, ()),
    ("lines", 2, 2, ((1, 0),) * 4, 2, (0,)),
    ("triple", 3, 3, ((2, 1, 0),) * 3, 2, (0,)),
    ("quotient obstruction", 4, 4, BAD_QUOTIENT, 2, (0,)),
    ("subspace obstruction", 4, 4, BAD_SUBSPACE, 2, (1,)),
    ("Derksen", 4, 4, (SQUARE,) * 4, 6, (0, 2)),
    ("extra flag", 4, 4, (SQUARE, (0, 0, 0, 0)) + (SQUARE,) * 3, 6, (0, 2)),
    ("rectangles", 4, 5, ((3, 3, 0, 0), SQUARE) * 2, 6, (0, 2)),
    ("five squares", 4, 5, (SQUARE,) * 5, 22, (0,)),
    ("fibration", 4, 5, ((4, 2, 0, 0), (2, 1, 1, 0)) * 2, 4, (0, 2)),
    ("fibration with five flags", 4, 5, ((4, 2, 0, 0), (4, 1, 0, 0),
                                        (2, 1, 1, 0), (2, 1, 1, 0), (1, 0, 0, 0)), 6, (0, 2)),
    ("transpose", 5, 4, ((2, 2, 1, 1, 0), (3, 1, 0, 0, 0)) * 2, 4, (1, 3)),
)


def main():
    if __package__:
        from .schubert_profiles import solve
    else:
        from schubert_profiles import solve

    check_obstructions()
    for label, k, m, partitions, expected, centers in CASES:
        n = degree(k, m, partitions)
        exists, profiles = quiver(k, m, partitions)
        if (not isinstance(n, Fraction) or n != expected or exists != bool(n)
                or tuple(t for t, _ in profiles) != centers):
            raise AssertionError((label, n, exists, profiles))
        count, actual = solve(k, m, partitions)
        if (count, tuple(sorted(actual))) != (n, profiles):
            raise AssertionError((label, (count, actual), (n, profiles)))
        print(f"{label}: degree {n}, profiles {profiles}")


if __name__ == "__main__":
    main()

"""Exhaust the dual-number tests on Gr(2,4) over the field of two elements.

Run with python checks/unmarked_jacobian.py. The determinants are evaluated
by the Leibniz formula over F_2[e]/(e^2). Lift compatibility is checked by
enumerating the possible velocities of each intersection vector, without
Cramer's rule or a symbolic minor derivative.
"""

from collections import Counter
from itertools import combinations, permutations, product


def orthogonal(rows):
    return frozenset(v for v in range(16) if all((v & r).bit_count() % 2 == 0 for r in rows))


def representatives(rows):
    x, y = rows
    return [v for v in range(16) if v == min(v, v ^ x, v ^ y, v ^ x ^ y)]


def lifts(rows):
    # Modifying a first-order equation by a linear combination of the
    # two constant equations leaves the lifted plane unchanged.
    choices = representatives(rows)
    assert len(choices) == 4
    return list(product(choices, repeat=2))


def solve(rows, v):
    return sum((((a & v).bit_count() & 1) << i) for i, a in enumerate(rows))


def det_zero(base, diff, moves):
    # In characteristic two signs disappear. A term with two pure
    # infinitesimal factors already vanishes, and each selected entry is
    # (base bit) + e * (diff bit). Constant determinant vanishes here
    # since the input and solution have a common closed vector.
    parity = 0
    for p in moves:
        a = 1
        b = 0
        for i, j in enumerate(p):
            u = (base[i] >> j) & 1
            du = (diff[i] >> j) & 1
            a, b = a & u, (a & du) ^ (b & u)
            if (a | b) == 0:
                break
        parity ^= b
    return parity == 0


def main():
    planes = {orthogonal(rows): rows for rows in combinations(range(1, 16), 2)}
    assert len(planes) == 35
    moves = tuple(permutations(range(4)))
    stats = Counter()
    for H, P in product(planes, repeat=2):
        common = (H & P) - {0}
        if not common:
            continue
        A, B = planes[H], planes[P]
        base = A+B
        possible = {solve(base, v) for v in range(16)}
        for C, D in product(lifts(A), lifts(B)):
            diff = C+D
            compatible = all(solve(diff, x) in possible for x in common)
            zero = det_zero(base, diff, moves)
            if len(common) == 1:
                assert zero == compatible
                stats["line"] += 1
                stats["line, determinant nonzero"] += int(not zero)
            else:
                assert len(common) == 3
                assert zero
                stats["larger"] += 1
                stats["larger, incompatible"] += int(not compatible)
    assert stats == Counter({"line": 161280, "line, determinant nonzero": 80640,
                             "larger": 8960, "larger, incompatible": 8400})
    print("Unmarked dual-number checks:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    main()

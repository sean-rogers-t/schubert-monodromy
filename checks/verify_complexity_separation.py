"""Independent finite check of first meeting logs on the separation family.

Run python -B checks/verify_complexity_separation.py. Standard library only.
The reference enumerates all monotone arm vectors before testing the two
inclusion conditions. Binary supports come from ballot skew tableaux. No
compiled Lean code or project LR recurrence is invoked by the oracle.
"""

from functools import lru_cache
from itertools import combinations_with_replacement

from verify_complexity_tensor import Box, fillings, require


@lru_cache(None)
def rectangle(k, m):
    return Box(k, m)


@lru_cache(None)
def support(m, x, y):
    if not sum(x):
        return (y,)
    if not sum(y):
        return (x,)
    degree = sum(x) + sum(y)
    return tuple(z for z in rectangle(len(x), m).parts
                 if sum(z) == degree and fillings(x, z)[y])


@lru_cache(None)
def tests(m, x, y):
    degree = sum(x) + sum(y)
    if not sum(x) or not sum(y) or degree >= len(x) * m:
        return 0
    if any(a + b > m for a, b in zip(x, reversed(y))):
        return 0
    return sum(sum(z) == degree for z in rectangle(len(x), m).parts)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def fits(v, u):
    return (all(0 <= x <= y for x, y in zip(u, v))
            and all(x <= y for x, y in zip(u, u[1:])))


def partition(v, u):
    width = v[-1] - u[-1]
    return tuple(max([0] + [width + y - x for x, y in zip(v, u) if y > j])
                 for j in range(u[-1]))


def retain(table, key, value):
    # The second coordinate is minus the profit, so minimize both.
    if key not in table or value < table[key]:
        table[key] = value


@lru_cache(None)
def tickets(k, m, center, label):
    n = k + m
    ambient = tuple(range(n + 1)) + (n,)
    pivots = [m + j + 1 - x for j, x in enumerate(label + (0,) * (k - len(label)))]
    rank = tuple(sum(i >= p for p in pivots) for i in range(n + 1)) + (k,)
    upper = sub(ambient, rank)
    menu = {}
    for tail in combinations_with_replacement(range(center + 1), n + 1):
        lower = tail + (center,)
        diff = sub(rank, lower)
        if not fits(rank, lower) or not fits(upper, diff):
            continue
        quotient = sub(upper, diff)
        score = sum(x * (y - z) for x, y, z in zip(tail, quotient, quotient[1:]))
        key = partition(rank, lower), partition(upper, diff)
        retain(menu, key, (score, -sum(tail)))
    return menu


def trial(k, m, b, center):
    n = k + m
    target = -center * (m - k + center)
    labels = [(1,)] * (k * m - 2 * b * (k - 3)) + [(2,) * (k - 3)] * b
    left_width, right_width = k - center, m - k + center
    states = {((0,) * center, (0,) * (k - center)): (0, 0)}
    inspected = reserved = 0
    for step, label in enumerate(reversed(labels)):
        old = inspected
        fresh = {}
        for (x, y), (u, v) in tickets(k, m, center, label).items():
            for (p, q), (s, t) in states.items():
                left = support(left_width, p, x)
                fee = tests(right_width, q, y)
                reserved += fee
                if not left:
                    continue
                inspected += fee
                for a in left:
                    for c in support(right_width, q, y):
                        retain(fresh, (a, c), (u + s, v + t))
        states = fresh
        if center == 2 and 0 < step < b:
            r = k - 2
            bound = lambda j: (j // (r * r) + 1) ** (r - 1)
            require(bound(step) * bound(step + 1) <= inspected - old, (k, m, b, step))
    require(all(s >= target for s, _ in states.values()), (n, center, target))
    hit = any(s == target for s, _ in states.values())
    return inspected, reserved, hit


def main():
    # Each pair gives inspected entries and the larger reservation that
    # includes right products skipped because the left support was empty.
    fixtures = {
        (5, 9, 2): [(90, 112), (36, 36), (0, 0), (0, 0)],
        (5, 11, 3): [(439, 676), (352, 372), (0, 0), (0, 0)],
        (6, 10, 2): [(261, 369), (428, 496), (81, 81), (0, 0), (0, 0)],
    }
    for (k, m, b), expected in fixtures.items():
        log = []
        for z in range(k - 2, -1, -1):
            inspected, reserved, hit = trial(k, m, b, z)
            require(hit == (z == 0), (k, m, b, z, hit))
            log.append((inspected, reserved))
            if hit:
                break
        require(log == expected, (k, m, b, log))
        print((k, m, b), "right buckets, inspected and reserved", log)


if __name__ == "__main__":
    main()

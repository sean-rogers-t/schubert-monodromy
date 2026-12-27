"""Exact Grassmannian degrees and off-diagonal profiles (Python 3.11+).

    python checks/schubert_profiles.py 4 4 2,2 2,2 2,2 2,2
    from checks.schubert_profiles import degree, profiles, solve, lr_product
    d, pairs = solve(4, 4, [(2, 2)] * 4)

The box has k rows and m columns, so the ambient Grassmannian is Gr(k,k+m).
List one partition per labeled flag, omitting trailing zeros if desired.
The CLI prints JSON with keys "degree" and "profiles". Each profile is
(t, (I_1, ..., I_r)), with one increasing tuple of t one-based row indices
per flag in input order. The diagonal t=k is excluded.

This evaluates the Euler balance and two nonvanishing tests of the profile
criterion. The geometry identifying these profiles with pair orbits is a
separate argument. The search can be exponential even for moderate boxes.
"""

import argparse
from collections import Counter
from collections.abc import Iterable, Iterator, Mapping, Set
from functools import lru_cache
from itertools import combinations
import json

Partition = tuple[int, ...]
Inputs = Iterable[Iterable[int]]
Profile = tuple[int, tuple[tuple[int, ...], ...]]


def _ordered(values):
    if not isinstance(values, Iterable) or isinstance(
        values, (str, bytes, bytearray, Mapping, Set)
    ):
        raise ValueError("expected an ordered list of partitions with integer parts")
    return values


def _validate(k: int, m: int, partitions: Inputs) -> tuple[Partition, ...]:
    if any(type(n) is not int or n < 0 for n in (k, m)):
        raise ValueError("k and m must be nonnegative integers")
    padded = []
    for i, values in enumerate(_ordered(partitions), 1):
        part = tuple(_ordered(values))
        if (len(part) > k or any(type(x) is not int or not 0 <= x <= m for x in part)
                or any(x < y for x, y in zip(part, part[1:]))):
            raise ValueError(f"flag {i} needs a weakly decreasing partition in the {k} x {m} box")
        padded.append(part + (0,) * (k - len(part)))
    return tuple(padded)


def _strips(shape, size, m, before):
    """Add one horizontal strip of this size subject to the LR word rule.

    The previous strip is shape / before (absent on the first step).
    In a row read from right to left, the new label precedes the previous
    label. Thus through this row its cumulative count may not exceed the
    previous label's count strictly above the row.
    """
    prefixes = [((), 0)]  # new row lengths, number of new boxes used
    limit = size if before is None else 0
    ceiling = m
    for r, old in enumerate(shape):
        extended = []
        for prefix, used in prefixes:
            # New lengths interlace old ones. Lower rows can still take
            # at most (old - shape[-1]) boxes by telescoping.
            low = max(0, size - used - (old - shape[-1]))
            high = min(ceiling - old, limit - used)
            for add in range(low, high + 1):
                extended.append((prefix + (old + add,), used + add))
        if not extended:
            return
        prefixes = extended
        ceiling = old
        if before is not None:
            limit = min(size, limit + old - before[r])
    for new, _ in prefixes:
        yield new


@lru_cache(maxsize=4096)
def _binary(m, left, right):
    """LR tableau counts in a box. Keep the last two shapes for the word test."""
    if sum(left) < sum(right):
        left, right = right, left
    states = {(None, left): 1}
    for size in right:
        if not size:
            break
        following = Counter()
        for (before, shape), count in states.items():
            for new in _strips(shape, size, m, before):
                following[shape, new] += count
        states = following
    counts = Counter()
    for (_, shape), count in states.items():
        counts[shape] += count
    return tuple(counts.items())


def _multiply(m, product, factor):
    if not any(factor):
        return product
    result = Counter()
    for shape, multiplicity in product.items():
        for new, count in _binary(m, shape, factor):
            result[new] += multiplicity * count
    return result


def _product(k, m, parts):
    product = {(0,) * k: 1}
    for factor in parts:
        product = _multiply(m, product, factor)
        if not product:
            break
    return product


def lr_product(k: int, m: int, partitions: Inputs) -> dict[Partition, int]:
    """Multiply Schubert classes in a k by m box, in any total codimension.

    Keys are padded to k rows. Missing terms have coefficient zero, so the
    empty dictionary represents vanishing. The empty product is the unit.
    """
    return dict(_product(k, m, _validate(k, m, partitions)))


def _degree(k, m, parts):
    if sum(map(sum, parts)) != k * m:
        raise ValueError("the partitions must have total area k*m")
    return _product(k, m, parts).get((m,) * k, 0)


def degree(k: int, m: int, partitions: Inputs) -> int:
    """Return the top intersection number, including zero. Require area k*m."""
    return _degree(k, m, _validate(k, m, partitions))


def _quotient(part, complement):
    """Normalize thresholds m - part[j_l] on Gr(u,m), with one-based j_l.

    Pivots must increase strictly. A bound at p >= l forces a bound smaller
    by p-l at l. In partition coordinates this is a suffix maximum with zero.
    """
    u = len(complement)
    beta = [0] * u
    bound = 0
    for p in range(u, 0, -1):
        bound = max(bound, part[complement[p - 1] - 1] - u + p)
        beta[p - 1] = bound
    return tuple(beta)


def _choices(m, t, part):
    """One arm's subset, two partitions and contribution to the balance."""
    k = len(part)
    u = k - t
    rows = range(1, k + 1)
    for chosen in combinations(rows, t):
        complement = tuple(j for j in rows if j not in chosen)
        beta = _quotient(part, complement)
        if beta[0] > m - u:  # u > 0 off the diagonal
            continue
        alpha = tuple(u + s - i for s, i in enumerate(chosen, 1))
        # The Euler pairing telescopes to t*(m-u) minus these contributions.
        weight = sum(part[i - 1] for i in chosen) - sum(alpha)
        yield chosen, alpha, beta, weight


def _fixed_t(k, m, parts, t) -> Iterator[Profile]:
    u = k - t
    arms = [tuple(_choices(m, t, part)) for part in parts]
    # Independent bounds on what the unprocessed flags can contribute.
    bounds = [(0, 0)]
    for arm in reversed(arms):
        if not arm:
            return
        low, high = bounds[-1]
        weights = [choice[-1] for choice in arm]
        bounds.append((low + min(weights), high + max(weights)))
    bounds.reverse()

    # Partial products lie in the t by u and u by (m-u) boxes, respectively.
    # Once either vanishes, every extension of that prefix also vanishes.
    stack = [(t * (m - u), (), {(0,) * t: 1}, {(0,) * u: 1})]
    while stack:
        remaining, indices, left, right = stack.pop()
        pos = len(indices)
        if pos == len(arms):
            if remaining == 0:
                yield t, indices
            continue
        low, high = bounds[pos + 1]
        for chosen, alpha, beta, weight in reversed(arms[pos]):
            if not low <= remaining - weight <= high:
                continue
            new_left = _multiply(u, left, alpha)
            if not new_left:
                continue
            new_right = _multiply(m - u, right, beta)
            if new_right:
                stack.append((remaining - weight, indices + (chosen,), new_left, new_right))


def solve(k: int, m: int, partitions: Inputs) -> tuple[int, tuple[Profile, ...]]:
    """Return (degree, profiles) for a problem of total area k*m.

    Dimensions are nonnegative integers. Zero partitions are allowed and
    retain their labels. Degrees zero and one have no off-diagonal pairs.
    """
    parts = _validate(k, m, partitions)
    d = _degree(k, m, parts)
    if d <= 1:
        return d, ()
    return d, tuple(profile for t in range(max(0, k - m), k)
                    for profile in _fixed_t(k, m, parts, t))


def profiles(k: int, m: int, partitions: Inputs) -> tuple[Profile, ...]:
    """Return just the off-diagonal profiles, ordered lexicographically."""
    return solve(k, m, partitions)[1]


def main():
    parser = argparse.ArgumentParser(description="Compute a Schubert degree and off-diagonal profiles.")
    parser.add_argument("k", type=int, help="number of rows")
    parser.add_argument("m", type=int, help="number of columns")
    parser.add_argument("partitions", nargs="*", metavar="PARTITION",
                        help="one argument per flag, e.g. 3,2,2 or 1 or 0")
    args = parser.parse_args()
    try:
        parts = [tuple(map(int, arg.split(","))) for arg in args.partitions]
        d, pairs = solve(args.k, args.m, parts)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps({"degree": d, "profiles": pairs}))


if __name__ == "__main__":
    main()

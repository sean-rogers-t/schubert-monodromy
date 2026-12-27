"""Nonempty general Schubert intersections in positive dimension, k rows by m columns.

The connectedness decision uses no full wreath classification.
See docs/Connected.md for the hypotheses and proof status.
"""

from dataclasses import dataclass, asdict
import argparse
import json
from math import comb, prod

if __package__:
    from . import flag_pencil as fp, schubert_profiles as sp
else:
    import flag_pencil as fp, schubert_profiles as sp


@dataclass(frozen=True)
class Section:
    dimension: int
    degree: int
    connected: bool
    components: int
    degree_each: int
    sectional_genus_each: int
    branch_values: int
    component_group_inner_first: tuple


def _prepare(k, m, partitions):
    parts = sp._validate(k, m, partitions)
    t = k * m - sum(map(sum, parts))
    if t < 1:
        raise ValueError("expected positive dimension required")
    parts += ((1,) + (0,) * (k - 1),) * t
    d = sp.degree(k, m, parts)
    if not d:
        raise ValueError("empty general intersection")
    b = fp._curve(k, m, parts, d, len(parts) - 1, 0)
    if b < 0 or b % 2:
        raise ArithmeticError("unexpected ramification")
    return parts, t, d, b


def connected(k, m, partitions):
    """Decision using only the last-box formula and ordered-pair profiles."""
    pp, _, d, b = _prepare(k, m, partitions)
    return d == 1 or (b > 0 and len(sp.profiles(k, m, pp)) == 1)


def describe(k, m, partitions):
    """Exact component data, using the written group classification."""
    pp, t, d, b = _prepare(k, m, partitions)
    levels = fp.sg.classify(k, m, pp).levels
    size = 1
    if b:
        if not levels or levels[0][1] != 1:
            raise ArithmeticError("expected a natural symmetric bottom level")
        size, _ = levels[0]
        levels = levels[1:]
    count, remainder = divmod(d, size)
    if remainder or count != prod(comb(n, j) for n, j in levels):
        raise ArithmeticError("unexpected component degree")
    genus, rem = divmod(b - 2 * d, 2 * count)
    if rem or genus < -1 or (size == 1 and genus != -1):
        raise ArithmeticError("unexpected sectional genus")
    return Section(t, d, count == 1, count, size, genus + 1, b, levels)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("partitions", nargs="*")
    parser.add_argument("--connected-only", action="store_true")
    args = parser.parse_args()
    try:
        p = [tuple(map(int, s.split(","))) for s in args.partitions]
        if args.connected_only:
            data = {"connected": connected(args.k, args.m, p)}
        else:
            data = asdict(describe(args.k, args.m, p))
    except ValueError as ex:
        parser.error(str(ex))
    print(json.dumps(data))

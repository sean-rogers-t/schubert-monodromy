"""Exact counts on general one-step pencils of ordinary Grassmannian Schubert problems.

    python -B checks/flag_pencil.py 4 4 2,2 2,2 2,2 2,2
    from checks.flag_pencil import pencil, branch_table

The varying input (flag, step) is ONE-BASED, step is a subspace dimension.
The returned levels, branch counts and local multiplicities are inner first.
Mathematical dependencies and limitations are in docs/BranchLevels.md.
The table of ramification degrees uses only the balanced single incidence.
Separating levels uses the written classification outside Lean.
"""

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import comb, prod

if __package__:
    from . import schubert_group as sg, schubert_profiles as sp
else:
    import schubert_group as sg
    import schubert_profiles as sp


def _roots(n, change):
    # A dual tautological line has opposite sign. Change a single ambient
    # Chern root by -1, keeping all roots distinct at each vertex.
    return ((-1 if change else 0), *range(1, n)) if n else ()


def _hom(source, target):
    """Top and first Chern classes of Hom(source,target) at a fixed point."""
    top = 1
    for x in source:
        if x in target:
            return 0, 0
        for y in target:
            top *= y - x
    return top, len(source) * sum(target) - len(target) * sum(source)


@lru_cache(maxsize=64)
def _terms(n, k, change):
    weights = _roots(n, change)
    terms = []
    for selected in combinations(weights, k):
        rest = tuple(x for x in weights if x not in selected)
        det, trace = _hom(selected, rest)
        terms.append((selected, rest, det, trace))
    return terms


@lru_cache(maxsize=256)
def _arm(marks, target):
    """Contract one arm from its last marked position towards its leaf.

    The second coordinate inserts c1(equations) - c1(relative tangent).
    A zero top Chern factor annihilates both coordinates.
    """
    if not marks:
        return 1, 0
    total = weighted = 0
    for sel, rest, den, tan in _terms(*marks[-1]):
        num, eq = _hom(sel, target)
        if num == 0:
            continue
        deg, trace = _arm(marks[:-1], rest)
        factor = Fraction(num, den)
        total += factor * deg
        weighted += factor * (trace + deg * (eq - tan))
    return total, weighted


def _marked(k, m, parts):
    # Keep just the last positive row of each constant run.
    return tuple(
        tuple(
            (m + j - length, j)
            for j, length in enumerate(p, 1)
            if length and (j == k or length > p[j])
        )
        for p in parts
    )


def _push(k, m, arms, moving):
    steps = [tuple((p, j, (i, p) == moving) for p, j in arm) for i, arm in enumerate(arms, 1)]
    degree = value = 0
    for _, rest, den, tan in _terms(k + m, k, False):
        mass = Fraction(1, den)
        trace = -tan * mass
        for arm in steps:
            d, t = _arm(arm, rest)
            mass, trace = mass * d, mass * t + trace * d
            if not mass and not trace:
                break
        degree += mass
        value += trace
    if degree.denominator != 1 or value.denominator != 1:
        raise ArithmeticError("nonintegral pushforward")
    return int(degree), int(value)


def _localized(k, m, padded, degree):
    arms = _marked(k, m, padded)
    d0, base = _push(k, m, arms, None)
    if d0 != degree:
        raise ArithmeticError("localization and LR degrees differ")
    counts = {}
    for i, arm in enumerate(arms, 1):
        for p, _ in arm:
            d, new = _push(k, m, arms, (i, p))
            value = new - base
            if d != degree or value < 0 or value % 2:
                raise ArithmeticError("invalid ramification total")
            counts[i, p] = value
    return counts


def _curve(k, m, parts, degree, i, row):
    """Lower the moving corner and integrate the canonical class of that curve.

    Here i and row are zero-based. Return the total ramification, even for a
    disconnected curve. Each raised term is a top-degree Schubert product.
    """
    p = parts[i]
    moved = p[:row] + (p[row] - 1,) + p[row + 1 :]
    mu = parts[:i] + (moved,) + parts[i + 1 :]
    correction = 0
    pluecker = None
    repeated = {}
    for t, shape in enumerate(mu):
        if shape in repeated:
            values = repeated[shape]
        else:
            values = []
            for j, value in enumerate(shape):
                if value == (shape[j - 1] if j else m):
                    values.append(0)
                    continue
                up = shape[:j] + (value + 1,) + shape[j + 1 :]
                values.append(sp.degree(k, m, mu[:t] + (up,) + mu[t + 1 :]))
            repeated[shape] = values
        if t == i and values[row] != degree:
            raise ArithmeticError("the restored corner has the wrong degree")
        if pluecker is None:
            pluecker = sum(values)
        if pluecker != sum(values) or pluecker < degree:
            raise ArithmeticError("inconsistent curve degrees")
        correction += sum((x + j) * d for j, (x, d) in enumerate(zip(shape, values, strict=True)))
    return 2 * degree - (k + m) * pluecker + correction


def _ramification(k, m, parts, degree):
    result = {}
    prior = {}
    for i, arm in enumerate(_marked(k, m, parts)):
        for p, j in arm:
            key = (parts[i], j)
            if key not in prior:
                prior[key] = _curve(k, m, parts, degree, i, j - 1)
            r = prior[key]
            if r < 0 or r % 2:
                raise ArithmeticError("invalid ramification total")
            result[i + 1, p] = r
    return result


def ramification(k, m, partitions):
    """Sum of ramification indices minus one, over each moving corner.

    This computation is independent of the wreath classification. An
    unlisted proper step has value zero.
    """
    parts = sp._validate(k, m, partitions)
    d = sp.degree(k, m, parts)
    if not d:
        raise ValueError("a positive degree is required")
    return _ramification(k, m, parts, d)


def _collapse(k, m, parts, level):
    """Delete a bottom level by iterating the adjacent-subset reductions."""
    letters, j = level
    for size in reversed(range(1, j + 1)):
        d, profiles = sp.solve(k, m, parts)
        h, q, a = sg._dimensions(k, m, parts, profiles[-1])
        t, beta = sg._transform(h, q, a)
        reduced, n, r, e = sg._component(d, t, beta, h + q)
        if (n, r) != (letters, size) or e >= d:
            raise ArithmeticError("invalid adjacent-subset level")
        k, m, parts = reduced
    return k, m, parts


@dataclass(frozen=True)
class Pencil:
    degree: int
    levels: sg.Levels
    branches: tuple[int, ...]
    swaps: tuple[int, ...]
    distinct: int
    total_ramification: int
    components: int
    genus_each: int
    full_global_action: bool
    missing_signs_per_component: int


def _report(group, counts):
    d = group.degree
    swapped = []
    scale = 1
    for n, j in group.levels:
        swapped.append(scale * comb(n - 2, j - 1))
        scale *= comb(n, j)
    components = 1
    first = len(counts)
    for (n, j), b in reversed(list(zip(group.levels, counts, strict=True))):
        if b:
            break
        first -= 1
        components *= comb(n, j)
    ram = sum(a * b for a, b in zip(swapped, counts, strict=True))
    g, rem = divmod(ram - 2 * d, 2 * components)
    if rem or g < -1 or d != scale:
        raise ArithmeticError("inconsistent Riemann-Hurwitz calculation")
    return Pencil(
        d,
        group.levels,
        tuple(counts),
        tuple(swapped),
        sum(counts),
        ram,
        components,
        1 + g,
        all(counts),
        counts[:first].count(0),
    )


def branch_table(k, m, partitions):
    """Report one pencil per original positive corner, omitting unused steps."""
    parts = sp._validate(k, m, partitions)
    group = sg.classify(k, m, parts)
    d = group.degree
    if not d:
        raise ValueError("a positive degree is required")
    current = _ramification(k, m, parts, d)
    counts = {p: [] for p in current}
    for n, j in group.levels:
        factor = comb(n, j)
        d //= factor
        if d == 1:
            outer = {}
        else:
            k, m, parts = _collapse(k, m, parts, (n, j))
            outer = _ramification(k, m, parts, d)
            if not outer.keys() <= current.keys():
                raise ArithmeticError("normalization introduced a flag step")
        for p in counts:
            x = current.get(p, 0) - factor * outer.get(p, 0)
            b, rem = divmod(x, comb(n - 2, j - 1))
            if rem or b < 0:
                raise ArithmeticError("invalid branch coefficient")
            counts[p].append(b)
        current = outer
    if any(not any(row[i] for row in counts.values()) for i in range(len(group.levels))):
        raise ArithmeticError("a wreath level has no branch divisor")
    return {p: _report(group, row) for p, row in counts.items()}


def pencil(k, m, partitions, flag, step):
    """General pencil moving F^flag_step with all other steps fixed."""
    parts = sp._validate(k, m, partitions)
    if (
        type(flag) is not int
        or type(step) is not int
        or not (1 <= flag <= len(parts) and 1 <= step < k + m)
    ):
        raise ValueError("expected a one-based flag number and proper subspace dimension")
    table = branch_table(k, m, parts)
    if (flag, step) in table:
        return table[flag, step]
    group = sg.classify(k, m, parts)
    return _report(group, [0] * len(group.levels))


def main():
    parser = argparse.ArgumentParser(description="Branch counts on general flag-step pencils.")
    parser.add_argument("k", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("partitions", nargs="*")
    args = parser.parse_args()
    try:
        parts = [tuple(map(int, p.split(","))) for p in args.partitions]
        results = branch_table(args.k, args.m, parts)
    except ValueError as exc:
        parser.error(str(exc))
    print(
        json.dumps([dict(flag=i, step=p, **asdict(r)) for (i, p), r in results.items()], indent=2)
    )


if __name__ == "__main__":
    main()

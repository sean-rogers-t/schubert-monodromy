"""Compute a proposed Schubert permutation group by LR products alone.

    python -B checks/schubert_group.py 4 4 2,2 2,2 2,2 2,2
    from checks.schubert_group import classify
    result = classify(4, 4, [(2, 2)] * 4)
    assert result.levels == ((4, 2),)

Read docs/Algorithm.md and docs/Full.md for the mathematical dependency.
The full wreath conclusion is a written proof under review, outside Lean.
The underlying criterion for full symmetry has a separate Lean proof.

Levels are listed from innermost to outermost. A pair (N,j) means the
action of S_N on j-element subsets. An independent copy acts on each
fiber. The empty problem (degree 0) has no associated group.
"""

import argparse
from dataclasses import dataclass
import json
from math import comb, factorial, isqrt
import sys

if __package__:
    from . import schubert_profiles as sp
else:
    import schubert_profiles as sp

Arm = tuple[int, ...]
Levels = tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Group:
    degree: int
    levels: Levels

    @property
    def order(self):
        if not self.degree:
            return None
        order = points = 1
        for n, j in reversed(self.levels):
            order *= factorial(n) ** points
            points *= comb(n, j)
        return order

    @property
    def symmetric(self):
        return None if not self.degree else self.degree == 1 or self.levels == ((self.degree, 1),)

    @property
    def valencies(self):
        """Off-diagonal counts from one point, smallest distance first."""
        if not self.degree:
            return None
        counts = []
        scale = 1
        for n, j in self.levels:
            counts.extend(scale * comb(j, i) * comb(n - j, i) for i in range(1, j + 1))
            scale *= comb(n, j)
        return tuple(counts)


def from_valencies(counts) -> Group:
    """Decode a positive-degree problem from counts sorted by *distance*.

    The list is the nonzero entries of the histogram of k-dim(H ∩ P)
    as P varies over the other solutions, starting at the smallest distance.
    Magnitudes must not be sorted. Reject malformed wreath signatures.
    An empty list represents one solution. See docs/Algorithm.md.
    """
    values = tuple(sp._ordered(counts))
    if any(type(v) is not int or v < 1 for v in values):
        raise ValueError("expected positive integer valencies")
    levels = []
    remaining = values
    while remaining:
        v = remaining[0]
        if len(remaining) == 1 or remaining[1] % (1 + v) == 0:
            n, j = v + 1, 1
        else:
            # v = j(n-j), 4w = v(j-1)(n-j-1) = v(v-n+1).
            n = v + 1 - 4 * remaining[1] // v
            gap = n * n - 4 * v
            if n < 4 or gap < 0:
                raise ValueError("invalid adjacent valencies")
            j = (n - isqrt(gap)) // 2
        if not (1 <= j <= len(remaining) and 2 * j <= n):
            raise ValueError("invalid subset level")
        for i in range(1, j + 1):
            if comb(j, i) * comb(n - j, i) != remaining[i - 1]:
                raise ValueError("invalid within-level valencies")
        size = comb(n, j)
        tail = remaining[j:]
        if any(w % size for w in tail):
            raise ValueError("invalid between-level valencies")
        levels.append((n, j))
        remaining = tuple(w // size for w in tail)
    return Group(1 + sum(values), tuple(levels))


def _require(condition, text):
    if not condition:
        raise ArithmeticError(text)


def _arm_euler(u, v, v0):
    # One summand in the Euler pairing, with the terminal arrow included.
    return sum(x * (y - z) for x, y, z in zip(u, v, v[1:] + (v0,), strict=True))


def _combine(a, b, sign):
    return tuple(x + sign * y for x, y in zip(a, b, strict=True))


@dataclass(frozen=True)
class Dimension:
    center: int
    arms: tuple[Arm, ...]

    def __add__(self, other):
        return Dimension(
            self.center + other.center,
            tuple(_combine(u, v, 1) for u, v in zip(self.arms, other.arms, strict=True)),
        )

    def __sub__(self, other):
        return Dimension(
            self.center - other.center,
            tuple(_combine(u, v, -1) for u, v in zip(self.arms, other.arms, strict=True)),
        )

    def euler(self, other):
        return self.center * other.center + sum(
            _arm_euler(u, v, other.center) for u, v in zip(self.arms, other.arms, strict=True)
        )


def _partition(z, width, u, v):
    """Compress the inequalities u in v on one injective arm.

    If u jumps to l at ambient dimension p, the l-th pivot is <= p.
    Include later constraints by taking the suffix maximum. Appending
    the center to each arm contributes only the automatic final bound.
    """
    bounds = [0] * z
    prev = 0
    for l, p in zip(u, v, strict=True):
        if not prev <= l <= min(z, p):
            raise ValueError("invalid subspace dimensions along an arm")
        if l > prev:
            bounds[l - 1] = width + l - p
        prev = l
    suffix = 0
    for i in reversed(range(z)):
        suffix = bounds[i] = max(suffix, bounds[i])
    return tuple(bounds)


def _compress(u, v):
    """Return the ordinary problem corresponding to a known finite positive incidence."""
    k = u.center
    m = v.center - k
    _require(0 <= k <= v.center and u.euler(v - u) == 0, "expected a balanced incidence")
    parts = tuple(_partition(k, m, a, b) for a, b in zip(u.arms, v.arms, strict=True))
    _require(sum(map(sum, parts)) == k * m, "compressed incidence has the wrong codimension")
    return k, m, parts


def _choices(z, lower, upper):
    """Every monotone arm between the indicated pointwise limits."""

    def visit(j, prev):
        if j == len(lower):
            yield ()
            return
        for x in range(max(prev, lower[j]), min(z, upper[j]) + 1):
            for tail in visit(j + 1, x):
                yield (x,) + tail

    return visit(0, 0)


def _add(u, v):
    return _combine(u, v, 1)


def _extreme(v, lower, upper, largest, central, local):
    """Generic subobjects between two dimension bounds with zero linear scores.

    Select the largest or smallest by inclusion using the lattice lemma.
    At each prefix we need only an optimal witness per (score, LR shape).
    No LR cancellations are possible. We stop at the first viable center.
    """
    centers = range(lower.center, upper.center + 1)
    for z in reversed(centers) if largest else centers:
        width = v.center - z
        score = central(z)
        states = {(score, (0,) * z): (0, ())}
        for j, arm in enumerate(v.arms):
            options = {}
            for u in _choices(z, lower.arms[j], upper.arms[j]):
                key = (local(z, j, u), _partition(z, width, u, arm))
                weight = sum(u) * (1 if largest else -1)
                if key not in options or weight > options[key][0]:
                    options[key] = (weight, u)
            following = {}
            for (current, shape), (weight, path) in states.items():
                for (change, factor), (extra, u) in options.items():
                    combined = _add(current, change)
                    for term, _ in sp._binary(width, shape, factor):
                        key = (combined, term)
                        if key not in following or weight + extra > following[key][0]:
                            following[key] = (weight + extra, path + (u,))
            states = following
            if not states:
                break
        paths = [witness for (total, _), witness in states.items() if not any(total)]
        if paths:
            return Dimension(z, max(paths)[1])
    raise ArithmeticError("no subobject at an extremal step")


def _transform(h, q, a):
    b = h - a
    c = q - b
    _require(a.euler(c) == 0, "expected a profile of zero excess")
    if b.euler(b) == 0:
        return h, b
    alpha = _extreme(
        h,
        a,
        h,
        True,
        lambda z: (z * c.center,),
        lambda _, i, u: (_arm_euler(u, c.arms[i], c.center),),
    )
    y = _extreme(
        q,
        b - b,
        b,
        False,
        lambda z: tuple(r.center * (q.center - z) for r in (a, alpha)),
        lambda z, i, u: tuple(
            _arm_euler(r.arms[i], _combine(q.arms[i], u, -1), q.center - z) for r in (a, alpha)
        ),
    )
    beta = alpha - a - y
    _require(
        beta.euler(beta) == 0
        and beta.center >= 0
        and all(t >= 0 for arm in beta.arms for t in arm),
        "invalid transformed displacement",
    )
    return alpha + y, beta


def _dimensions(k, m, parts, profile):
    t, choices = profile
    h = Dimension(k, (tuple(range(1, k + 1)),) * len(parts))
    q = Dimension(m, tuple(tuple(m - x for x in p) for p in parts))
    a = Dimension(
        t,
        tuple(tuple(sum(i <= j for i in indices) for j in range(1, k + 1)) for indices in choices),
    )
    return h, q, a


def _divide(a, b):
    _require(b > 0 and a > 0 and a % b == 0, f"expected a positive integer ratio, got {a}/{b}")
    return a // b


def _component(d, t, beta, ambient):
    """Return the lower-degree problem, N, j, and its expected degree."""
    if not beta.center:
        quotient = _compress(t, ambient)
        e = sp.degree(*quotient)
        return quotient, _divide(d, e), 1, e

    minus = _compress(t - beta, ambient)
    plus = _compress(t + beta, ambient)
    dm, dp = sp.degree(*minus), sp.degree(*plus)
    # d*r = dm*(s+1) and d*s = dp*(r+1) count incident edges on each side.
    denominator = d * d - dm * dp
    r = _divide(dm * (d + dp), denominator)
    s = _divide(dp * (d + dm), denominator)
    return (minus, r + s, r, dm) if r <= s else (plus, r + s, s, dp)


def _classify(k, m, parts):
    d, profiles = sp.solve(k, m, parts)
    if d < 2:
        return Group(d, ())
    if len(profiles) == 1:
        return Group(d, ((d, 1),))

    # Profiles are sorted by intersection dimension. The last is nearest.
    h, q, a = _dimensions(k, m, parts, profiles[-1])
    t, beta = _transform(h, q, a)
    reduced, n, j, e = _component(d, t, beta, h + q)
    _require(0 < e < d and 1 <= j and 2 * j <= n, "invalid degree reduction")
    smaller = _classify(*reduced)
    _require(smaller.degree == e, "inconsistent reduced degree")
    outer = smaller.levels
    if j > 1:
        _require(outer and outer[0] == (n, j - 1), "unexpected action on adjacent subsets")
        outer = outer[1:]
    levels = ((n, j),) + outer
    _require(comb(n, j) * e == comb(n, j - 1) * d, "subset sizes disagree")
    _require(sum(r for _, r in levels) == len(profiles), "orbital count disagrees")
    return Group(d, levels)


def classify(k: int, m: int, partitions: sp.Inputs) -> Group:
    """Inputs as in schubert_profiles.solve. Exact, potentially exponential.

    Return degree and levels, innermost first, including an empty tuple
    in degrees zero and one. For very large problems the series of levels
    is far more compact than the order or the permutation representation.
    """
    parts = sp._validate(k, m, partitions)
    return _classify(k, m, parts)


def main():
    parser = argparse.ArgumentParser(
        description="Apply the written Grassmannian group classification."
    )
    parser.add_argument("k", type=int, help="number of rows")
    parser.add_argument("m", type=int, help="number of columns")
    parser.add_argument(
        "partitions", nargs="*", metavar="PARTITION", help="one per flag, e.g. 3,2 or 0"
    )
    parser.add_argument(
        "--order", action="store_true", help="also compute the group order, possibly very large"
    )
    args = parser.parse_args()
    try:
        parts = [tuple(map(int, p.split(","))) for p in args.partitions]
        result = classify(args.k, args.m, parts)
        data = {
            "degree": result.degree,
            "levels_inner_first": result.levels,
            "symmetric": result.symmetric,
        }
        if args.order:
            data["order"] = result.order
        if result.degree:
            data["valencies_nearest_first"] = result.valencies
        # A modest degree can have an order exceeding Python's default
        # decimal digit limit. Extend only for our own computed integers.
        limit = sys.get_int_max_str_digits()
        biggest = max(result.degree, data.get("order") or 0).bit_length()
        digits = 1 + biggest * 302 // 1000
        try:
            if limit and digits > limit:
                sys.set_int_max_str_digits(digits)
            print(json.dumps(data))
        finally:
            if limit and digits > limit:
                sys.set_int_max_str_digits(limit)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

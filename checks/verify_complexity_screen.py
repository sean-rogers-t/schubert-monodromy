"""Finite controls for the sorted-row screen. Python 3.11+, standard library.

Run python -B checks/verify_complexity_screen.py from the project root.
For the optional cross-check, with the project imports on LEAN_PATH, run

  python -B checks/verify_complexity_screen.py --emit .lake/screen.json
  lean -j1 --run checks/run_complexity_screen.lean .lake/screen.json > .lake/screen.out
  python -B checks/verify_complexity_screen.py --compare .lake/screen.out

The oracle maximizes signed scores over all subsets, including subsets that
could later fail a support condition. The comparison uses the existing Python
tableau and profile programs for degrees and towers. The numerical criteria
are shared with Lean. These tests cannot prove the geometric implications.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from schubert_group import classify
from schubert_profiles import solve


def require(ok, details):
    if not ok:
        raise ValueError(details)


def rectangle(k, m):
    return [x[::-1] for x in combinations_with_replacement(range(m + 1), k)]


def score(p, selected):
    """Rows are zero-based. Pay for each later row outside the selection."""
    return sum(p[i] - sum(h not in selected for h in range(i + 1, len(p)))
               for i in selected)


@cache
def best(p, a):
    return max(score(p, subset) for subset in combinations(range(len(p)), a))


@cache
def separate(p, a):
    """Relax distinctness and optimize each position in its possible window."""
    d = len(p) - a
    return sum(max(p[i] - (d + j - i) for i in range(j, d + j + 1)) for j in range(a))


def all_arms():
    """Recompute the signed arm Euler form directly on ranks at times 0..k+m."""
    count = Counter()
    for k in range(7):
        for m in range(7):
            times = range(k + m + 1)
            for p in rectangle(k, m):
                pivots = [m + i + 1 - x for i, x in enumerate(p)]
                ranks = [sum(j <= t for j in pivots) for t in times]
                weights = sorted((x + i for i, x in enumerate(p)), reverse=True)
                for a in range(k + 1):
                    for selected in combinations(range(k), a):
                        z = [sum(pivots[i] <= t for i in selected) for t in times]
                        v = [t - 2 * ranks[t] + z[t] for t in times] + [m - k + a]
                        euler = sum(z[t] * (v[t] - v[t + 1]) for t in times)
                        require(score(p, selected) == -euler, (m, p, selected, euler))
                        count["subsets"] += 1
                        count["negative scores"] += euler > 0
                    cap = best(p, a)
                    prefix = sum(weights[:a]) - sum(range(k - a, k))
                    require(0 <= cap == prefix <= separate(p, a), (m, p, a))
                    count["maxima"] += 1
                    count["strict gains"] += cap < separate(p, a)
                    count["tied cutoffs"] += 0 < a < k and weights[a-1] == weights[a]
    require((count["subsets"], count["maxima"]) == (148863, 21021), count)
    print("All arms in boxes through 6 x 6", dict(count))


def centers(k, n):
    gap = 3 if n <= 3 else 2
    return range(gap, k - gap + 1)


def margins(k, m, rows, term=best):
    return tuple(a * (m - k + a) - sum(term(p, a) for p in rows)
                 for a in centers(k, len(rows)))


def multisets():
    """Every multiset of nonempty conditions of total area 16 in 4 x 4."""
    parts = sorted(filter(any, rectangle(4, 4)), key=sum)

    def extend(start, left, labels):
        if not left:
            yield labels
            return
        for i in range(start, len(parts)):
            size = sum(parts[i])
            if size > left:
                break
            yield from extend(i, left - size, labels + (parts[i],))

    yield from extend(0, 16, ())


def census():
    count = Counter()
    for labels in multisets():
        degree, pairs = solve(4, 4, labels)
        count["problems"] += 1
        if degree < 2:
            count[("zero", "one")[degree]] += 1
            continue
        count["many"] += 1
        gap = 3 if len(labels) <= 3 else 2
        dims = [a for a, _ in pairs] + [4]
        require(pairs and all(y - x >= gap for x, y in zip(dims, dims[1:])), labels)
        for a, indices in pairs:
            value = sum(score(p, tuple(i - 1 for i in chosen))
                        for p, chosen in zip(labels, indices, strict=True))
            require(value == a * a, (labels, a, indices, value))
        ms = margins(4, 4, labels)
        passed = all(x > 0 for x in ms)
        old = all(x > 0 for x in margins(4, 4, labels, separate))
        require(not old or passed, labels)
        count["sorted pass"] += passed
        count["separate pass"] += old
        count["vacuous pass"] += not ms
        if len(pairs) > 1:
            require(not passed and ms == (0,), (labels, pairs, ms))
            count["multiple profiles"] += 1
        elif not passed:
            count["one profile, declined"] += 1
    require(count == Counter({"problems": 12800, "zero": 3101, "one": 2413,
                              "many": 7286, "sorted pass": 4919, "separate pass": 4541,
                              "vacuous pass": 28, "multiple profiles": 14,
                              "one profile, declined": 2353}), count)
    print("Unordered 4 x 4 census, pass counts restricted to degree > 1", dict(count))


def batches():
    # One arithmetic batch per rectangle. The labels need not sum to km.
    for k in range(7):
        for m in range(7):
            yield k, m, rectangle(k, m), False

    # Two balanced problems beyond machine precision, with a tie and a unit gap.
    w = 2**70
    p = (w+3, w+2, w+1, w)
    yield 4, 2*w+3, [p, p, (), ()], False
    yield 4, 2*w+4, [p, p, (2, 1, 1), ()], False

    # Strict improvement over separate rebates, then equalities on both
    # a two-profile problem and a one-profile problem.
    yield 4, 4, [(2,), (2, 1), (3, 1), (3, 3, 1)], True
    yield 4, 4, [(2, 2)] * 4, True
    yield 4, 4, [(3, 1)] * 4, True
    few = [(2, 1), (3, 1), (4, 3, 2)]
    yield 4, 4, few, True
    yield 4, 4, few + [()], True

    # Different imprimitive towers at the same degree, and a reflected input.
    yield 4, 6, [(2, 2, 2), (1,), (4,)] * 2 + [(1,)] * 2, True
    yield 4, 6, [(1, 1, 1), (2,), (5,)] * 2 + [(2,)] * 2, True
    yield 4, 5, [(4, 3)] + [(1, 1, 1)] * 3 + [(1,)] * 4, True
    yield 5, 4, [(2, 2, 2, 1)] + [(3,)] * 3 + [(1,)] * 4, True
    yield 4, 5, [(2, 1), (3, 1), (3, 1), (3, 2)] + [(1,)] * 4, True
    yield 5, 4, [(2, 1), (2, 1, 1), (2, 1, 1), (2, 2, 1)] + [(1,)] * 4, True

    # Margins (4,1), (1,0,1), (0,1,0). Checking just endpoints misses
    # the middle equality, while checking just the middle misses both endpoints.
    yield 5, 5, [(3,)] * 8 + [(1,)], True
    yield 6, 6, [(4, 2), (5, 4, 2), (4, 2, 1), (3, 3, 2, 2, 1, 1)], True
    yield 6, 6, [(3, 3, 3, 0)] * 4, True
    # Three flags and a nonempty test range. The fourth, empty label
    # changes the gap, introduces an equality at a = 4 and leaves the degree.
    triple = [(4, 4, 3, 2), (4, 4, 2, 2, 1), (4, 4, 2)]
    yield 6, 6, triple, True
    yield 6, 6, triple + [()], True
    yield 5, 7, [(1,)] * 31 + [(2, 2)], True
    yield 6, 10, [(1,)] * 48 + [(2, 2, 2)] * 2, False

    # A nonvacuous clear test of degree zero, the unit, small-rank fallback,
    # and malformed area, height, width and row order.
    yield 4, 5, [(1,)] * 11 + [(1, 1, 1, 1), (5,)], True
    yield 3, 3, [(3, 3, 3)], True
    yield 2, 10, [(5,)] * 4, True
    yield 0, 7, [(), ()], True
    yield 4, 4, [(1,)], True
    yield 4, 5, [(5, 5, 5, 5, 0)], True
    yield 4, 4, [(5,), (4, 4, 3)], True
    yield 5, 4, [(4, 4, 4, 4), (1, 3)], True


def expected(k, m, labels, run):
    rows = [p[:k] + (0,) * max(0, k - len(p)) for p in labels]
    n = len(labels)
    terms = [[best(p, a) for p in rows] for a in range(k + 1)]
    # For m + a < k the signed threshold is negative. Clipping it to
    # zero in Lean gives the same strict comparison against nonnegative maxima.
    passed = all(x > 0 for x in margins(k, m, rows))
    active = 3 <= k <= m
    answer = None
    if run:
        # Malformed fixtures deliberately violate exactly one validation rule.
        if any(len(p) > k for p in labels):
            answer = "height"
        elif any(x > m for p in labels for x in p):
            answer = "width"
        elif any(x < y for p in labels for x, y in zip(p, p[1:])):
            answer = "increase"
        elif sum(map(sum, labels)) != k*m:
            answer = "area"
        else:
            g = classify(k, m, labels)
            answer = (dict(degree=g.degree, levels=list(map(list, g.levels)))
                      if g.degree else "zero")
            if active and passed and g.degree > 1:
                require(g.symmetric, (k, m, labels, answer))
    return dict(terms=terms, reads=n*k*(k-1)//2, tests=n*k*k if active else 0,
                clear=passed, accepts=active and passed, reflect=3 <= m < k, answer=answer)


def main():
    parser = ArgumentParser()
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--emit", type=Path, help="write the input for the Lean adapter")
    action.add_argument("--compare", type=Path, help="check Lean's captured JSON output")
    args = parser.parse_args()
    jobs = list(batches())
    if args.emit:
        data = [dict(k=k, m=m, labels=labels, classify=run) for k, m, labels, run in jobs]
        args.emit.write_text(json.dumps(data), encoding="utf-8")
        return
    all_arms()
    census()
    targets = [expected(*job) for job in jobs]
    if args.compare:
        observed = json.loads(args.compare.read_text(encoding="utf-8-sig"))
        for i, (actual, target) in enumerate(zip(observed, targets, strict=True)):
            require(actual == target, ("Lean batch", i, jobs[i][:2], actual, target))
        print("Lean matched", len(targets), "batches including",
              sum(job[3] for job in jobs), "solver answers")


if __name__ == "__main__":
    main()

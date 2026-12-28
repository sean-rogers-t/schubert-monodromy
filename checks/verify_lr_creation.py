"""Independent tests of signed LR row creation. Python 3.8+, standard library.

Run with python -B checks/verify_lr_creation.py or add --guards for Lean source
on stdout. No project imports, file I/O, Lean invocation or network access.
The oracle counts classical LR tableaux and multiplies in input order.
The second implementation follows Create, including its arithmetic charge.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod


# Classical LR oracle. Its outer shapes are constructed from the top down
# with the prescribed area. No masks, interlacing, signs, sorting or duality.
@lru_cache(None)
def shapes(k, m, area):
    if not 0 <= area <= k * m:
        return ()
    if k == 0:
        return ((),)
    return tuple((a,) + rest for a in range((area + k - 1) // k, min(area, m) + 1)
                 for rest in shapes(k - 1, a, area - a))


def tableaux(x, y, z):
    """Fill z/x from right to left in successive rows, with content y."""
    if sum(x) + sum(y) != sum(z) or any(a > b for a, b in zip(x, z)):
        return 0
    cells = [(r, c) for r, end in enumerate(z) for c in reversed(range(x[r], end))]
    used = [0] * len(y)
    filled = {}

    def visit(j):
        if j == len(cells):
            assert tuple(used) == y
            return 1
        r, c = cells[j]
        lo = filled.get((r - 1, c), -1) + 1  # strictly increasing down columns
        hi = filled.get((r, c + 1), len(y) - 1)  # weakly increasing along rows
        count = 0
        for letter in range(lo, hi + 1):
            if used[letter] == y[letter]:
                continue
            if letter and used[letter] == used[letter - 1]:  # lattice prefix
                continue
            filled[r, c] = letter
            used[letter] += 1
            count += visit(j + 1)
            used[letter] -= 1
            del filled[r, c]
        return count

    return visit(0)


@lru_cache(None)
def extensions(m, x, y):
    return tuple((z, n) for z in shapes(len(x), m, sum(x) + sum(y))
                 if (n := tableaux(x, y, z)))


def classical_step(m, base, y):
    ans = Counter()
    for x, multiplicity in base.items():
        if multiplicity:
            for z, n in extensions(m, x, y):
                ans[z] += multiplicity * n
    return dict(ans)


def classical(k, m, labels):
    data = {(0,) * k: 1}
    for y in labels:
        data = classical_step(m, data, y)
    return data


# Signed evaluator. Its partitions are enumerated bottom row first.
def tail(y):
    return y[1:] + (0,) if y else ()


@lru_cache(None)
def choices(y):
    t = tail(y)
    out = []
    for mask in product(*(range(2) if a else range(1) for a in t)):
        v = tuple(a - b for a, b in zip(t, mask))
        if all(a >= b for a, b in zip(v, v[1:])):
            out.append(v)
    assert len(out) == len(set(out)) == prod(n + 1 for a, n in Counter(t).items() if a)
    assert len(out) <= 2 ** sum(a > 0 for a in t)
    return tuple(out)


def sign(y, v):
    return (-1) ** (sum(tail(y)) - sum(v))


@lru_cache(None)
def across(x, z):
    return (all(a <= b for a, b in zip(x, z)) and
            all(b <= a for a, b in zip(x, z[1:])))


@lru_cache(None)
def branch(h):
    return 1 if h <= 1 else 2 ** (h - 1) * (branch(h - 1) + 2)


class Box:
    def __init__(self, k, m):
        self.k, self.m = k, m
        self.parts = tuple(r[::-1] for r in combinations_with_replacement(range(m + 1), k))
        self.layers = defaultdict(list)
        for x in self.parts:
            self.layers[sum(x)].append(x)
        self.width = max(map(len, self.layers.values()))
        h = max(k - 1, 0)
        self.limit = branch(k) * comb(m + h, h) ** 2
        assert len(self.parts) == comb(k + m, k)
        assert self.width <= comb(m + h, h)
        assert branch(k) + 4 <= 5 * 2 ** comb(k, 2)
        assert self.limit <= 5 * 2 ** comb(k, 2) * (k + m + 1) ** (2 * h)

    def layer(self, b):
        return self.layers.get(b, ())

    @lru_cache(None)
    def charge(self, b, n, y):
        """Closed charge recurrence, checked against counts inside the loops."""
        if not n:
            return 0
        outputs = len(self.layer(b + sum(y)))
        if not any(y[1:]):
            return outputs * len(self.layer(b))
        return sum(self.charge(b, n - 1, v) + outputs * (1 + len(self.layer(b + sum(v))))
                   for v in choices(y))

    def create(self, b, base, n, y, factors=1):
        assert not any(y[n:])
        height = sum(a > 0 for a in y)
        magnitude = max(base.values(), default=0) * self.width ** height
        spent = 0

        def lift(source, data, z):
            nonlocal spent
            total = 0
            for x in source:
                spent += 1  # one interlacing test, including zero coefficients
                if across(x, z):
                    total += data.get(x, 0)
            return total

        outputs = self.layer(b + sum(y))
        if not n:
            data = base
        elif not any(y[1:]):
            data = {z: lift(self.layer(b), base, z) for z in outputs}
        else:
            children = []
            for v in choices(y):
                child, cost = self.create(b, base, n - 1, v, factors)
                spent += cost
                children.append((sign(y, v), self.layer(b + sum(v)), child))
            # ExchangeLRCreateSize counts sign-free magnitude bits. Every
            # submultiset sum is between -negative and positive.
            deletions = min(n - 1, self.k - 1)
            exponent = (self.k - 1) * (self.k * factors + 1)
            scan_limit = (self.k + self.m + 1) ** exponent
            bits = deletions + (self.k + self.m).bit_length() * exponent + 1
            data = {}
            for z in outputs:
                total = positive = negative = 0
                for s, source, child in children:
                    spent += 1  # one signed outer summand
                    value = lift(source, child, z)
                    assert value <= magnitude and value <= scan_limit
                    if s > 0:
                        positive += value
                    else:
                        negative += value
                    total += s * value
                peak = max(positive, negative)
                assert peak <= 2 ** (height - 1) * magnitude
                assert peak <= 2 ** deletions * scan_limit and peak.bit_length() <= bits
                assert total >= 0, (self.k, self.m, b, y, z, total)
                data[z] = total  # no intermediate clamping
        # Check every child too, before a parent sum can conceal a bad row.
        assert {z: c for z, c in data.items() if c} == classical_step(self.m, base, y), (b, y)
        assert all(sum(z) == b + sum(y) for z in data)
        assert max(data.values(), default=0) <= magnitude
        assert spent == self.charge(b, n, y) <= branch(height) * self.width ** 2 <= self.limit
        return data, spent

    def accumulate(self, labels):
        first = labels[0] if labels else (0,) * self.k
        b, data, spent = sum(first), {first: 1}, 0
        for factors, y in enumerate(labels[1:], 1):
            data, cost = self.create(b, data, self.k, y, factors)
            spent += cost
            b += sum(y)
        assert spent <= max(0, len(labels) - 1) * self.limit
        return data, spent

    def degree(self, order):
        if not order:
            return int(self.k * self.m == 0), 0
        rest, cost = self.accumulate(order[1:])
        dual = tuple(self.m - a for a in reversed(order[0]))
        assert cost <= max(0, len(order) - 2) * self.limit
        return rest.get(dual, 0), cost

    def check(self, labels):
        oracle = classical(self.k, self.m, labels)
        order = sorted(labels, key=lambda y: -sum(i * a for i, a in enumerate(y)))
        data, _ = self.accumulate(order)
        assert {z: c for z, c in data.items() if c} == oracle, (self.k, self.m, labels)
        degree, cost = self.degree(order)
        expected = oracle.get((self.m,) * self.k, 0)
        assert degree == expected, (self.k, self.m, labels, degree, expected)
        return oracle, expected, cost


# Local cancellation controls. Independent strip test by added columns.
def strip(x, d, z):
    if sum(x) + d != sum(z) or any(a > b for a, b in zip(x, z)):
        return False
    return len({c for a, b in zip(x, z) for c in range(a, b)}) == d


def cancellation(y, z):
    t = tail(y)
    active = {v for v in choices(y) if strip(v, sum(y) - sum(v), z)}
    assert active == {v for v in choices(y) if sum(y) == sum(z) and across(v, z)}
    # A third description. The interlacing intervals alone force the order.
    widths = [sum(lo <= v <= hi for v in (a - 1, a)) for a, lo, hi in zip(t, tail(z), z)]
    assert len(active) == (prod(widths) if sum(y) == sum(z) else 0)
    assert sum(sign(y, v) for v in active) == int(y == z), (y, z, active)
    if y == z:
        assert active == {t}
    elif active:
        # Choose a single pivot from y and z, then switch every active v.
        j = next(r for r, (a, b) in enumerate(zip(y, z)) if b < a)
        assert j > 0
        i = j - 1
        assert z[i] >= t[i] > max(z[j:])

        def switch(v):
            return v[:i] + (2 * t[i] - 1 - v[i],) + v[i + 1:]

        for v in active:
            w = switch(v)
            assert w in active and w != v and switch(w) == v
            assert sign(y, v) + sign(y, w) == 0
    return len(active)


def check_switch(k, m, x, v):
    """Compare adding a strip before and after the tableau product."""
    base = classical_step(m, {x: 1}, v)
    for d in range(m + 2):  # includes d = 0 and d = m+1
        left = Counter()
        for u, mult in base.items():
            for z in shapes(k, m, sum(u) + d):
                if strip(u, d, z):
                    left[z] += mult
        middle = {w: 1 for w in shapes(k, m, sum(v) + d) if strip(v, d, w)}
        right = classical_step(m, middle, x)
        assert dict(left) == right, (k, m, x, v, d)
        if d > m:
            assert not middle and not left


def exhaustive():
    stats = Counter()
    boxes = [(0, 0), (0, 7), (5, 0), (1, 6), (2, 5), (3, 3), (3, 4),
             (4, 3), (5, 2), (6, 2), (7, 1)]
    for k, m in boxes:
        box = Box(k, m)
        for b in range(k * m + 1):
            assert set(box.layer(b)) == set(shapes(k, m, b))
        for y in box.parts:
            t = tail(y)
            assert set(choices(y)) == {v for v in box.parts
                                       if all(a - c in (0, 1) for a, c in zip(t, v))}
            stats['overwide choices'] += sum(sum(y) - sum(v) > m for v in choices(y))
            for z in box.parts:
                if across(y, z):
                    assert 0 <= sum(z) - sum(y) <= m
                count = cancellation(y, z)
                stats['involution pairs'] += (count // 2 if y != z else 0)
                stats['off-diagonal cancellations'] += int(y != z and count > 0)
                stats['local signed identities'] += 1
                check_switch(k, m, z, y)
                stats['strip switches'] += m + 2
                oracle, _, _ = box.check((z, y))
                if sum(i * (a - b) for i, (a, b) in enumerate(zip(y, z))) > 0:
                    # Arrange would put y first. Force it down the recursive path as well.
                    raw, _ = box.create(sum(z), {z: 1}, k, y)
                    assert {u: c for u, c in raw.items() if c} == oracle
                stats['ordered binary products'] += 1
                stats['binary coefficients'] += len(box.parts)
        stats['rectangles'] += 1
    for k, m in [(2, 3), (3, 2), (3, 3), (4, 2)]:
        box = Box(k, m)
        for labels in product(box.parts, repeat=3):
            box.check(labels)
            stats['ordered triples'] += 1
    return stats


def sharp_family():
    """Three positive labels with a single grade-to-grade scan of quadratic cost."""
    for k in (2, 3, 4):
        for r in (2, 4, 6):
            box = Box(k, 2 * r)
            order = [(r,) * k, (r,) * (k - 1) + (r - 1,), (1,) + (0,) * (k - 1)]
            a, b = (len(box.layer(k * r - e)) for e in (0, 1))
            lower = (2 * ((r - 1) // (k - 1)) + 1) ** (k - 1)
            assert min(a, b) * factorial(k) >= lower
            assert box.degree(order) == (1, a * b)


# Short rows here are padded at the right. None requests the full rectangle.
CASES = [
    (0, 7, [], ()), (0, 7, [()] * 3, ()), (4, 0, [()] * 3, ()),
    (1, 7, [(3,), (4,)], None), (3, 4, [], ()), (3, 4, [(2, 1)], (2, 1)),
    (3, 4, [(), (2, 1), ()], (2, 1)), (2, 3, [(3, 3)], None),
    (2, 3, [(1, 1)] * 3, None),
    (3, 3, [(2, 2), (2, 2), (1,)], None), (3, 3, [(3, 2, 1)] * 3, None),
    (3, 3, [(2, 1)] * 3, None), (3, 4, [(2, 1)] * 2, (3, 2, 1)),
    (3, 4, [(2, 1)] * 2, (3, 2)), (3, 4, [(2, 1)] * 4, None),
    (3, 6, [(1,), (3, 3, 2), (3, 3, 3)], None),
    (4, 4, [(3, 2, 1)] * 2, (4, 4, 3, 1)), (4, 4, [(2, 1, 1)] * 4, None),
    (4, 6, [(3, 2, 1)] * 2, (5, 4, 2, 1)),
    (5, 5, [(2, 2, 1)] * 5, None), (5, 5, [(2, 1, 1, 1)] * 5, None),
    (8, 2, [(1,) * 4] * 4, None), (8, 3, [(1,) * 8] * 3, None),
    (9, 2, [(1,) * h for h in (7, 5, 3, 3)], None),
    (12, 1, [(1,) * 4] * 3, None),
]
SIGNS = [
    (7, (), ()),
    (2, (1, 1), (2, 1)), (2, (1, 1), (0, 0)), (2, (1, 1), (2, 0)),
    (3, (3, 2, 1), (3, 2, 1)), (3, (3, 2, 1), (3, 3, 0)),
    (4, (3, 3, 3, 0), (4, 3, 2, 0)), (7, (4, 3, 2, 1), (7, 2, 1, 0)),
    (6, (3, 3, 2, 2, 1, 1), (6, 2, 2, 1, 1, 0)),
]


def fixtures():
    for k, m, xs, target in CASES:
        def pad(x):
            assert len(x) <= k and all(0 <= a <= m for a in x)
            assert tuple(sorted(x, reverse=True)) == x
            return x + (0,) * (k - len(x))
        labels = list(map(pad, xs))
        z = (m,) * k if target is None else pad(target)
        data, d, cost = Box(k, m).check(labels)
        yield k, m, list(map(list, labels)), list(z), data.get(z, 0), d, cost


def guards(rows):
    print("""import ThreeGlobal.ExchangeLRCreateCostRun

namespace LRCreationGuards
open ThreePlane.Compute.LR.Product

private def checkProduct (k m : Nat) (xs : List (List Nat)) (z : List Nat)
    (c d cost : Nat) : Bool :=
  let ps := parts k m
  let lookup := fun a : List Nat => ps.find? fun p => key p == a
  match xs.mapM lookup, lookup z with
  | some l, some out =>
    Create.coefficient l out == c && Create.degree l == d &&
      Create.degreeWithCost l == (d,cost) && Create.degreeCharge (index k m) l == cost
  | _, _ => false

private def checkSigns (k m : Nat) (ys zs : List Nat) (n pos neg : Nat) : Bool :=
  let ps := parts k m
  let lookup := fun a : List Nat => ps.find? fun p => key p == a
  match lookup ys, lookup zs with
  | some y, some z =>
    let vs := Create.choices y
    vs.card == n && (vs.filter fun v => Create.term y z v = 1).card == pos &&
      (vs.filter fun v => Create.term y z v = -1).card == neg
  | _, _ => false
""")
    for values in rows:
        print("#guard checkProduct", *values)
    for m, y, z in SIGNS:
        n = cancellation(y, z)
        print("#guard checkSigns", len(y), m, list(y), list(z), len(choices(y)),
              (n + 1) // 2, n // 2)
    print("\nend LRCreationGuards")
    print('run_cmd Lean.logInfo "Matched LR creation controls"')


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--guards", action="store_true", help="emit self-contained Lean controls")
    args = parser.parse_args()
    stats = exhaustive()
    sharp_family()
    rows = list(fixtures())
    for m, y, z in SIGNS:
        assert max(y + z, default=0) <= m
        cancellation(y, z)
    y = (1, 1)
    # Omitting the grade invents both positive and negative off-grade terms.
    assert [sum(sign(y, v) for v in choices(y) if across(v, z))
            for z in [(2, 1), (0, 0)]] == [1, -1]
    # In two variables s_(2,1) = det * s_(1). Exercise signed sums above 64 bits.
    n = 37
    _, d, cost = Box(2, 3 * n).check([(2, 1)] * (2 * n))
    assert d == comb(2 * n, n) // (n + 1) > 2 ** 64
    if args.guards:
        guards(rows)
    else:
        for name, value in stats.items():
            print(value, name)
        print(len(rows), "fixture products and", len(SIGNS), "local sign controls")
        print("Catalan", n, "=", d, "with degree charge", cost)
        print("All comparisons passed. Use --guards to print Lean tests.")


if __name__ == "__main__":
    main()

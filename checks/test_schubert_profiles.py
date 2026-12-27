"""Run with python -m unittest checks.test_schubert_profiles or directly."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, factorial, prod
import subprocess
import sys
import unittest

if __package__:
    from . import schubert_profiles as sp
else:
    import schubert_profiles as sp


def _weights(shape):
    """Monomials of a Schur polynomial by branching to one fewer variable."""
    if not shape:
        return {(): 1}
    counts = Counter()
    for smaller in product(*(range(y, x + 1) for x, y in zip(shape, shape[1:]))):
        power = sum(shape) - sum(smaller)
        for powers, multiplicity in _weights(smaller).items():
            counts[powers + (power,)] += multiplicity
    return counts


class Products(unittest.TestCase):
    def test_three_by_three_alternants(self):
        # Independently multiply the numerator alternant for lambda by s_mu.
        # Each in-box dominant monomial with the staircase shift extracts a
        # single Schur coefficient. Test all 400 ordered pairs, including 0.
        shapes = {p[::-1] for p in combinations_with_replacement(range(4), 3)}
        weights = {p: _weights(p) for p in shapes}
        for left, right in product(shapes, repeat=2):
            shifted = tuple(x + 2 - i for i, x in enumerate(left))
            coefficients = Counter()
            for perm in permutations(shifted):
                sign = (-1) ** sum(x < y for x, y in combinations(perm, 2))
                for powers, count in weights[right].items():
                    term = tuple(perm[i] + powers[i] - 2 + i for i in range(3))
                    if term in shapes:
                        coefficients[term] += sign * count
            expected = {p: n for p, n in coefficients.items() if n}
            self.assertEqual(sp.lr_product(3, 3, [left, right]), expected, (left, right))

    def test_non_top_products(self):
        self.assertEqual(sp.lr_product(3, 2, []), {(0, 0, 0): 1})
        self.assertEqual(sp.lr_product(3, 3, [(2, 1)] * 2),
                         {(3, 3, 0): 1, (3, 2, 1): 2, (2, 2, 2): 1})
        self.assertEqual(sp.lr_product(3, 3, [(3,), (1, 1, 1)]), {})
        self.assertEqual(sp.lr_product(1, 2, [(1,), (2,)]), {})

    def test_hyperplanes(self):
        # Rectangle hook lengths, including a degree larger than 2**63.
        for k, m in [(2, 2), (3, 3), (4, 2), (6, 7)]:
            hooks = prod(i + j + 1 for i in range(k) for j in range(m))
            d = factorial(k * m) // hooks
            t = max(0, k - m)
            indices = tuple(range(k - t + 1, k + 1))
            self.assertEqual(sp.solve(k, m, [(1,)] * (k * m)),
                             (d, ((t, (indices,) * (k * m)),)))


class Profiles(unittest.TestCase):
    def test_quotient_bounds(self):
        self.assertEqual(sp._quotient((4, 4, 2, 1), (1, 2, 4)), (3, 3, 1))
        # Include every repeated, redundant or impossible threshold tuple
        # for u-planes in dimensions up to five. Test actual pivot positions.
        for m in range(1, 6):
            for u in range(1, m + 1):
                for bounds in combinations_with_replacement(range(m + 1), u):
                    part = tuple(m - x for x in bounds)
                    beta = sp._quotient(part, tuple(range(1, u + 1)))
                    normalized = tuple(m - u + i - x for i, x in enumerate(beta, 1))
                    possible = False
                    for pivots in combinations(range(1, m + 1), u):
                        meets = all(x <= y for x, y in zip(pivots, bounds))
                        self.assertEqual(meets, all(x <= y for x, y in zip(pivots, normalized)))
                        possible |= meets
                    self.assertEqual(possible, beta[0] <= m - u)

    def test_four_rectangles(self):
        # Solutions are a-subsets of b eigenlines. Distinct subsets can
        # share r = max(0, 2a-b), ..., a-1 lines. Their planes meet in 2r.
        for a, b in [(2, 3), (2, 4), (2, 5), (3, 5), (3, 6)]:
            expected = []
            for r in range(max(0, 2 * a - b), a):
                indices = tuple(range(a - r + 1, a + 1)) + tuple(range(2 * a - r + 1, 2 * a + 1))
                expected.append((2 * r, (indices,) * 4))
            parts = [(b - a,) * a] * 4
            self.assertEqual(sp.solve(2 * a, 2 * (b - a), parts), (comb(b, a), tuple(expected)))

    def test_labeled_flags(self):
        parts = [(3, 1), (2, 2), (2, 1, 1), (2, 2, 0, 0)]
        expected = ((0, ((),) * 4), (2, ((1, 4), (2, 4), (3, 4), (2, 4))))
        self.assertEqual(sp.solve(4, 4, iter(parts)), (4, expected))
        self.assertEqual(sp.profiles(4, 4, parts[::-1]),
                         tuple((t, indices[::-1]) for t, indices in expected))

    def test_trivial_flags(self):
        parts = [(), (1,), (1, 0), (2,), (1,), (0,), (1,)]
        self.assertEqual(sp.degree(3, 2, parts), 2)
        self.assertEqual(sp.profiles(3, 2, parts), ((1, ((3,), (3,), (3,), (1,), (3,), (3,), (3,))),))

    def test_small_degrees(self):
        self.assertEqual(sp.solve(2, 2, [(2,), (1, 1)]), (0, ()))
        self.assertEqual(sp.solve(2, 3, [(2, 1)] * 2), (1, ()))
        self.assertEqual(sp.solve(0, 0, []), (1, ()))
        self.assertEqual(sp.solve(0, 3, [(), ()]), (1, ()))
        self.assertEqual(sp.solve(3, 0, [(0,), (0, 0)]), (1, ()))

    def test_invalid(self):
        for k, m in [(-1, 0), (1, -2), (True, 2), (2, 1.5)]:
            with self.assertRaises(ValueError):
                sp.solve(k, m, [])
        for parts in [None, "", [""], [(1, 2)], [(1, -1)], [(3,)],
                      [(1, 1, 1)], [(True,)], [(1.0,)], [1, 2], {(1,), (2,)}]:
            with self.assertRaises(ValueError):
                sp.lr_product(2, 2, parts)
        for parts in [[], [(1,)], [(2, 2), (1,)]]:
            with self.assertRaises(ValueError):
                sp.solve(2, 2, parts)

    def test_cli(self):
        cmd = [sys.executable, sp.__file__, "3", "2", "2", "1,0", "1", "1", "1"]
        data = json.loads(subprocess.check_output(cmd))
        self.assertEqual(data, {"degree": 2, "profiles": [[1, [[1], [3], [3], [3], [3]]]]})
        invalid = subprocess.run(cmd[:-1], capture_output=True, text=True)
        self.assertEqual(invalid.returncode, 2)
        self.assertIn("total area", invalid.stderr)


if __name__ == "__main__":
    unittest.main()

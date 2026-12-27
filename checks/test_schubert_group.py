"""Regression tests of the LR-only group calculation. Python 3.11+."""

import unittest
from math import comb, factorial

from checks import schubert_group as sg
from checks import schubert_profiles as sp


def build(levels):
    """Add the four conditions in Wreath §1, from inner to outer."""
    k = m = 0
    parts = []
    degree = order = 1
    for n, j in levels:
        width = n - j
        parts.extend([(width + m,) * j] * 2)
        parts.extend([(width,) * (j + k)] * 2)
        k += 2 * j
        m += 2 * width
        order = order ** comb(n, j) * factorial(n)
        degree *= comb(n, j)
    return (k, m, parts), degree, order


def dual(problem):
    k, m, parts = problem
    return m, k, [tuple(sum(x >= j for x in p) for j in range(1, m + 1)) for p in parts]


class GroupTests(unittest.TestCase):
    def test_boundary(self):
        self.assertEqual(sg.classify(0, 5, []), sg.Group(1, ()))
        self.assertEqual(sg.classify(4, 0, [[]]), sg.Group(1, ()))
        self.assertEqual(sg.classify(3, 3, [[3, 3, 3]]).order, 1)
        empty = sg.classify(2, 2, [(2,), (1, 1)])
        self.assertEqual(empty.degree, 0)
        self.assertIsNone(empty.order)
        self.assertIsNone(empty.symmetric)
        self.assertRaises(ValueError, sg.classify, 2, 2, [(1,)])
        self.assertRaises(ValueError, sg.classify, 2, 2, [(2,), (0, 2)])

    def test_simple(self):
        result = sg.classify(3, 3, [(1,)] * 9)
        self.assertEqual(result.levels, ((42, 1),))
        self.assertTrue(result.symmetric)

    def test_same_central_data(self):
        # Same degree and same unlabelled set of pair dimensions.
        cases = [
            ([(3, 3, 1, 1)] + [(2, 2)] * 3, ((4, 2),), 24),
            ([(4, 2), (4, 1), (2, 1, 1), (2, 1, 1), (1,)], ((3, 1), (2, 1)), 72),
            ([(4, 1), (3, 1), (2, 1, 1), (2, 1, 1), (1, 1, 1)], ((2, 1), (3, 1)), 48),
        ]
        for parts, levels, order in cases:
            with self.subTest(levels=levels):
                self.assertEqual([t for t, _ in sp.profiles(4, 5, parts)], [0, 2])
                answer = sg.classify(4, 5, parts)
                self.assertEqual(answer, sg.Group(6, levels))
                self.assertEqual(answer.order, order)
                self.assertEqual(sg.classify(*dual((4, 5, parts))), answer)
                self.assertFalse(answer.symmetric)
                self.assertEqual(sg.from_valencies(answer.valencies), answer)

    def test_decoder(self):
        self.assertEqual(sg.from_valencies([4, 1]), sg.Group(6, ((4, 2),)))
        self.assertEqual(sg.from_valencies([1, 4]), sg.Group(6, ((2, 1), (3, 1))))
        self.assertEqual(sg.from_valencies([]), sg.Group(1, ()))
        for data in ([0], [-1], [True], [1, 1], [4, 2], [4, 1, 3], {1, 2}):
            self.assertRaises(ValueError, sg.from_valencies, data)
        for n in range(2, 18):
            for j in range(1, n // 2 + 1):
                levels = ((n, j), (4, 2), (2, 1), (n, j))
                group = sg.Group(12 * comb(n, j) ** 2, levels)
                self.assertEqual(sg.from_valencies(group.valencies), group)

    def test_compressed_complement_can_decrease(self):
        parts = [(4, 2), (4, 1), (2, 1, 1), (1, 1, 1), (1,), (1,)]
        expected = sg.Group(6, ((3, 1), (2, 1)))
        self.assertEqual(sg.classify(4, 5, parts), expected)
        self.assertEqual(sg.classify(4, 5, [(), *reversed(parts)]), expected)

    def test_full_wreath_and_replacement(self):
        for levels in [
            ((4, 2),),
            ((5, 2),),
            ((6, 3),),
            ((2, 1), (3, 1)),
            ((3, 1), (2, 1)),
            ((4, 2), (2, 1)),
            ((2, 1), (4, 2)),
            ((2, 1), (2, 1), (2, 1)),
        ]:
            problem, degree, order = build(levels)
            with self.subTest(levels=levels):
                result = sg.classify(*problem)
                self.assertEqual(result, sg.Group(degree, levels))
                self.assertEqual(result.order, order)
                self.assertEqual(result, sg.classify(*dual(problem)))

    def test_composition_obstruction(self):
        parts = [(4,)] * 3 + [(1,) * 4, (1,) * 3] + [(2,), (1,)] * 2
        self.assertEqual(sg.classify(5, 5, parts), sg.Group(6, ((2, 1), (3, 1))))


if __name__ == "__main__":
    unittest.main()

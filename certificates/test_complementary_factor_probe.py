from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
import unittest

from complementary_factor_probe import probe, weight, endpoint_lower_bounds
from rough_cross_cost import cells, DOMAIN, area, bounds
from semiprime_short_block import ratio_ceiling, short_block_credit


def expanded_far(a):
    indices = tuple(range(len(a)))
    terms = []
    for n in range(1, len(a)+1):
        for subset in combinations(indices, n):
            ramp = 1-2*sum(a[i] for i in subset)
            if ramp > 0:
                terms.append((set(subset), (-1)**n*ramp))
    return 10*sum((x*y for left, x in terms for right, y in terms
                   if sum(a[i] for i in left | right) > Q(13, 20)), Q(0))


class ComplementaryFactorTests(unittest.TestCase):
    def test_all_rough_shapes(self):
        for n in range(1, 5):
            for parts in combinations_with_replacement(range(8, 41), n):
                if sum(parts) != 40:
                    continue
                a = tuple(Q(t, 40) for t in parts)
                value, far = probe(a), expanded_far(a)
                change = value-probe(a, Q(1, 2))
                promoted = sum((weight(1-x-y) for x, y in combinations(a, 2)
                                if Q(1, 2) <= x+y < Q(11, 20)), Q(0))
                if n == 1:
                    self.assertEqual((value, far), (0, 0))
                    self.assertEqual(change, 0)
                elif n == 2:
                    self.assertEqual(value, weight(a[0]) if a[0] <= Q(9, 20) else 0)
                    self.assertEqual(far, 0)
                    self.assertEqual(change, -sum(weight(x) for x in a
                                                  if Q(9, 20) < x <= Q(1, 2)))
                elif n == 3:
                    self.assertEqual(value, 1)
                    self.assertEqual(change, 0)
                    cross = 0
                    if a[2] < Q(1, 2):
                        cross = sum(20*(1-2*a[i])*(1-2*a[j])
                                    for i, j in combinations(range(3), 2)
                                    if a[i]+a[j] > Q(13, 20))
                    self.assertEqual(far, cross)
                else:
                    self.assertTrue(0 <= value <= 5)
                    self.assertLessEqual(far, 0)
                    self.assertEqual(change, promoted)
                    # On the real squarefree carrier no complementary pair ties.
                    if all(x+y != Q(1, 2) for x, y in combinations(a, 2)):
                        self.assertLessEqual(promoted, Q(9, 4))

    def test_partition_covers_domain_once(self):
        self.assertEqual(sum(area(tri) for tri in cells()), area(DOMAIN))
        # The independent triple-volume certificate lies inside the full enclosure.
        from even_endpoint_packing import triple_volume_upper
        fine = bounds(3)
        upper = triple_volume_upper()
        self.assertLess(sum(row[0][0] for row in fine.values()), upper-Q(1, 2**32))
        self.assertGreater(sum(row[0][1] for row in fine.values()), upper)

    def test_model_and_whole_target(self):
        odd, even = endpoint_lower_bounds()
        self.assertGreater(odd, Q(15735, 100000))
        self.assertGreater(even, Q(67, 10000))
        updated = ratio_ceiling(short_block_credit())
        self.assertLess(updated, Q(62662, 100000))
        self.assertGreater(ratio_ceiling(0)-updated, Q(5, 100000))


if __name__ == "__main__":
    unittest.main()

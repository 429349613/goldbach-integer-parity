import unittest
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement

from even_endpoint_packing import packing_mass


def divisor_square(exponents, short_lcm):
    """Expand the two divisor sums independently, retaining their prime labels."""
    factors = range(len(exponents))
    terms = []
    for size in range(1, len(exponents) + 1):
        for subset in combinations(factors, size):
            weight = 1 - 2*sum(exponents[i] for i in subset)
            if weight > 0:
                terms.append((set(subset), (-1)**size * weight))
    return sum((left*right for a, left in terms for b, right in terms
                if not short_lcm or 2*sum(exponents[i] for i in a | b) < 1), Q(0))


class EndpointTests(unittest.TestCase):
    def test_packing_rejects_wrong_geometry(self):
        with self.assertRaisesRegex(ValueError, "centers"):
            packing_mass(47, Q(1, 2), [(0, 10, 11, 1)])
        with self.assertRaisesRegex(ValueError, "region"):
            packing_mass(47, Q(13, 25), [(0, 10, 12, 1)])

    def test_bin_used_twice(self):
        # One use fits; two uses put 0.1 in bin 8, beyond its capacity.
        with self.assertRaisesRegex(ValueError, "capacity"):
            packing_mass(47, Q(1, 2), [(6, 8, 8, 50000)])

    def test_true_divisor_expansion_on_rational_shapes(self):
        denominator = 60
        for count in range(1, 5):
            for parts in combinations_with_replacement(range(12, denominator+1), count):
                if sum(parts) != denominator:
                    continue
                a = tuple(Q(x, denominator) for x in parts)
                full = divisor_square(a, False)
                if count == 1:
                    self.assertEqual(full, 0)
                elif count == 2:
                    self.assertEqual(full, (1-2*a[0])**2)
                elif count == 3:
                    self.assertEqual(full, 1)
                    if max(a) < Q(1, 2):
                        removed = 10*(full-divisor_square(a, True))
                        self.assertEqual(removed, 10*(1-sum((1-2*x)**2 for x in a)))
                        self.assertGreaterEqual(removed, Q(24, 5))
                        self.assertLessEqual(removed, Q(20, 3))
                else:
                    self.assertLessEqual(full, 4)


if __name__ == "__main__":
    unittest.main()

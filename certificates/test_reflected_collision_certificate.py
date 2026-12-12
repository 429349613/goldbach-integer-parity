import math
import unittest
from fractions import Fraction as Q

from prime_partner_degrees import count
from reflected_collision_certificate import actual_collisions, reference_integrals, supply_constants
from complementary_factor_probe import triple_strip_mass


class ReflectedCollisions(unittest.TestCase):
    def test_integrals_and_sufficient_upper_bound(self):
        j0, j1, c0, c1 = reference_integrals()
        self.assertTrue(0 < j0 <= j1)
        self.assertTrue(Q(1314, 10000) < c0 <= c1 < Q(1316, 10000))
        self.assertLess(Q(1628, 10000)*j1, (Q(585, 10000)*Q(148035, 100000))**2)
        ib_low, ib_high = triple_strip_mass(2048)
        remaining = Q(585, 10000)*Q(148035, 100000)-ib_high
        self.assertGreater(remaining, Q(2006, 100000))
        self.assertGreater(remaining**2/j1, Q(873, 100000))
        self.assertGreater(Q(40, 3)*ib_low, Q(88, 100))

    def test_gcd_identity_including_inherited_and_higher_powers(self):
        for n in (82, 91, 122, 252, 510):
            for k in range(1, 13):
                g = math.gcd(n-1, k)
                for a in range(1, 8):
                    for b in range(a+1, 9):
                        left, right = n-1-k*a, n-1-k*b
                        self.assertEqual(math.gcd(left, right), g*math.gcd(left//g, b-a))

    def test_true_prime_sample_and_raw_square(self):
        self.assertEqual(actual_collisions(2**20), (1671, 107, 13))
        data = {}
        count(2**20, diagnostics=data)
        self.assertLess(data["off_diagonal_upper"], Q(12, 100))
        self.assertLess(data["off_diagonal_upper"], data["raw_upper"])
        self.assertTrue(Q(45, 1000) < data["high_column_pairs_lower"]
                        <= data["high_column_pairs_upper"] < Q(46, 1000))

    def test_composite_supply_gap(self):
        low, high = supply_constants()
        self.assertGreater(low, 3*high)
        self.assertGreater(low-high, 10)

    def test_two_reflection_local_factor_on_actual_allowed_classes(self):
        for ell in (3, 5, 7, 11):
            def factor(a, b):
                units = range(1, ell)
                allowed = sum((1-k*a) % ell != 0 and (1-k*b) % ell != 0 for k in units)
                return Q(allowed*(ell-1), (ell-2)**2)
            # k=1, N=1 mod ell: 1 is the forbidden short-prime class.
            counts = {a: a**2 for a in range(2, ell)}
            mass = sum(counts.values())
            quadratic = sum(u*v*factor(a, b) for a, u in counts.items()
                            for b, v in counts.items())
            variance = sum((u-Q(mass, ell-2))**2 for u in counts.values())
            self.assertEqual(quadratic, (1+Q(1, (ell-2)**3))*mass**2
                             + Q(ell-1, (ell-2)**2)*variance)
            marginal = sum(factor(a, b) for a in range(1, ell) for b in range(1, ell))
            self.assertEqual(marginal, (ell-1)**2)

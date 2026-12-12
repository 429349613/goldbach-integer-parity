import unittest
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

from half_log_reflection import budgets, finite_upper, half_product, shape_product
from marked_sieve_bounds import log_bounds


class HalfLogReflection(unittest.TestCase):
    def test_all_odd_shapes_cancel_at_the_midpoint(self):
        primes = (3,5,7,11,13,17,19,23,53)
        for j in (3,5,7,9):
            for fs in combinations(primes,j):
                self.assertEqual(half_product(prod(fs),fs), 1)

    def test_four_factor_debt_including_unbalanced_integers(self):
        for fs in combinations((3,5,7,11,13,17,29,109,5003),4):
            self.assertEqual(half_product(prod(fs),fs),shape_product(fs))

    def test_local_product_after_presieving(self):
        for n in (2,30,42,330):
            ps = (3,5,7,11,13,17)
            removed = [p for p in ps if n%p]
            old = prod(F(p,p-1) if p not in removed else
                       1-F(1,(p-1)**2) for p in ps)
            density = prod(1-F(1,p-1) for p in removed)
            new = prod(F(p,p-1) for p in ps)
            self.assertEqual(density*new,old)

    def test_costs_retain_strict_slack(self):
        target,blind,credit,corrected = budgets()
        self.assertLess(corrected,target)
        self.assertLess(target,blind)
        self.assertLess(credit,F(212,100000))

    def test_old_screen_witness_passes_corrected_majorant(self):
        mass, lo, hi = finite_upper(159842)
        self.assertEqual(mass,1483)
        self.assertLess(F(420081033,10**10)*mass,lo)
        self.assertLess(hi,F(420081036,10**10)*mass)

    def test_marked_divisor_pairing_at_an_integer_cutoff(self):
        fs = (3,5,7,11,17)
        mark = 7
        for cutoff in (10,21,35,54,175,300):
            full = short = fringe = F(1)
            for count in range(len(fs)+1):
                sign = (-1)**count
                for subset in combinations(fs,count):
                    d = prod(subset)
                    if d <= cutoff:
                        full *= F(cutoff,d)**sign
                        if mark not in subset:
                            if d*mark <= cutoff:
                                short *= F(mark)**sign
                            else:
                                fringe *= F(cutoff,d)**sign
            self.assertEqual(full,short*fringe)

    def test_tagged_cofactor_counts_a_true_three_factor_reflection(self):
        r, s, q = 17, 23, 157
        mark, u, v = 11, 47, 113
        source, reflected = r*s*q, mark*u*v
        even = source + reflected
        self.assertLess(even, 3*source)
        self.assertLess(3*source, 2*even)
        self.assertGreater(r**5, even)
        self.assertLess(q*q, source)
        self.assertGreater(q**20, source**9)
        self.assertEqual(gcd(r*s, even), 1)
        self.assertLess(mark**4, even)
        self.assertGreater(mark**5, even)
        self.assertEqual(half_product(reflected, (mark, u, v)), 1)
        cofactor_cutoff = F(isqrt(reflected), mark)
        self.assertLess(1, cofactor_cutoff)
        self.assertLess(cofactor_cutoff, u)  # Only the unit divisor is read.

    def test_average_contribution_from_non_semiprime_marks(self):
        rest_lo, rest_hi = log_bounds(F(9, 8), 24)
        all_lo, all_hi = log_bounds(F(6, 5), 24)
        self.assertGreater(rest_lo/all_hi, F(645, 1000))
        self.assertLess(rest_hi/all_lo, F(647, 1000))


if __name__ == "__main__":
    unittest.main()

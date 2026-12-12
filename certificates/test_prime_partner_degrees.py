import itertools
import unittest
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt, prod

from complementary_factor_probe import triple_strip_mass
from marked_sieve_bounds import log_bounds
from prime_partner_degrees import count, exposure_bounds, extreme_sums
from short_block_partner_counts import enclose, measure


class IndependentDegrees(unittest.TestCase):
    def test_all_intersections_for_a_single_screened_cell(self):
        for size in range(7):
            positions = range(size)
            for num_hits in range(size+1):
                true = set(range(num_hits))
                for num_semi in range(size+1):
                    overlaps = [len(true.intersection(s))
                                for s in itertools.combinations(positions, num_semi)]
                    marginals = [Counter({0: n}) for n in (num_hits, size, num_semi)]
                    self.assertEqual(enclose(*marginals), (min(overlaps), max(overlaps)))
                    shared = int(num_hits > 0 and num_semi > 0)
                    self.assertTrue(all(abs(shared-v) <= size*(size-1) for v in overlaps))

    def test_frozen_pairs_by_factoring_the_reflected_integer(self):
        def factors(m):
            result = []
            for d in range(2, isqrt(m)+1):
                while m % d == 0:
                    result.append(d)
                    m //= d
            if m > 1:
                result.append(m)
            return result
        for n in (110, 3126, 8192, 20002):
            expected = 0
            for p in range(n//3+1, (2*n-1)//3+1):
                if len(factors(p)) != 1:
                    continue
                m = n-p
                fs = factors(m)
                if len(fs) == 3 and fs[0]**5 > n:
                    expected += len({q for q in fs if q**20 > m**9 and q*q < m})
            _, _, _, _, lower, actual, upper, _, _ = measure(n)
            self.assertEqual(actual, expected)
            self.assertLessEqual(lower, actual)
            self.assertLessEqual(actual, upper)

    def test_every_reassignment_including_ties(self):
        rows = [(2, 3), (0, 0), (1, 5), (1, 5), (4, 4), (0, 1)]
        for tags in itertools.product((0, 1), repeat=len(rows)):
            pairs = sum(h*x for x, (h, opportunities) in zip(tags, rows))
            size = sum(tags)
            exposure = sum(t*x for x, (h, t) in zip(tags, rows))
            for lo, hi in (exposure_bounds(rows, exposure),
                           extreme_sums([h for h, t in rows], size)):
                self.assertTrue(lo <= pairs <= hi)

    def test_prior_rectangle_without_truth_labels(self):
        m, _, _, old, independent, actual = count(18012930)
        self.assertIsNone(actual)
        self.assertEqual((m, old, independent), (238012, (2106, 11939), (5835, 8137)))
        self.assertLess(Q(3*independent[1], 4*m), Q(2565, 100000))

    def test_energy_sufficient_constant(self):
        # Upper Riemann enclosure: log(5x-1) increases, 1/x decreases.
        steps = 256
        dx = Q(1, 20*steps)
        j_upper = sum(dx*log_bounds(5*(x+dx)-1, 14)[1]/x
                      for x in [Q(1, 2)+i*dx for i in range(steps)])
        _, i_upper = triple_strip_mass(2048)
        slack = Q(585, 10000)*Q(148035, 100000)-Q(2, 3)*i_upper
        self.assertGreater(slack, 0)
        self.assertLess(Q(38, 1000)*j_upper, slack**2)

    def test_local_centers_include_primes_of_target_outside_wheel(self):
        wheel = (2, 3, 5)
        for n in (2*7*11, 2*3*7, 2*3*5):
            primes = tuple(p for p in (2, 3, 5, 7, 11) if n % p == 0 or p in wheel)
            period = prod(primes)
            v = prod(Q(p, p-1) for p in primes)
            allowed = sum(gcd(k*(n-13*k), period) == 1 for k in range(period))
            delta = prod(1-Q(1, p-1) for p in wheel if n % p)
            self.assertEqual(v*v*Q(allowed, period), v*delta)


if __name__ == "__main__":
    unittest.main()

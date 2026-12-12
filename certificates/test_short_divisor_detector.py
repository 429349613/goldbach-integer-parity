from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt, log, prod
from pathlib import Path
import unittest

from rough_weight_search import DEGREES, dot
from short_divisor_detector import even_semiprime_interval, verify
from six_layer_upper import AFFINE_SCALE, affine_term, high_even_upper, positive_mass


DATA = json.loads(Path(__file__).with_name("short_divisor_detector_certificate.json").read_text())
WEIGHTS = tuple(map(Q,DATA["weights"]))
SIEVE = (3-7*WEIGHTS[0], *(-7*w for w in WEIGHTS[1:]))


class PositiveDetector(unittest.TestCase):
    def test_full_certificate(self):
        result = verify(DATA)
        self.assertEqual(result["triangle_leaves"],25)
        six = result["six_layer"]
        self.assertEqual(six["ordered_cells"],16804)
        self.assertGreater(Q(six["mass_lower"]),Q("0.08234"))
        self.assertLess(Q(six["mass_upper"]),Q("0.14753"))
        self.assertGreater(Q(result["budget_left_for_layers_8_and_10_at_least"]),Q("0.001404"))

    def test_broken_proposals(self):
        for field in ("prime", "triangle", "dual"):
            broken = deepcopy(DATA)
            if field == "prime":
                broken["weights"][0] = "1"
            elif field == "triangle":
                broken["weights"] = ["0"]*4
            else:
                broken["dual_lower_bounds"]["7"][0]["mass"] = "0"
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(broken,with_layers=False)

    def test_affine_term_across_a_kink(self):
        # Reconstruct individual affine enclosures and compare exact rational samples.
        for r,k,s in ((3,3,29),(4,4,27),(1,0,0),(5,6,55),(2,1,24)):
            a,b,c,d = affine_term(60,r,k,s,SIEVE)
            left,right = max(0,r+k-6), min(k,r)
            for i in range(17):
                x = left+Q(i,16)*(right-left)
                z = max(Q(0),1-Q(2,60)*(s+x))
                true = (-1)**k * dot(SIEVE,[z**j for j in DEGREES])
                self.assertLessEqual(a+b*x,AFFINE_SCALE*true)
                self.assertLessEqual(AFFINE_SCALE*true,c+d*x)
        with self.assertRaises(ValueError):
            high_even_upper((1,2,3,4))

    def test_actual_divisor_definition(self):
        # Independent finite sanity check using the integer divisors below sqrt(m).
        # All included products are squarefree and every factor exceeds m^(1/5).
        for primes in [(383,), (101,103), (5,7,11), (17,19,23,29)]:
            n = prod(primes)
            self.assertGreater(min(primes)**5,n)
            value = 0
            for d in range(1,isqrt(n)+1):
                if n % d == 0:
                    mu = (-1)**sum(d % p == 0 for p in primes)
                    z = 1-2*log(d)/log(n)
                    value += mu*sum(float(w)*z**j for w,j in zip(WEIGHTS,DEGREES))
            expected = 0
            for k in range(len(primes)+1):
                for subset in combinations(primes,k):
                    z = max(0,1-2*sum(log(p)/log(n) for p in subset))
                    expected += (-1)**k*sum(float(w)*z**j for w,j in zip(WEIGHTS,DEGREES))
            self.assertAlmostEqual(expected,value,places=12)
            if len(primes) == 1:
                self.assertAlmostEqual(value,0,places=12)
            elif len(primes) == 2:
                self.assertTrue(0 < value < 0.01)
            elif len(primes) == 3:
                self.assertTrue(1 <= value <= 1.0039)
            else:
                self.assertGreater(value,1.32)

    def test_independent_integrals_on_two_factors(self):
        # K1=2*min(a,b), so the normalized full positive mass is 2*log(19/10).
        low,high,count = positive_mass((1,0,0,0),mesh=20,cap=Q(1),n=2)
        z = Q(9,29)
        partial = 4*sum(z**(2*k+1)/(2*k+1) for k in range(12))
        tail = 4*z**25/(25*(1-z*z))
        self.assertLess(low,partial)
        self.assertGreater(high,partial+tail)
        self.assertGreater(count,0)
        # Independent form for F2: 2*(3-P(z))/(1-z^2) has a polynomial part
        # and a 6/(1+z) remainder. Divide ascending-power coefficients by 1-z^2.
        coeff = [Q(0)]*8
        coeff[0] = 6
        for j,w in zip(DEGREES,SIEVE):
            coeff[j] = -2*w
        quotient = [Q(0)]*6
        for j in range(7,1,-1):
            quotient[j-2] = -coeff[j]
            coeff[j-2] += coeff[j]
        self.assertEqual(coeff[:2], [6,-6])
        poly = sum(v*Q(3,5)**(i+1)/(i+1) for i,v in enumerate(quotient))
        t = Q(3,13)
        logarithm = 12*sum(t**(2*k+1)/(2*k+1) for k in range(15))
        small_error = 12*t**31/(31*(1-t*t))
        low,high = even_semiprime_interval(SIEVE)
        self.assertLess(low,poly+logarithm)
        self.assertGreater(high,poly+logarithm+small_error)


if __name__ == "__main__":
    unittest.main()

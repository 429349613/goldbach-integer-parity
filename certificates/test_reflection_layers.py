import unittest
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod

from prime_partner_degrees import primes_to
from reflection_layers import witness


class ReflectionLayers(unittest.TestCase):
    def test_witness_by_generating_prime_triples(self):
        n = 159842
        limit = (2*n-1)//3
        primes = primes_to(limit)
        def count_factors(x):
            degree = 0
            for d in range(2, isqrt(x)+1):
                while x % d == 0:
                    degree += 1
                    x //= d
            return degree + (x > 1)
        small = [p for p in range(2, 20) if primes[p] and p**5 <= n]
        base = [p for p in range(2, isqrt(limit)+1) if primes[p] and p**5 > n]
        hist = Counter()
        for r, s, q in combinations_with_replacement(base, 3):
            m = r*s*q
            if n < 3*m < 2*n and q**20 > m**9 and q*q < m and gcd(r*s, n) == 1:
                p = n-m
                if all(p % d for d in small):
                    hist[count_factors(p)] += 1
        mass, rows = witness(n)
        self.assertEqual([hist[j] for j in range(1,5)], [r[0] for r in rows])
        self.assertEqual(mass, sum(primes[p] and all((n-p)%d for d in small)
                                   for p in range(n//3+1, limit+1)))
        self.assertEqual([r[0] for r in rows], [44,66,15,2])

    def test_predecessor_root_probabilities_on_a_complete_wheel(self):
        n, k, marks = 102, 13, (5, 7, 11)
        modulus = prod(marks)
        good = [q for q in range(modulus) if gcd(q*(n-k*q), modulus) == 1]
        hist = Counter(tuple((n-k*q-1)%d == 0 for d in marks) for q in good)
        for pattern in product((False, True), repeat=len(marks)):
            probability = prod(F(1 if present else d-3, d-2)
                               for present,d in zip(pattern,marks))
            self.assertEqual(F(hist[pattern], len(good)), probability)


if __name__ == "__main__":
    unittest.main()

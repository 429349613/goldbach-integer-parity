"""Count base-two Fermat passes in the exact SV-44 rough-reflection strip."""
from bisect import bisect_left, bisect_right
from math import gcd, isqrt


def counts(n):
    first, last = n // 3 + 1, (2 * n - 1) // 3
    prime = bytearray([1]) * (last + 1)
    prime[:2] = b"\x00\x00"
    for d in range(2, isqrt(last) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((last - d*d) // d + 1)
    small = [p for p in range(2, isqrt(last) + 1) if prime[p] and p**5 <= n]
    primes = [p for p in range(2, isqrt(last) + 1) if prime[p] and p**5 > n]
    rough = passes = true = 0
    errors = []
    for i, r in enumerate(primes):
        if r**3 > last:
            break
        for s in primes[i:]:
            k = r * s
            if k * s > last:
                break
            if gcd(k, n) != 1:
                continue
            a = bisect_left(primes, max(s, (first + k - 1) // k))
            b = bisect_right(primes, min(k - 1, last // k))
            for q in primes[a:b]:
                m = k * q
                p = n - m
                if q**20 <= m**9 or any(p % d == 0 for d in small):
                    continue
                rough += 1
                if pow(2, p - 1, p) == 1:
                    passes += 1
                    if not prime[p]:
                        errors.append(p)
                true += prime[p]
    assert passes == true + len(errors)
    return rough, passes, true, sorted(errors)


if __name__ == "__main__":
    for n in (159842, 2**20, 10000000, 18012930):
        print(n, *counts(n))

"""Finite checks for shared binomial rows near an even Goldbach target."""

from math import comb, gcd, isqrt


def shared_offsets(n):
    limit = 2 * isqrt(n) + 2
    yield 0
    step = 1
    while step <= limit:
        yield step
        yield -step
        step *= 2


def is_prime(m):
    return m >= 2 and all(m % d for d in range(2, isqrt(m) + 1))


def first_failed_row(n, m):
    for h in shared_offsets(n):
        observed = comb(n + h, m) % m
        expected = ((n + h) // m) % m
        if observed != expected:
            return h, observed, expected
    return None


def factor_from_change(n, m, failed_offset):
    a, b = n, n + failed_offset
    value = a // m
    if b // m != value or comb(a, m) % m != value or comb(b, m) % m == value:
        raise ValueError("need one passing and one failing row in the same quotient interval")
    while abs(a - b) > 1:
        middle = (a + b) // 2
        if comb(middle, m) % m == value:
            a = middle
        else:
            b = middle
    return gcd(max(a, b), m)


def check():
    counts = dict(primes=0, composites=0, anchor_passed_composites=0)
    for n in range(170, 502, 2):
        for m in range(n // 3 + 1, (2 * n + 2) // 3):
            if m % 2 == 0:
                continue
            prime = is_prime(m)
            failure = first_failed_row(n, m)
            assert (failure is None) == prime, (n, m, failure)
            counts["primes" if prime else "composites"] += 1
            if failure is not None and failure[0] != 0:
                counts["anchor_passed_composites"] += 1
                if (n + failure[0]) // m == n // m:
                    factor = factor_from_change(n, m, failure[0])
                    assert 1 < factor < m and m % factor == 0
    print(counts)
    for m in (30293, 27119):
        failure = first_failed_row(45520, m)
        factor = factor_from_change(45520, m, failure[0]) if failure else None
        print(45520, m, failure, factor)


if __name__ == "__main__":
    check()

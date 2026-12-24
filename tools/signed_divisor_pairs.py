"""Finite signed divisor tests. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    return [d for d in range(2, n + 1) if n % d == 0 and prime(d)]


def degree(x):
    return x.bit_length() - 1


def multiply(x, y):
    z = 0
    for i in range(y.bit_length()):
        if (y >> i) & 1:
            z ^= x << i
    return z


def mod(x, f):
    while degree(x) >= degree(f):
        x ^= f << (degree(x) - degree(f))
    return x


def gcd(x, y):
    while y:
        x, y = y, mod(x, y)
    return x


def irreducible(f):
    # Rabin test. Bit i is the coefficient of T^i.
    n = degree(f)
    if n < 1:
        return False
    t = mod(2, f)
    a = t
    checks = {n // p for p in factors(n)}
    for i in range(1, n + 1):
        a = mod(multiply(a, a), f)
        if i in checks and gcd(a ^ t, f) != 1:
            return False
    return a == t


def integer_case():
    n = 20136
    a = [10387, 10439, 11297, 13079, 13889, 14257, 14467, 14573, 14839, 15023, 15049]
    b = [5059, 5083, 5353, 5423, 5767, 5893, 6919, 8437, 8987, 10127, 11609]
    common = [6049, 6103, 6107, 6127, 6169]
    a += common
    b += common
    assert len(set(a)) == len(set(b)) == 16

    def rows(group):
        counts, signs = Counter(), Counter()
        for m in group:
            ps = factors(m)
            assert prod(ps) == m and min(ps)**5 > n
            assert n <= 4*m <= 3*n and prime(n-m)
            for d in range(1, isqrt(n)+1):
                if m % d == 0:
                    counts[d] += 1
                    signs[d] += (-1)**len(ps)
        return counts, signs

    ca, sa = rows(a)
    cb, sb = rows(b)
    assert (sum(map(prime, a)), sum(map(prime, b))) == (0, 1)
    assert ca == cb and sa[1] == sb[1] == 0
    delta = {d: sa[d]-sb[d] for d in range(1, isqrt(n)+1) if sa[d] != sb[d]}
    assert delta == {71: -2, 73: -2, 79: -2}
    assert [sum(1 for m in g if m % 143 == 0) for g in (a, b)] == [2, 1]
    print(n, "ordinary limit", isqrt(n), "signed differences", delta)


# Each tuple is a complete factorization of a complement, not its source.
CASES = {
    3: ([(67,73,91), (515,539), (515,631), (515,665)],
        [(262633,), (67,4215), (73,4259), (91,4119)],
        [(67,91,103), (67,109,117)]),
    6: ([(4105,4119,4407), (262153,262183), (262153,262273), (262153,262773)],
        [(68719477123,), (4105,16777365), (4119,16778733), (4407,16777365)],
        [(4105,4119,4663), (4105,4119,4915)]),
    10: ([(1048585,1048591,1049395), (1073741827,1073742337),
          (1073741827,1073742403), (1073741827,1073742565)],
         [(1152921504606848289,), (1048585,1099511628093),
          (1048591,1099511628193), (1049395,1099511628019)],
         [(1048585,1048591,1049599), (1048585,1048591,1049717)]),
}


def binary_case(t, a, b, common):
    n = 6*t
    limit = 9*n//20

    def rows(group):
        seen = set()
        counts, signs = Counter(), Counter()
        for ps in group:
            assert len(set(ps)) == len(ps) and all(map(irreducible, ps))
            divisors = [1]
            for p in ps:
                divisors += [multiply(d, p) for d in divisors]
            m = divisors[-1]
            assert degree(m) == n and m not in seen
            seen.add(m)
            assert irreducible(m ^ 6) and irreducible(m) == (len(ps) == 1)
            if t == 3:  # Direct trial division, independent of the Rabin test.
                assert all(mod(m ^ 6, d) for d in range(2, 1 << (n//2+1)))
                assert set(divisors[:-1]) & set(range(1, 1 << (limit+1))) == {
                    d for d in range(1, 1 << (limit+1)) if mod(m, d) == 0}
            for d in divisors:
                if degree(d) <= limit:
                    counts[d] += 1
                    signs[d] += (-1)**len(ps)
        return counts, signs

    assert len(a + common) == len(b + common) == 6
    assert all(len(ps) == 3 for ps in common)
    ca, sa = rows(a + common)
    cb, sb = rows(b + common)
    assert [sum(len(ps) == 1 for ps in g) for g in (a,b)] == [0,1]
    assert ca == cb and sa[1] == sb[1] == 0
    delta = sorted((degree(d), sa[d]-sb[d]) for d in ca if sa[d] != sb[d])
    assert delta == [(2*t, -2)] * 3
    assert all(degree(d) >= 2*t for d in ca if d != 1)
    print(n, "ordinary degree", limit, "signed differences by divisor", delta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    integer_case()
    for t, groups in CASES.items():
        binary_case(t, *groups)

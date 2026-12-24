"""Check fixed-cutoff examples by complete divisor enumeration, Python 3.10+."""
from collections import Counter
from math import isqrt, prod
from signed_divisor_pairs import degree, factors, irreducible, multiply, prime


def compare(a, b, size, mu, cutoff, first):
    def rows(group):
        counts, signs = Counter(), Counter()
        for m, divs in group.items():
            assert mu[m] in (-1, 1)
            for d in divs:
                counts[d] += 1
                signs[d] += mu[m]
        return counts, signs

    ca, ha = rows(a)
    cb, hb = rows(b)
    assert ca[1] == cb[1] == cutoff[0] and ha[1] == hb[1] == 0
    keys = set(ca) | set(cb)
    for left, right in [(ca, cb), (ha, hb)]:
        assert min(size(d) for d in keys if left[d] != right[d]) == first
    assert first > cutoff[1]
    return ca, ha


def integer():
    n = 60666
    a = [38533, 39559, 40183, 41239, 42029, 42143, 42253, 43529, 44473, 44759]
    b = [15227, 15433, 16159, 16907, 17459, 21793, 23309, 24769, 25259, 25597]
    common = [26063, 26077, 26123, 26147, 26167, 26179, 26329, 26363, 26413, 26483]
    mu = {}

    def row(xs):
        out = {}
        for m in xs + common:
            ps = factors(m)
            assert n < 4*m < 3*n and prime(n-m)
            assert min(ps)**5 > n and prod(ps) == m
            mu[m] = (-1)**len(ps)
            out[m] = [d for d in range(1, m+1) if m % d == 0]
            assert len(out[m]) == 2**len(ps)
        return out

    left, right = row(a), row(b)
    assert [sum(map(prime, g)) for g in (left, right)] == [0, 1]
    c, h = compare(left, right, int, mu, (20, 280), 281)
    for cap in (isqrt(n), 280):
        odd = [(c[d] - h[d])//2 for d in range(1, cap+1)]
        assert odd[0] == 10
        assert sum(odd[p-1] for p in range(2, cap+1) if prime(p)) == 27
        assert sum(odd[d-1] for d in range(2, cap+1) if len(factors(d)) == 2) == (4 if cap == isqrt(n) else 5)
    print(n, "20 per side, first ordinary/signed difference 281, odd marks 27 and 4/5")


# Complete irreducible factorizations, bit i = coefficient of T^i.
# First two lists are disjoint. The last list is common to both sides.
BINARY = {
    42: (
        [(16417, 515, 524377),
         (1033, 1039, 4194491),
         (16485, 529, 524351),
         (16427, 535, 524359),
         (1051, 1053, 4194361),
         (16507, 539, 524661),
         (16479, 545, 524399),
         (1063, 1069, 4194567),
         (16749, 557, 524701)],
        [(16417, 16427, 16479),
         (16485, 16507, 16749),
         (515, 1033, 8388685),
         (529, 1039, 8388797),
         (535, 1051, 8389157),
         (539, 1053, 8388747),
         (545, 1063, 8388653),
         (557, 1069, 8388651),
         (4398046511593,)],
        [(2097157, 2097275),
         (2097157, 2097439),
         (2097157, 2097589),
         (2097157, 2097635),
         (2097157, 2097809),
         (2097157, 2098197),
         (2097157, 2098591),
         (2097157, 2098647),
         (2097157, 2098787)]),
    54: (
        [(262153, 2053, 33554447),
         (16417, 16427, 67110049),
         (262375, 2071, 33554701),
         (262183, 2091, 33554839),
         (16435, 16441, 67108941),
         (262381, 2093, 33555147),
         (262363, 2119, 33554561),
         (16447, 16467, 67109251),
         (262407, 2147, 33554629)],
        [(262153, 262183, 262363),
         (262375, 262381, 262407),
         (2053, 16417, 536872331),
         (2071, 16427, 536871161),
         (2091, 16435, 536870935),
         (2093, 16441, 536872725),
         (2119, 16447, 536872091),
         (2147, 16467, 536872465),
         (18014398509482313,)],
        [(134217767, 134218077),
         (134217767, 134218501),
         (134217767, 134218601),
         (134217767, 134219257),
         (134217767, 134219807),
         (134217767, 134220303),
         (134217767, 134220451),
         (134217767, 134222113),
         (134217767, 134222137)]),
    72: (
        [(16777243, 32771, 8589935833),
         (262153, 262183, 68719478067),
         (16777485, 32785, 8589934837),
         (16777327, 32791, 8589935115),
         (262207, 262221, 68719478929),
         (16777509, 32813, 8589934957),
         (16777461, 32821, 8589935171),
         (262263, 262267, 68719476855),
         (16778357, 32863, 8589935135)],
        [(16777243, 16777327, 16777461),
         (16777485, 16777509, 16778357),
         (32771, 262153, 549755813905),
         (32785, 262183, 549755814145),
         (32791, 262207, 549755814051),
         (32813, 262221, 549755814809),
         (32821, 262263, 549755815039),
         (32863, 262267, 549755813933),
         (4722366482869645216683,)],
        [(68719476789, 68719477701),
         (68719476789, 68719478289),
         (68719476789, 68719479571),
         (68719476789, 68719479791),
         (68719476789, 68719480641),
         (68719476789, 68719481939),
         (68719476789, 68719482701),
         (68719476789, 68719484659),
         (68719476789, 68719484865)]),
}


def binary(n, a, b, common):
    mu = {}
    limit = 9*n//20

    def row(xs):
        out = {}
        for ps in xs + common:
            assert len(set(ps)) == len(ps) and all(map(irreducible, ps))
            assert 5*min(map(degree, ps)) > n
            ds = [1]
            for p in ps:
                ds += [multiply(d, p) for d in ds]
            m = ds[-1]
            assert m not in out and degree(m) == n and irreducible(m ^ 6)
            assert irreducible(m) == (len(ps) == 1)
            assert len(set(ds)) == 2**len(ps)
            out[m] = ds
            mu[m] = (-1)**len(ps)
        return out

    left, right = row(a), row(b)
    assert [sum(map(irreducible, g)) for g in (left, right)] == [0, 1]
    assert len(set(left) & set(right)) == 9
    c, h = compare(left, right, degree, mu, (18, limit), limit+1)
    assert sum(c[d] for d in c if 0 < degree(d) <= limit) == 18
    assert sum(c[d] for d in c if degree(d) == n//3) == 6
    assert all(h[d] == -c[d] for d in c if 0 < degree(d) <= limit)
    g = n-2*limit
    for group in (a, b):
        triples = [sorted(map(degree, ps)) for ps in group if len(ps) == 3]
        for i, j, k in triples:
            assert 5*i > n and j <= limit
            weight = limit - sum(max(0, limit-v) for v in (i, j, k))
            weight += max(0, limit-i-j)
            assert weight == min(g, max(0, n-limit-k))
        u = sum(limit < k < n-limit for _, _, k in triples)
        assert u == (9 if group == a else 6)
    assert (g-2)*9 // (2*n-3*limit-3) == 1
    print(n, "18 per side, first ordinary/signed degree difference", limit+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    integer()
    for n, data in BINARY.items():
        binary(n, *data)

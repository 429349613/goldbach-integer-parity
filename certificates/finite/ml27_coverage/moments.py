"""Finite local counts and two integer samples. No asymptotic estimate is tested."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod


def four(k, t):
    return t, 6*k-t, 12*k-t, 6*k+t


def five(n, t):
    # The shared sixth form 4*n-3 is tested just once per center.
    return t, 2*n-3*t, 4*n-t, 4*n-3*t, 2*n+3*t


def local(ell, forms):
    main = forms is four
    r = Q(ell-1, ell)
    if main:
        count = 4
        weights = [(1, Q(1))] if ell <= 3 else [(1, 1-r), (4, r)]
    else:
        count = 5
        if ell <= 3:
            weights = [(ell-1, Q(1))]
        else:
            a = Q(1, ell-1)
            weights = [(1, a), (4 if ell in (5, 7) else 5, 1-a)]
    centers = [n for n in range(ell) if main or (4*n-3) % ell]
    multiplier = Q(len(centers), ell) / (1 if main else r)
    assert multiplier == (2 if not main and ell == 2 else 1)
    if not main and ell == 3:
        assert centers == [1, 2]
    roots = {}
    for n in centers:
        bad = {p for p in range(ell) if 0 in {x % ell for x in forms(n, p)}}
        if main:
            assert bad == {0, 6*n % ell, 12*n % ell, -6*n % ell}
        elif ell >= 5:
            assert {3*x % ell for x in bad} == {2*n*a % ell for a in (0, 1, 6, 2, -1)}
        roots[n] = bad
    for k, weight in weights:
        assert Q(sum(len(b) == k for b in roots.values()), len(centers)) == weight
    result = []
    for j in (1, 2):
        expected = sum(w*(Q(ell-k, ell)/r**count)**j for k, w in weights)
        # Enumerate the ordered pair of variables for the second moment.
        raw = sum(1 for n in centers for x in range(ell)
                  for y in (range(ell) if j == 2 else (x,))
                  if x not in roots[n] and y not in roots[n])
        assert Q(raw, len(centers)*ell**j)/r**(count*j) == expected
        assert Q(raw, ell**(j+1))/r**(count*j+int(not main)) == multiplier*expected
        result.append(expected)
    if ell >= 5:
        assert result[1] > result[0]**2
    return result


def wheel(forms, factors):
    main = forms is four
    mod = 2*3*5*7
    density = prod(Q(d-1, d) for d in factors if d <= 7)
    centers = [n for n in range(mod) if main or gcd(4*n-3, mod) == 1]
    assert len(centers) == (210 if main else 96)
    counts = [sum(gcd(prod(forms(n, t)), mod) == 1 for t in range(mod))
              for n in centers]
    assert factors[2][0]*factors[3][0] == (27 if main else Q(81, 2))
    for j in (1, 2):
        raw = sum(k**j for k in counts)
        conditional = prod(factors[d][j-1] for d in factors if d <= 7)
        assert Q(raw, len(centers)*mod**j) == conditional*density**((4 if main else 5)*j)
        assert raw == ((2304, 43200) if main else (588, 6156))[j-1]
        if not main:
            assert Q(raw, mod**(j+1)) == 2*conditional*density**(1+5*j)
            assert Q(raw, (mod*2//3)*mod**j) == 3*conditional*density**(1+5*j)
        print(forms.__name__, j, "period count", raw, "conditional factor", conditional)


def sieve(limit):
    p = bytearray(b"\x01")*(limit+1)
    p[:2] = b"\x00\x00"
    for d in range(2, isqrt(limit)+1):
        if p[d]:
            p[d*d::d] = bytes((limit-d*d)//d+1)
    return p


def blocked(n, p):
    # Odd u for which every divisor d>1 has n-d prime.
    limit = n//2
    ok = bytearray(b"\x01")*limit
    for d in range(3, limit, 2):
        if not p[n-d]:
            ok[d::2*d] = bytes((limit-1-d)//(2*d)+1)
    return {u for u in range(1, limit, 2) if ok[u]}


def sample(p):
    stats = [[], [], [], [], []]
    for N in range(4096, 8192, 4):
        if N % 3 and not p[N-3]:
            continue
        B = blocked(N, p)
        M = N//2
        if N % 3 == 0:
            hits = {x for x in range(1, M) if all(p[y] for y in four(N//12, x))}
            assert hits == {x for x in B if p[x] and p[M-x] and M-x in B}
            assert all(M-x in hits and x != M-x for x in hits)
            stats[0].append(len(hits)//2)
        else:
            hits = {x for x in range(1, (M-1)//3+1) if all(p[y] for y in five(N//4, x))}
            assert hits == {u//3 for u in B if u % 3 == 0 and p[u//3]
                            and M-u in B and p[M-u]}
            for x in hits:
                values = {N-3, *five(N//4, x)}
                assert len(values) == (5 if x == 3 else 6)
            stats[1].append(len(hits))
            stats[2].append(len(hits-{3}))
            stats[2+N % 3].append(len(hits))
    return [(len(s), sum(v > 0 for v in s), sum(s), sum(v*v for v in s)) for s in stats]


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    p = sieve(8192)
    for ell in range(2, 32):
        if p[ell]:
            for m in range(ell):
                assert len({0, m, 2*m % ell, -m % ell}) == (min(4, ell) if m else 1)
    for forms in (four, five):
        wheel(forms, {d: local(d, forms) for d in range(2, 32) if p[d]})
    rows = sample(p)
    assert rows == [(341, 338, 2510, 33894), (234, 157, 341, 1079),
                    (234, 155, 332, 1030), (115, 81, 184, 578), (119, 76, 157, 501)]
    for name, row in zip(("four", "six", "six p>3", "six N=4 mod 12", "six N=8 mod 12"), rows):
        print(name, "centers, positive centers, sum, sum of squares:", row)


if __name__ == "__main__":
    check()

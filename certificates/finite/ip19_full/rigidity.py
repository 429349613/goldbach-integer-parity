"""Unrestricted nonnegative reweighting on two full windows. Integer checks only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import runpy

# Each change is 4 times (old weight 1 minus new weight).
DELTA4 = {
    2683: 1,
    7931: -3, 2849: 2, 6391: 1, 3731: 2, 7553: -1, 4823: -1,
    3451: 4, 4403: -2, 6601: -2, 7579: 1, 4301: 3, 5423: -4, 5083: -1,
}


def factors(n):
    out = []
    d = 2
    while d*d <= n:
        while not n % d:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return tuple(out)


def window(n, sieve, odd_layer):
    D = isqrt(n)
    assert D == 102 and 5**5 < n < 7**5 and factors(7) == (7,)
    W, P, G, K, H = {}, set(), [], defaultdict(set), Counter()
    for m in range(n//4+1, (3*n-1)//4+1):
        assert n < 4*m < 3*n
        fs = factors(m)
        if len(fs) != len(set(fs)) or fs[0]**5 <= n or len(factors(n-m)) != 1:
            continue
        W[m] = fs
        assert fs[0] >= 7 and 1 <= len(fs) <= 4
        if len(fs) == 1:
            P.add(m)
        if len(fs) != 3:
            continue
        a, b, c = fs
        u = a*b
        assert b <= D < a*c and min(u,c) <= D
        if u > D:
            G.append(fs)
        elif c > D:
            H[u] += 1
        else:
            K[u].add(c)
    pcount, triples = odd_layer(n, sieve(n))
    assert len(P) == pcount
    assert {m: fs for m, fs in W.items() if len(fs) == 3} == {
        m: tuple(t[1:]) for m, t in triples.items()}
    for kind, a, b, c in triples.values():
        assert kind == ("G" if a*b > D else "K" if c <= D else "H")
    assert set(K) == {77, 91} and H == {77: 1}
    assert [m for m, fs in W.items() if len(fs) == 3 and fs[2] > D] == [77*103]
    kt = Counter(p for C in K.values() for p in C)
    gt = Counter(p for g in G for p in g)
    # Cut on top labels that meet no G. Test every subset, including the empty one.
    unused = sorted(p for p in kt if not gt[p])
    free = sum(len(C) for e, C in K.items() if H[e])

    def cut(U):
        cost = sum(len(C) for e, C in K.items() if not H[e] and C.intersection(U))
        return sum(kt[p] for p in U) - cost

    savings, U = max((cut(U), U) for size in range(len(unused)+1)
                     for U in combinations(unused, size))

    # 4*z, with default 0. These are feasible for the full dual.
    Z = {7: 4, 11: 4} if n == 10594 else {7: 3, 11: 2, 13: 2, 17: 1, 23: 1, 29: 1}
    excess = {a*b*c: Z.get(a, 0)+Z.get(b, 0)+Z.get(c, 0)-4 for a, b, c in G}
    assert min(excess.values()) >= 0
    assert {m: z for m, z in excess.items() if z} == ({} if n == 10594 else {3451: 1})
    assert not set(Z).intersection(kt)
    cost4 = sum(excess.values())
    for e in K.keys() | H.keys():
        coeff = [Z.get(p, 0) for p in K[e]] + [0]*H[e]
        cost4 += sum(coeff) - len(coeff)*min(coeff)
    assert (len(P), sum(kt.values()), len(G), free, savings, cost4) == (
        (109, 7, 11, 3, 2, 0) if n == 10594 else (198, 13, 11, 6, 1, 1))
    # Primal lower bound. Directly test every frozen C_d, H_d, including d=1.
    delta = {} if n == 10594 else DELTA4
    assert delta.keys() <= W.keys()
    assert all(4-v >= 0 for v in delta.values())
    for d in range(1, D+1):
        assert sum(v for m, v in delta.items() if m % d == 0) == 0
        assert sum((-1)**len(W[m])*v for m, v in delta.items() if m % d == 0) == 0
    assert sum(v for m, v in delta.items() if m in P) == cost4
    assert len(W) == (229 if n == 10594 else 437)
    print(f"N={n}: size {len(W)}, P={len(P)}, K={sum(kt.values())}, G={len(G)}, "
          f"free {free}, cut {U}, K bound {free-savings}, loss {Fraction(cost4, 4)}, "
          f"minimum {len(P)-Fraction(cost4, 4)}")


def check(sieve, odd_layer):
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    for n in (10594, 10602):
        window(n, sieve, odd_layer)


if __name__ == "__main__":
    base = runpy.run_path(str(Path(__file__).resolve().with_name("check.py")))
    check(base["sieve"], base["odd_layer"])

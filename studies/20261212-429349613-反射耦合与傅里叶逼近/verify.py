"""Finite, seeded coupling (not the exhaustive existence algorithm). Standard library."""
from cmath import exp
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, lcm, pi, prod, sqrt
from pathlib import Path
from random import Random
import json

BASES = (256, 2048, 16384)
SEED = 20261210


def primes(x):
    ok = bytearray([1]) * (x + 1)
    ok[:2] = bytes(2)
    for p in range(2, isqrt(x) + 1):
        if ok[p]:
            ok[p*p::p] = bytes((x-p*p)//p+1)
    return ok


@cache
def lr(b, y, terms):
    z = F(b-y, b+y)
    return 2 * sum((z**(2*i+1)/(2*i+1) for i in range(terms)), F())


def marginals(x):
    # Exactly the probabilities used by the shrinking Bohr set, not its irrational-arc inclusion rule.
    w = [F()] * (x + 1)
    for j in range(1, x.bit_length()):
        Y = 1 << j
        y = 1 << max(1, j.bit_length()**2//32)
        ps = [p for p, ok in enumerate(primes(y)) if ok]
        v = prod((F(p-1, p) for p in ps), start=F(1))
        h = 1 << (j-isqrt(j))
        for b in range(Y, min(x+1, 2*Y), h):
            lo = j*lr(2, 1, j+10) + lr(b, Y, j+10)
            delta = min(F(1, 4), F((Y**2/(v*lo))//1, Y**2))
            for n in range(b, min(b+h, x+1)):
                if all(n % p for p in ps):
                    w[n] = delta
    return w


def target(M, p):
    # No carries: the convolution coefficients are < 2**(8*b).
    b = ((2*M+1).bit_length()+7)//8
    a = int.from_bytes(b''.join(int(v).to_bytes(b, 'little') for v in p[:2*M+1]), 'little')
    buf = (a*a).to_bytes((4*M+1)*b, 'little')
    def reps(n):
        return int.from_bytes(buf[n*b:(n+1)*b], 'little')
    n = max(range(M, 2*M+1, 2), key=reps)
    assert reps(n) == sum(p[a] and p[n-a] for a in range(2, n))
    return n, reps(n)


def replay():
    X = 2*max(BASES)
    P = primes(X)
    w = marginals(X)
    selected = bytearray(X+1)
    rng = Random(SEED)
    prev = 1
    rows = []
    for M in BASES:
        N, true_reps = target(M, P)
        assert N > 2*prev
        for a in range(prev+1, N//2):
            b = N-a
            assert a < b < N-prev
            den = lcm(w[a].denominator, w[b].denominator)
            aa, bb = int(w[a]*den), int(w[b]*den)
            assert aa+bb <= den and den > 0
            u = rng.randrange(den)
            selected[a] = u < aa
            selected[b] = aa <= u < aa+bb
        assert not any(selected[a] and selected[N-a] for a in range(1, N))
        assert not selected[N//2] and not any(selected[N-prev:N+1])
        # Actual the shrinking Bohr set constraint, evaluated using integer square roots and strict rational comparison.
        bohr = [n for n in range(2, N+1) if w[n] and
                (isqrt(2*n*n)*w[n].denominator+w[n].numerator)**2 > 2*(n*w[n].denominator)**2]
        phase = [exp(2j*pi*(sqrt(2)*n % 1)) for n in range(N+1)]
        def norm(s):
            return round(abs(sum(phase[n] for n in s))/len(s), 6)
        sel = [n for n in range(1, N+1) if selected[n]]
        # Exact reduced relative-BV diagnostic: max over all prefixes, not only the endpoint.
        ap = 0
        diff = [selected[n]-P[n] for n in range(N+1)]
        for q in range(1, isqrt(N)+1):
            good = [gcd(a, q) == 1 for a in range(q)]
            bins = [0]*q
            mx = 0
            for n, v in enumerate(diff):
                if v:
                    a = n%q
                    bins[a] += v
                    if good[a]:
                        mx = max(mx, abs(bins[a]))
            ap += mx
        rows.append(dict(base=M, target=N, prime_ordered_reps=true_reps, model_ordered_reps=0,
                         selected=len(sel), all_prefix_BV_up_to_sqrt=ap,
                         sqrt2_normalized_model=norm(sel), sqrt2_normalized_bohr=norm(bohr),
                         sqrt2_normalized_primes=norm([n for n in range(2, N+1) if P[n]])))
        prev = N
    assert all(not any(selected[a] and selected[r['target']-a] for a in range(1, r['target']))
               for r in rows)
    return dict(seed=SEED, finite_bases=list(BASES), rows=rows)


if __name__ == '__main__':
    receipt = Path(__file__).with_name('finite-checks.json')
    s = json.dumps(replay(), indent=2) + '\n'
    assert s == receipt.read_text(encoding='ascii')
    print(s, end='')

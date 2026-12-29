"""One finite two-factor construction and a separate continuous coefficient bound."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
N = 20000038  # 2 times 10000019
W, D = 72, 4


def region(m):
    # Keep the central window and the union of its two wings separately.
    return (N < 4*m < 3*N, m % W)


def required(prime):
    counts = Counter()
    for m in range(3, N-1, 2):
        if prime[m] and prime[N-m]:
            assert m % 3 and m > D
            counts[region(m)] += 1
    assert prime[N//2] and not prime[N-3] and not prime[N-2]
    assert sum(counts.values()) == 106537
    assert sum(v for (central, _), v in counts.items() if central) == 51263
    return counts


def select(prime, counts):
    # The small factor p of m=p*q lies strictly between N^.09 and N^.30.
    # Odd m is indexed by m//2. Descending primes leave the least divisor.
    assert D**100 <= N**9 < (D+1)**100
    assert 154**10 < N**3 < 155**10
    small = bytearray(N//2)
    for p in range(153, 2, -2):
        if prime[p]:
            start = p*p//2
            small[start::p] = bytes([p])*(1+(len(small)-1-start)//p)

    # Every s=u*v, N^.30 < u < v, is tested once. The reverse direction
    # cannot be selected, since its smaller factor is below the same cutoff.
    need, available = counts.copy(), Counter()
    chosen = set()
    fives = 0
    min_u, max_p = N, 0
    for u in range(155, isqrt(N)+1, 2):
        if not prime[u]:
            continue
        for v in range(u+2, (N-1)//u+1, 2):
            if not prime[v]:
                continue
            s = u*v
            m = N-s
            p = small[m//2]
            if p <= D:
                continue
            q = m//p
            if q <= p or not prime[q]:
                continue
            assert m == p*q and not prime[s] and not prime[m]
            key = region(m)
            available[key] += 1
            fives += p == 5
            if need[key]:
                need[key] -= 1
                chosen.add(s)
                min_u, max_p = min(min_u, u), max(max_p, p)
    assert sum(available.values()) == 113160 and fives == 23026
    assert set(available) == set(counts) and min(available[k]-counts[k] for k in counts) == 47
    assert not any(need.values()) and len(chosen) == sum(counts.values())
    assert all(N-s not in chosen and not prime[N-s] for s in chosen)
    # C_1-C_5: all but one PP endpoint must be replaced off the multiples
    # of 5. This fails even if further original prime sites may be removed.
    assert prime[5] and prime[N-5] and sum(available.values())-fives+1 < len(chosen)
    print(f"N={N}: PP={len(chosen)} (central 51263), candidates=113160, "
          f"minimum slack=47, min u={min_u}, max p={max_p}")
    return chosen


def replay(prime, chosen):
    # Keep all original primes except the full set of PP endpoints, add
    # exactly the selected composites, and check every positive endpoint.
    delta = Counter()
    # Only the prime 2 can be an even member. Its reflection is even > 2.
    assert N > 4 and all(s % 2 for s in chosen)
    for s in range(1, N, 2):
        m = N-s
        if prime[s]:
            if not prime[m]:
                assert m not in chosen
                continue
            x = -1
        elif s in chosen:
            assert not prime[m] and m not in chosen
            x = 1
        else:
            continue
        for d in range(1, D+1):
            if m % d == 0:
                delta[region(m), d] += x
    assert not any(delta.values())
    print("PASS: all residues modulo 72, d<=4, full interval and central window.")


def coefficient():
    # For 0 < w <= 1/10 and delta=w/8, the limiting mean log(d)/log(N)
    # is 1/4-delta. Markov cuts at 2/3, and d=1 is deleted separately.
    # log((1+2w)/(1-2w)) >= 4w. The product lower bound is affine in w.
    w = F(1, 10)
    delta = w/8
    mass = F(1, 4)/delta
    keep = mass*(1-(F(1, 4)-delta)/F(2, 3))-1
    assert 4*w*keep == 5-F(5, 2)*w == F(19, 4)
    print("Continuous coefficient lower bound at w=1/10: 19/4 (no prime estimates checked).")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime = runpy.run_path(str(HERE / "source.py"))["sieve"](N)
    counts = required(prime)
    replay(prime, select(prime, counts))
    coefficient()


if __name__ == "__main__":
    check()

"""Independent check of swaps by Eratosthenes sieving and table counts."""
import json
from collections import Counter
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
for case in json.loads((here / 'results.json').read_text(encoding='utf-8')):
    N = case['N']
    # Eratosthenes, distinct from the producer's smallest-prime-factor labels.
    mask = bytearray([1]) * (N + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(N) + 1):
        if mask[p]: mask[p*p::p] = bytes((N-p*p)//p+1)
    primes = {n for n in range(2,N-1) if mask[n]}
    s0 = {n for n in primes if 2*n < N or N-n not in primes}
    plus, minus = zip(*case['upper_swaps'])
    assert len(set(plus)) == len(plus) == len(set(minus))
    assert not (set(plus) & s0) and set(plus) <= primes
    assert set(minus) <= s0 and set(plus).isdisjoint(minus)
    s1 = (s0-set(minus)) | set(plus)
    rs = tuple(sum(N-n in s for n in s) for s in (s0, s1))
    assert len(s0) == len(s1) and rs == (0,case['restored_ordered_pairs'])
    hist = 0
    for k in (3,4,5):
        rough=set(range(2,N-1))
        for p in sorted(primes):
            if p**k>N: break
            rough.difference_update(range(p,N-1,p))
        assert len(rough)==case['layers'][str(k)]['size']
        for h in (2,6,30):
            sites=[n for n in rough if n+h in rough]
            for a in range(6):
                i=[n for n in sites if n%6==a]
                t=[Counter((n in s,n+h in s) for n in i) for s in (s0,s1)]
                assert t[0]==t[1]
                hist+=1
    print(f"N={N}: {len(plus)} swaps, {hist} equal stratified 2x2 tables, ordered pairs {rs}")

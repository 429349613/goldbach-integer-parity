"""Integer certificates for the Newman Q_N(z/L) disk in IP-35 (nine raw functions)."""
from collections import Counter
from functools import lru_cache
from math import factorial
from fractions import Fraction as F

from math import gcd, isqrt
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

LS=10**65
RS=10**55
S=10**36
K=72

def logratio(p,q):
    # log((1+p/q)/(1-p/q)), via floor operations.
    assert 0<=3*p<=q
    a=LS*p//q
    v=0
    for i in range(80):
        v+=a//(2*i+1)
        a=a*p*p//(q*q)
    # Error in each a is below 9/8, from contraction by 1/9.
    # Scaling, flooring each summand and tail cost less than 400.
    return 2*v

L2=logratio(1,3)
assert F(2*LS*9,8*161*3**161)<1

@lru_cache(None)
def logfloor(n):
    assert 1<=n<=200004
    e=n.bit_length()-1
    return e*L2+logratio(n-2**e,n+2**e)


def disk(N, items, spf):
    # e(z)=sum c_d exp(-5*z*log(d)/log(N)), Q proportional to e(z)/z.
    cnt=Counter()
    for m,w in items:
        assert m>1 and int(w)==w
        ds=[1]
        while m>1:
            p=spf[m]
            ds += [(-p)*d for d in ds]
            while m%p==0:
                m//=p
        for x in ds:
            cnt[abs(x)] += (1 if x>0 else -1)*int(w)
    B=sum(abs(v) for v in cnt.values())
    assert sum(cnt.values())==0 and logfloor(N)>LS
    # For logs the absolute error is below 10^4/LS. For the ratio,
    # including the final integer division, the error is below 2/RS.
    assert 2*10**4*RS<LS
    # Aggregate j-th powers in units of 1/RS. Error per d is bounded
    # by 3*j units, by telescoping and the j floors in the recurrence.
    co=[0]*(K+1)
    for d,c in cnt.items():
        if c:
            r=RS*logfloor(d)//logfloor(N)
            assert 0<=r<=RS
            t=RS
            for j in range(1,K+1):
                t=t*r//RS
                co[j]+=c*t
    # Bound the scaled unit-disk uniform approximation error, including
    # all K integer truncations, the finite power errors, and the tail.
    assert sum(F(3*j*B*S*5**j,RS*factorial(j)) for j in range(1,K+1))<1
    assert F(B*S*5**(K+1),factorial(K+1))/(1-F(5,K+2))<1
    poly=[S*(-5)**j*co[j]//(RS*factorial(j)) for j in range(1,K+1)]
    E=K+2
    while len(poly)>1:
        # Real Schur step. h=g-(a_k/a_0)*g^* has the same interior
        # zero count as g if |a_k|<|a_0| and h is nonzero on the circle.
        # Integer flooring changes h by at most k. Backwards induction
        # from the final constant implies |g|>E on the circle.
        k=len(poly)-1
        a,b=poly[0],poly[k]
        if abs(a)<=abs(b):
            return False,k,a,b
        poly=[x-y*b//a for x,y in zip(poly,poly[::-1])][:-1]
        E=2*E+k
    assert abs(poly[0])>E
    return True,B,abs(poly[0]),E



def make_samples(n, spf):
    # Reproduce the deterministic IP-35 central-window weights using the
    # same random stream, including the intervening Boolean construction.
    rng = Random(20261225 + n)
    units = [m for m in range(n // 3 + 1, (2*n - 1) // 3 + 1) if gcd(m, n) == 1]
    primes = [p for p in units if spf[p] == p]
    prime_set = set(primes)
    pairs = [(p, n-p) for p in primes if p < n-p and n-p in prime_set]
    assert n // 2 not in prime_set
    flip = dict.fromkeys(primes, 1)
    for p, q in pairs:
        flip[p] = 2 * int(rng.random() < 0.5)
        flip[q] = 2 - flip[p]
    assert all(flip[p] * flip[q] == 0 for p, q in pairs)

    D = int(n**0.35)
    assert D**20 <= n**7 < (D+1)**20
    while D > 5:
        candidates = {m for m in units if m not in prime_set and
                      n-m not in prime_set and spf[m] > D}
        doubles = sum(m < n-m and n-m in candidates for m in candidates)
        for _ in range(doubles):
            rng.random()
        length = len(candidates) - doubles
        if length >= len(pairs):
            break
        D = D * 17 // 20
    assert D > 5 and length >= len(pairs)
    for _ in pairs:
        rng.random()
    rng.shuffle(list(range(length)))

    bound = int(n**0.26)
    assert bound**50 <= n**13 < (bound+1)**50
    Q = max(p for p in range(2, bound+1) if spf[p] == p
            and 25*sum(spf[m] > p for m in units) >= 52*len(primes))
    rough = {m for m in units if spf[m] > Q}
    chosen = set()
    for m in sorted(rough):
        if m > n-m and n-m in rough:
            continue
        u = rng.random() * len(rough)
        if u < len(primes):
            chosen.add(m)
        elif u < 2*len(primes) and n-m in rough:
            chosen.add(n-m)
    assert all(n-m not in chosen for m in chosen)
    return {
        "true": [(n-p, 1) for p in primes],
        "flip": [(n-p, flip[p]) for p in primes],
        "S_alpha": [(n-m, 1) for m in sorted(chosen)],
    }


def main():
    spf = list(range(200005))
    for p in range(2, isqrt(len(spf)-1)+1):
        if spf[p] == p:
            for k in range(p*p, len(spf), p):
                spf[k] = min(spf[k], p)
    cases = {40014: (5466, 5466, 5472), 60666: (9134, 9134, 8658),
             200004: (26256, 26256, 25794)}
    for n, expected in cases.items():
        samples = make_samples(n, spf)
        for (tag, items), norm in zip(samples.items(), expected, strict=True):
            ok, total, constant, err = disk(n, items, spf)
            assert ok and total == norm and constant > err
            print(f"N={n} {tag} |z|<=5 zero-free; B={total} |a0|={constant} > {err}")


if __name__ == "__main__":
    main()

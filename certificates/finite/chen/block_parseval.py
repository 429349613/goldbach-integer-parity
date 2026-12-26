"""Interval evidence on the SV-87 shifted-block convolution inequality.

The original small instance is used only as a diagnostic.  All verdicts,
including comparisons with the H-corrected bound, use integer intervals.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import isqrt, log

if not __debug__:
    raise RuntimeError("Use a Python interpreter with assertions enabled.")

B = 10**16
B4 = B**4


def log_reduced(a, b):
    """Return lower and upper integers for B*2 atanh(a/b), 0 <= a/b <= 1/3.

    Each lower term loses <1 unit.  Tail from exponent 41 on is bounded by
    2*B/(41*3**41)/(1-1/9) < 1. No library logarithm enters these enclosures.
    """
    assert 0 <= 3*a <= b and 9*B < 4*41*3**41
    low = sum((2*B * a**k) // (k*b**k) for k in range(1,41,2))
    return low, low + 21


L2, U2 = log_reduced(1,3)


@lru_cache(maxsize=None)
def log_iv(n):
    k = n.bit_length()-1
    v = 1 << k
    a,b = log_reduced(n-v,n+v)
    return k*L2 + a, k*U2 + b


def fmt(q, up=False, places=10):
    q = Q(q) * 10**places
    z = -((-q.numerator)//q.denominator) if up else q.numerator//q.denominator
    return f"{'-' if z < 0 else ''}{abs(z)//10**places}.{abs(z)%10**places:0{places}d}"


def iv(lo,hi,scale=1):
    assert lo <= hi
    return f"[{fmt(Q(lo,scale))}, {fmt(Q(hi,scale),True)}]"


def sq(a,b):
    assert a <= b
    return (0 if a <= 0 <= b else min(a*a,b*b), max(a*a,b*b))


def sieve(limit):
    isprime = bytearray(b"\1") * (limit+1)
    isprime[:2] = b"\0\0"
    for d in range(2,isqrt(limit)+1):
        if isprime[d]:
            isprime[d*d::d] = b"\0" * ((limit-d*d)//d+1)
    ps = [p for p in range(2,limit+1) if isprime[p]]
    lam = [1] * (limit+1)
    # A sign change for each prime power dividing m counts multiplicity.
    for p in ps:
        d = p
        while d <= limit:
            for m in range(d,limit+1,d):
                lam[m] *= -1
            d *= p
    return ps, lam


def blocks(x,h,u):
    """Walk through n=1,...,X+H-1. Keep the entire last L-block, including its tail."""
    end = 2*x+2*h-1
    a,b = 1, u if u else h
    result = []
    while a <= x+h-1:
        assert b <= end
        lo,hi = max(1,x+1-b), x+h-a
        assert 1 <= a <= b and 1 <= lo <= hi <= end
        result.append((a,b,lo,hi))
        a,b = b+1,b+h
    # Equivalent endpoint formula from the shifted-block partition.
    source = []
    for j in range(-1,(2*x)//h+2):
        a,b = max(1,u+j*h+1),min(end,u+(j+1)*h)
        lo,hi = max(1,x+1-b),min(end,x+h-a)
        if a <= b and lo <= hi:
            source.append((a,b,lo,hi))
    assert result == source
    return result


def interval_rhs(LL,LU,FL,FU,bk):
    low = high = 0
    for a,b,lo,hi in bk:
        low += (LL[b]-LL[a-1]) * (FL[hi]-FL[lo-1])
        high += (LU[b]-LU[a-1]) * (FU[hi]-FU[lo-1])
    return len(bk)*low, len(bk)*high


def prefix_squared(lo,hi):
    bounds = [sq(a,b) for a,b in zip(lo,hi,strict=True)]
    return list(accumulate(a for a,b in bounds)),list(accumulate(b for a,b in bounds))


def frozen_float(x,h,primes,pband,ms,lam):
    """Mirror only the original floating-point, fixed-instance diagnostic."""
    limit = 2*x+2*h
    l, f = [0.]*limit,[0.]*limit
    for p in primes:l[p] = log(p)
    for m in ms:
        for p in pband:
            if p*m < limit:f[p*m] += lam[m] * log(p)
    tru = [sum(l[n]*f[q-n] for n in range(1,q)) for q in range(x+1,x+h+1)]
    worst = avg = 0.
    for u in range(h):
        bk = blocks(x,h,u)
        for q in range(x+1,x+h+1):
            z = sum(sum(l[n]*f[q-n] for n in range(a,b+1) if lo <= q-n <= hi)
                    for a,b,lo,hi in bk)
            worst = max(worst,abs(z-tru[q-x-1]))
        avg += len(bk)*sum(sum(l[n]**2 for n in range(a,b+1))*sum(f[k]**2 for k in range(lo,hi+1))
                           for a,b,lo,hi in bk)/h
    lhs=sum(t*t for t in tru)
    print(f"frozen-float  lhs={lhs:.12g} avg_rhs={avg:.12g} max_recon={worst:.4e}")
    assert worst < 1e-12 and lhs <= avg+1e-9  # Floating diagnostic for this example only.


def exponent_check(x,h):
    assert x == 2**13
    for pi in (Q(10,13),Q(11,13)):
        eps = Q(1,100)
        beta = Q(5,8) + Q(3,8)*pi + eps
        meets = h**beta.denominator >= x**beta.numerator
        print(f"  conditional-window pi={pi} eps={eps} exponent={beta} meets={meets}")
        if h == 2048:
            assert not meets and Q(11,13) < Q(5,8)+Q(3,8)*pi
        if h == 6144:
            assert meets and h < x and h**100 <= x**99


def audit(label, x, h, ms, expected):
    length=2*x+2*h
    primes,lam=sieve(length-1)
    pband=[3,5,7] if x==256 else [p for p in primes if 1024 <= p < 2048]
    assert set(pband) <= set(primes)
    ll,lu,fl,fu=([0]*length for _ in range(4))
    for n in primes:ll[n],lu[n]=log_iv(n)
    counts=[0]*length
    for p in pband:
        low,high=log_iv(p)
        for m in ms:
            k=m*p
            if k>=length:break
            counts[k]+=1
            if lam[m] == 1: fl[k]+=low;fu[k]+=high
            else: fl[k]-=high;fu[k]-=low
    print(f"{label} X={x} H={h} m={ms[0]}..{ms[-1]} p_count={len(pband)} "
          f"active_k={sum(t>0 for t in counts[1:x+h])} max_mult={max(counts)}")
    if x == 256:frozen_float(x,h,primes,pband,ms,lam)
    else:exponent_check(x,h)
    ll2,lu2=prefix_squared(ll,lu)
    fl2,fu2=prefix_squared(fl,fu)
    # Enumerate nonzero (n,k) pairs by k first, independent of any shifted block.
    cl,cu,unit=([0]*h for _ in range(3))
    for k in range(1,x+h):
        if counts[k]==0:continue
        start,stop = bisect_left(primes,x+1-k),bisect_right(primes,x+h-k)
        for n in primes[start:stop]:
            t=n+k-x-1
            assert 0 <= t < h
            cl[t]+= (ll[n] if fl[k]>=0 else lu[n])*fl[k]
            cu[t]+= (lu[n] if fu[k]>=0 else ll[n])*fu[k]
            unit[t]+=1
    ls=[sq(a,b) for a,b in zip(cl,cu,strict=True)]
    lhs_lo,lhs_hi=sum(a for a,b in ls),sum(b for a,b in ls)
    even_lo=sum(a for i,(a,b) in enumerate(ls) if (x+1+i)%2==0)
    even_hi=sum(b for i,(a,b) in enumerate(ls) if (x+1+i)%2==0)
    rl,ru,kbs=[],[],[]
    if label=="short":
        assert all(lam[m]==-1 for m in ms) and max(counts)==1
        v=[0]*length
        for p in primes:v[p]=1
        tc=list(accumulate(v))
        fc=list(accumulate(counts))
        unit_rhs=[]
        kth=next(k for k,c in enumerate(counts) if c)
        max_n=0
    for u in range(h):
        bk=blocks(x,h,u)
        a,b=interval_rhs(ll2,lu2,fl2,fu2,bk)
        rl.append(a);ru.append(b);kbs.append(len(bk))
        if label=="short":
            z,z1=interval_rhs(tc,tc,fc,fc,bk)
            assert z==z1
            unit_rhs.append(z)
            for l,r,lo,hi in bk:
                if fc[hi]>fc[lo-1]:
                    assert r<=x+h-kth+h-1
                    max_n=max(max_n,r)
    assert min(rl)>0
    print(f"  K={sorted(set(kbs))} all_shifts={h} lhs={iv(lhs_lo,lhs_hi,B4)} "
          f"even_lhs={iv(even_lo,even_hi,B4)}")
    print(f"  avg_rhs={iv(sum(rl),sum(ru),h*B4)} max_rhs={iv(max(rl),max(ru),B4)} "
          f"max_shift={ru.index(max(ru))}")
    print(f"  all/max={iv(Q(lhs_lo,max(ru)),Q(lhs_hi,max(rl)))} "
          f"even/max={iv(Q(even_lo,max(ru)),Q(even_hi,max(rl)))} "
          f"all/avg={iv(Q(h*lhs_lo,sum(ru)),Q(h*lhs_hi,sum(rl)))}")
    assert expected in {"pass", "counterexample", "mean-only"}
    assert lhs_hi <= h * min(rl)  # A <= H B_u for each u.
    if expected == "pass":
        assert lhs_hi < min(rl)
    if expected=="counterexample":
        assert lhs_lo>max(ru) and even_lo>max(ru)

    if expected=="mean-only":
        assert h*lhs_lo>sum(ru) and lhs_hi<max(rl) and h*even_hi<sum(rl)
    if label=="short":
        y=sum(z*z for z in unit)
        v=max(unit_rhs)
        assert y==2_813_132 and v==790_062
        assert min(x+1-3*p for p in pband)>=2048 and max_n<=x+h
        assert log_iv(2048)[0]*10>76*B and log_iv(1024)[0]*10>69*B
        assert log_iv(max_n)[1]*10<93*B and log_iv(2048)[1]*10<77*B
        ratio=Q(y*(76*69)**2,v*(93*77)**2)
        assert ratio>Q("1.90944")
        print(f"  stripped-lhs={y} stripped-max={v} max_contributing_block_n={max_n} "
              f"coarse-log-ratio>{fmt(ratio)}")
    if label == "long-script":
        assert 10**5 * lhs_lo > 445120 * max(ru)
        assert 10**5 * even_lo > 396254 * max(ru)
        assert 10**5 * h * lhs_lo > 559839 * sum(ru)
    if label in {"scale-left", "scale-right"}:
        assert 100000*h*lhs_lo > (123554 if label == "scale-left" else 126596) * sum(ru)
    print("  uncorrected inequality:", expected, "corrected inequality: verified", flush=True)


def main():
    audit("fixed",256,16,range(2,256//3),"pass")
    audit("short",8192,2048,range(2,4),"counterexample")
    audit("long-left",8192,6144,range(2,4),"counterexample")
    audit("long-right",8192,6144,range(3,5),"counterexample")
    audit("long-script",8192,6144,range(2,8192//3),"counterexample")
    audit("scale-left",8192,6144,range(8,16),"mean-only")
    audit("scale-right",8192,6144,range(9,17),"mean-only")
    print("PASS: frozen instance intact; 4 violations for every shift; 2 additional violations of the mean.")


if __name__=="__main__":
    main()

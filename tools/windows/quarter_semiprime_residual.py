"""Integer convolution certificates on the original million even centers (no sign sum)."""
from hashlib import sha256
from math import isqrt
import numpy as np
from double_semiprime_interval import LEFT, RIGHT, MOD, root_powers, transform

BLOCK = 1 << 15  # storage tiling for the physical central window only
KEYS = ("P", "R5", "B", "Eother", "R4", "R3upper", "Bdistinct", "Hsure", "Hpossible", "Triple")


def masks():
    end = 2*RIGHT//3
    spf = np.arange(end+1, dtype=np.int32)
    for p in range(isqrt(end), 1, -1):
        # The final assignment at each composite is its least prime divisor.
        spf[p*p::p] = p
    odd = np.arange(1, end+1, 2, dtype=np.int32)
    a = spf[odd]
    b = odd//a
    other = b//spf[b]
    last = other//spf[other]
    prime = (a == odd) & (odd > 1)
    semi = (b > 1) & (spf[b] == b)
    triple = (other > 1) & (spf[other] == other)
    four = (last > 1) & (spf[last] == last)
    assert 53**4 < LEFT <= RIGHT < 59**4 and 23**5 < LEFT <= RIGHT < 29**5
    assert 211**3 < LEFT < 223**3 <= 227**3 < RIGHT < 229**3
    band = semi & (a >= 59)
    distinct = band & (a < b)
    data = dict(P=prime, R5=(a >= 29), B=band, Eother=(semi | four) & (a >= 29) & ~band,
                R4=(a >= 59), R3upper=(a >= 223), Bdistinct=distinct,
                Hsure=distinct & (a >= 229), Hpossible=distinct & (a >= 223),
                Triple=triple & (a >= 29))
    return data, spf


def spectral_blocks(data):
    n = 2*BLOCK
    roots = root_powers(n)
    first = (LEFT//3//2)//BLOCK
    last = (len(data["P"])-1)//BLOCK
    spectra = {}
    for i in range(first, last+1):
        spectra[i] = {}
        for key in KEYS:
            x = np.zeros(n, dtype=np.int64)
            piece = data[key][i*BLOCK:(i+1)*BLOCK]
            x[:len(piece)] = piece
            transform(x, roots)
            spectra[i][key] = x
    return spectra, roots


def bounds(data):
    spectra, roots = spectral_blocks(data)
    inverse = np.r_[1, MOD-roots[:0:-1]]
    res = np.zeros((5, (RIGHT-LEFT)//2+1), dtype=np.int64)
    start, stop = LEFT//2-1, RIGHT//2-1
    for k in range(start//BLOCK-1, stop//BLOCK+1):
        series = np.zeros((5, 2*BLOCK), dtype=np.int64)
        for i, row in spectra.items():
            j = k-i
            if j not in spectra:
                continue
            col = spectra[j]
            t0, s0 = 2*i*BLOCK+1, 2*j*BLOCK+1
            t1, s1 = t0+2*(BLOCK-1), s0+2*(BLOCK-1)
            if t0 >= 2*s1 or s0 >= 2*t1:
                continue
            series[0] += (row["B"]*col["R4"] + row["Eother"]*col["R3upper"]) % MOD
            series[4] += row["Triple"]*col["R3upper"] % MOD
            if t1 >= 2*s0 or s1 >= 2*t0:
                continue
            series[1] += row["P"]*col["R5"] % MOD
            series[2] += row["Hsure"]*col["Hsure"] % MOD
            series[3] += (row["Bdistinct"]*col["Bdistinct"] -
                          row["Hpossible"]*col["Hpossible"]) % MOD
        offset = k*BLOCK
        lo, hi = max(start,offset), min(stop+1,offset+2*BLOCK)
        if lo >= hi:
            continue
        for y, dest in zip(series, res, strict=True):
            y %= MOD
            transform(y, inverse, inverse=True)
            dest[lo-start:hi-start] += y[lo-offset:hi-offset]
    # For each target each coefficient counts a subset of at most N integers;
    # the two source types in the first row are disjoint.
    assert RIGHT < MOD and np.all((0 <= res) & (res <= RIGHT))
    return res


def shared_factor_cost(spf):
    # If p divides both products, the other prime factors sum to N/p.
    n = RIGHT//59
    grid = np.arange(n+1)
    primes = (grid >= 2) & (spf[:n+1] == grid)
    # Retain the original central window on the two remaining prime factors.
    # This majorant also handles a prime dividing N in two different slots.
    factors = np.flatnonzero(primes & (grid >= 59))
    x = np.zeros(n+1,dtype=np.int64)
    for m in range(4,n+1,2):
        lo,hi = factors.searchsorted([m//3+1,(2*m+2)//3])
        x[m] = np.count_nonzero(primes[m-factors[lo:hi]] & (m-factors[lo:hi]>=59))
    total = np.zeros((RIGHT-LEFT)//2+1, dtype=np.int64)
    high = np.zeros_like(total)
    for p in np.flatnonzero(primes):
        p = int(p)
        if p < 59 or p > (2*RIGHT//3)//59:
            continue
        i = (-LEFT//2) % p
        if i < len(total):
            # x counts ordered central prime pairs for the reduced sum N/p.
            term = x[(LEFT+2*i)//p:RIGHT//p+1:2]
            total[i::p] += term
            if p >= 229:
                high[i::p] += term
    return total, high


def direct(n, data):
    t = np.arange(n//3+1, (2*n+2)//3)
    t = t[t % 2 == 1]
    s = n-t
    a, b = (t-1)//2, (s-1)//2
    band, h = data["Bdistinct"], data["Hsure"]
    allowed = band[a] & band[b] & (np.gcd(t,s)==1)
    low = ~data["Hpossible"][a] | ~data["Hpossible"][b]
    groups = [np.count_nonzero(allowed & h[a] & h[b]),np.count_nonzero(allowed & low)]
    ordinary = np.count_nonzero(data["B"][a] & data["R4"][b])
    ordinary += np.count_nonzero(data["Eother"][a] & data["R3upper"][b])
    mass = np.count_nonzero(data["P"][a] & data["R5"][b])
    triple_upper = np.count_nonzero(data["Triple"][a] & data["R3upper"][b])
    return ordinary, mass, *groups, triple_upper


def verify():
    data, spf = masks()
    upper, mass, high, low, triple = bounds(data)
    shared, shared_high = shared_factor_cost(spf)
    # Independent lower bounds. The union needs to pay the shared factor at most once.
    g1 = np.maximum(high-shared_high,0)
    g2 = np.maximum(low-shared,0)
    union = np.maximum(g1+g2,high+low-shared)
    signed = 2*(upper-union)-mass
    assert min(mass)>0 and min(g1)>0 and min(g2)>0
    margin = 2*mass-5*signed
    for col in [g1,g2,union,margin]:
        i=int(np.argmin(col))
        print("minimum and center",int(col[i]),LEFT+2*i,flush=True)
    for i in sorted({0,len(mass)-1,int(np.argmin(g1)),int(np.argmin(g2)),int(np.argmin(margin))}):
        u,m,h,l,c3=direct(LEFT+2*i,data)
        assert u<=upper[i] and m>=mass[i] and h>=g1[i] and l>=g2[i] and h+l>=union[i] and c3<=triple[i]
        print("direct",LEFT+2*i,u,m,h,l,c3,flush=True)
    # The sought inequality is 10*(upper-union) <= (7-5 eta)*mass.
    numer = 7*mass-10*(upper-union)
    ratio_floor = np.floor_divide(10000*numer,5*mass)
    i = int(np.argmin(ratio_floor))
    print("uniform eta lower (units 1/10000)",int(ratio_floor[i]),LEFT+2*i,
          "U,M,groups,union",*(int(v[i]) for v in (upper,mass,g1,g2,union)),flush=True)
    assert len(mass)==1_000_001 and int(g1.min())>=6060 and int(g2.min())>=9922
    assert int(union.min())>=16560 and np.all(10000*numer >= 386*5*mass)
    prime_lower = mass - (upper-union) - triple
    i = int(np.argmin(prime_lower))
    j = int(np.argmax((10000*triple + mass-1)//mass))
    print("central ordered prime lower",int(prime_lower[i]),LEFT+2*i,
          "triple upper ratio (units 1/10000)",int((10000*triple[j]+mass[j]-1)//mass[j]),LEFT+2*j)
    assert prime_lower.min()>=7212 and np.all(10000*triple<=2009*mass)
    for col in (upper,mass,g1,g2,union,triple,prime_lower):
        print(sha256(col.astype("<u4").tobytes()).hexdigest())
    return int(ratio_floor[i])


if __name__ == "__main__":
    verify()

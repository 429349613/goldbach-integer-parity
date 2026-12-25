"""Local scout replay. Pure integer products and rational log bounds, Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, prod
from sys import version_info

SCALE = 10**17
HALF = Q(1, 2)
CASES = {
    # D, T, P, B in log-prime coordinates, two factors, three, repeats, first
    1048582: (122295, 2294, 715, {3: 64, 5: 34}, 1452, 214, 28, (350219,43,109,149)),
    1499994: (165499, 6339, 1652, {5: 96}, 4107, 704, 91, (500257,47,89,239)),
    2000066: (211048, 4047, 1036, {3: -18, 5: 1}, 2620, 441, 51, (668509,41,47,691)),
}

@cache
def log_bounds(x):
    # log(x) = sum u^j/j, u = 1-1/x. Positive tail for x>1.
    x = Q(x)
    assert 1 <= x <= 3
    u = 1 - 1/x
    t = 160
    lower = Q(0)
    for j in range(t, 0, -1):
        lower = u*(lower + Q(1,j))
    return lower, lower + u**(t+1)*x/(t+1)

def enclosure(pair):
    lo, hi = pair
    assert lo < hi
    a = lo*SCALE
    b = hi*SCALE
    return a.__floor__(), b.__ceil__()

def constants():
    den = log_bounds(2)
    theta = Q(169,200)
    assert 16*log_bounds(3)[1] < 18
    for h, want in [(Q(787593556118405,10**15), 99999999999999600),
                    (Q(787593556118406,10**15), 100000000000000392),
                    (theta, 138826918228534769)]:
        # Use the difference f(s) - integral via the original s, a and z.
        s, a = 4*h, 4*h-2
        f = log_bounds(s-1)
        bound = tuple(2*((4-s)*f[i]/s + log_bounds(a)[i])/den[1-i] for i in range(2))
        assert enclosure(bound) == (want, want+1)
        print('theta', h, 'K* x 1e17', enclosure(bound))
    # Integrate (1-u)/(u*(theta-u)) by two partial fractions.
    R = log_bounds((theta-Q(1,4))/(theta-HALF))
    sw = tuple(2*(den[i]/theta+(1/theta-1)*R[i])/den[1-i] for i in range(2))
    assert enclosure(sw) == (265532653849021311,265532653849021312)
    print('Ksw x 1e17', enclosure(sw))
    for h,z,k,c,margin in [
        (Q(3,4),Q(1,5),Q(1023,1000),Q(23,252),39),
        (theta,Q(17,80),Q(303,200),Q(156035,4280668),6),
        (Q(373,500),Q(19,100),Q(1),Q(3894040,27988691),97)]:
        assert Q(1,6)<z<Q(1,4) and 2<h/z<=4 and HALF+z<h<1
        # Exact integral of t times the secant at w=2z+t.
        f0 = (1-2*z)/((h-2*z)*z)
        f1 = HALF/((h-HALF)*(HALF-z))
        width = HALF-2*z
        slope = (f1-f0)/width
        cost = (f0*width**2/2 + slope*width**3/3)/(2*z)
        assert c == cost
        a,b,d = map(log_bounds, ((h-z)/z, (h-HALF)/z, HALF/z))
        net = tuple((1/h-1)*a[i]+b[i]-cost-k*d[1-i]/2 for i in range(2))
        assert net[0] > Q(margin,100000)
        print('extension', h, z, k, 'C*', cost, 'net x 1e17', enclosure(net))

TRIAL = []
for r in range(2, isqrt(max(CASES))+1):
    if all(r % t for t in TRIAL if t*t<=r):
        TRIAL.append(r)

def factors(x):
    out = []
    for t in TRIAL:
        if t*t>x:
            break
        while x%t == 0:
            out.append(t)
            x //= t
    if x>1:
        out.append(x)
    return out

def local_check(N,m):
    assert N%2 == 0 and N%m
    primes = [t for t in TRIAL if t<=max(97,m)]
    C = prod((1-Q(1,(t-1)**2))*(Q(t-1,t-2) if N%t==0 else 1)
             for t in primes if t>2)
    product = prod(Q(t,t-1) if N*m%t==0 else 1-Q(1,(t-1)**2) for t in primes)
    assert product == 2*C*Q(m-1,m-2)
    assert product != 2*C/(1-Q(1,(m-1)**2))
    print('Euler local test',N,m,'ratio to 2C',product/(2*C),'omission rejected')

def divisors(fs):
    ds = [1]
    for t,k in Counter(fs).items():
        ds = [u*t**j for u in ds for j in range(k+1)]
    return ds

def mu(fs):
    return 0 if len(fs)!=len(set(fs)) else (-1)**len(fs)

def cutoff(N, num):
    lhs = N**num
    lo, hi = 0, N
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**200<=lhs:
            lo=mid
        else:
            hi=mid
    assert lo**200<=lhs<(lo+1)**200
    return lo

def in_band(m,N):
    return m**4>N and m*m<N

def large(q,N):
    return q*q>N

def replay(N):
    D, e_max = cutoff(N,169), cutoff(N,31)
    B, counts, faults = Counter(), Counter(), {}
    first = None
    for p in range(N//3+1, (2*N-1)//3+1):
        if len(factors(p)) != 1:
            continue
        assert N<3*p<2*N
        if gcd(p,N)>1:
            assert 2*p == N
            counts['diagonal'] += 1
            continue
        n = N-p
        assert gcd(n,N)==1
        fs = factors(n)
        assert prod(fs)==n
        counts['source'] += 1
        rough = fs[0]**4 > N
        ms = {m for m in fs if in_band(m,N)}
        # exp(L*W_n), computed by removing the original medium factors.
        w = n//prod(t for t in fs if t*t<=N) if rough and mu(fs) else 1
        prime = n if len(fs)==1 and n*n>N else 1
        if len(fs)==1 and n*n<=N:
            counts['small_prime'] += 1
        T = hard = powers = 1
        for m in ms:
            k = n//m
            ks = factors(k)
            if len(ks)==1 and large(k,N):
                T *= k
                counts['T'] += 1
            elif len(ks)==1:
                hard *= k
                counts['hard'] += 1
            elif len(set(ks))==1:
                powers *= ks[0]
                counts['powers'] += 1
        assert w==prime*T, (N,p,'W')
        if prime>1:
            counts['prime'] += 1
        if N in CASES and rough and fs[0]**8<=N**3:
            assert (n//fs[0])**2>N and len(fs) in (2,3)
            if len(fs)==2:
                assert T==n//fs[0]
                counts['two'] += 1
            else:
                assert fs[-1]**2<N and T==1
                counts['three'] += 1
                counts['repeat'] += int(not mu(fs))
                if first is None:
                    first = (p,*fs)
        if not ms:
            continue
        # Form exp(A_n + U_n) as separate integer numerator and denominator.
        a_num = a_den = u_num = u_den = 1
        for h in divisors(fs):
            e = n//h
            if e == 1:
                continue
            for m in ms:
                if h%m:
                    continue
                d = h//m
                if h>D and d%m:
                    continue
                coeff = mu(factors(d))
                if h<=D:
                    if coeff>0:
                        a_num *= e
                    elif coeff<0:
                        a_den *= e
                elif coeff>0:
                    u_num *= e
                elif coeff<0:
                    u_den *= e
        # Independently sweep e; no reference to the h divisors used above.
        b_num = b_den = single_num = single_den = 1
        for e in range(2,e_max+1):
            if n%e or n//e<=D:
                continue
            h = n//e
            hs = factors(h)
            tags = {m for m in hs if m**4>N and m*m<N}
            assert tags==ms and e**4<N and not rough
            sign = mu(hs)
            if not sign:
                continue
            if sign>0:
                b_num *= e**len(tags)
                single_num *= e
            else:
                b_den *= e**len(tags)
                single_den *= e
            for t in factors(e):
                B[t] += sign*len(tags)
        rhs = T*hard*powers
        left = a_num*u_num*b_den
        right = a_den*u_den*b_num*rhs
        assert left==right, (N,p,'A-B+U')
        # Rejected mutations. Each witness is a true-source prime p.
        bad = {
            '+B': a_num*u_num*b_num != a_den*u_den*b_den*rhs,
            'one_tag': a_num*u_num*single_den != a_den*u_den*single_num*rhs,
            'omit_U': a_num*b_den != a_den*b_num*rhs,
            'omit_powers': left != a_den*u_den*b_num*T*hard,
            'omit_hard': left != a_den*u_den*b_num*T*powers,
        }
        for key,failed in bad.items():
            if failed:
                faults.setdefault(key,p)
    assert counts['diagonal']==int(len(factors(N//2))==1)
    if N in CASES:
        B = {k:v for k,v in sorted(B.items()) if v}
        check = (D,counts['T'],counts['hard']+counts['powers'],B,
                 counts['two'],counts['three'],counts['repeat'],first)
        assert check == CASES[N], (N,check)
        print('N',N,'D',D,'B',B,'counts',dict(sorted(counts.items())))
        print('first triple',first,'rejected mutations p',dict(sorted(faults.items())))
        assert set(faults) == {'+B','one_tag','omit_U','omit_powers','omit_hard'}
    return counts,faults

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    print('Python', '.'.join(map(str,version_info[:3])))
    constants()
    assert not in_band(2,16) and not in_band(2,4) and in_band(2,8)
    assert not large(2,4) and large(3,8)
    assert replay(4)[0]==Counter(diagonal=1) and replay(6)[0]==Counter(diagonal=1)
    assert replay(8)[0]==Counter(source=2,prime=2)
    print('endpoint predicates and N=4,6,8 passed')
    small = Counter()
    for N in range(4,258,2):
        small.update(replay(N)[0])
    assert small['small_prime']==0 and small['diagonal']
    print('small N 4..256 step 2',dict(sorted(small.items())))
    rejected = set()
    for N in CASES:
        local_check(N,CASES[N][-1][1])
        rejected.update(replay(N)[1])
    assert rejected == {'+B','one_tag','omit_U','omit_powers','omit_hard'}, rejected
    print('PASS: finite arithmetic only')

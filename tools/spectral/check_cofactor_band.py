"""Check the cofactor kernel on fixed sums. Floating diagnostics are not the proof."""
from collections import Counter
from cmath import exp
from math import fsum, gcd, log, sin, isqrt


def factors(m):
    fac = Counter()
    d = 2
    while d*d <= m:
        while not m % d:
            fac[d] += 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] += 1
    return fac


def kernel(x):
    if x == 0:
        return 1.0
    return (1 - (x/log(3))**2) * (sin(x)/x)**6


def rows(m):
    return [(m//p, k*log(p)/log(m)) for p,k in factors(m).items()]


def phase(m, t):
    return 1 + sum(w * (exp(1j*t*log(a))-1) for a,w in rows(m) if a > 1)


def isprime(m):
    return m >= 2 and all(m % p for p in range(2, isqrt(m)+1))


def atom(m, n):
    data = [(a*b, u*v) for a,u in rows(m) for b,v in rows(n)]
    assert abs(fsum(w for _, w in data)-1) < 1e-13
    assert all(k == 1 or k >= 3 for k,_ in data)
    t = 1.625
    val = sum(exp(1j*t*log(k))*w for k,w in data)
    assert abs(phase(m,t)*phase(n,t)-val) < 1e-12
    actual = int(isprime(m) and isprime(n))
    assert abs(fsum(w for k,w in data if k==1)-actual) < 1e-13
    z = fsum(w*kernel(log(k)) for k,w in data)
    assert actual-4/27 <= z <= actual+1e-13
    return z


def full(N):
    D = []
    direct = coprime = 0
    for m in range(N//3+1, (2*N+2)//3):
        n = N-m
        good = isprime(m) and isprime(n)
        direct += good
        if gcd(m,N)==1:
            D.append(atom(m,n))
            coprime += good
    assert direct == coprime + isprime(N//2)
    print(N, len(D), direct, coprime, round(fsum(D),6))


def pairs(N, vals, q):
    Q0,Q1,x,T0,T1,E0,E1,y = vals
    assert all(3*v>N and 3*v<2*N and gcd(N,v)==1 and isprime(N-v) for v in vals)
    assert list(map(isprime,vals)) == [False,False,True,False,False,False,False,False]
    assert Q0<x<Q1 and T0<x<T1 and E0<y<E1 and 1<x<q**4
    values = {m: atom(m,N-m) for m in vals}
    def mix(a,b,m):
        u = log(b/m)/log(b/a)
        return u*values[a]+(1-u)*values[b]
    c = log(x)/(2*log(q))
    A = values[x]+2*mix(E0,E1,y)
    repl = mix(Q0,Q1,x)/6+5*mix(T0,T1,x)/6+c*values[y]+(2-c)*mix(E0,E1,y)
    assert A >= 19/27 and repl <= 0
    print(N, 'reference',round(A,8),'replacement',round(repl,8))


if __name__ == '__main__':
    print('N units R R_star D')
    for N in [46, 846, 1458, 2310, 65538, 81914, 112514]:
        full(N)
    pairs(10**10,[4735950701,5609828153,5172889433,4000000053,5900000253,
                  4000003161,5900008191,5173128563],1597)
    pairs(10**11,[43978395533,56444712377,50211554207,40000001727,59000000493,
                  40000008279,59000003139,50212102979],3313)
    print('PASS finite checks. Exact separation uses the analytic bound, not rounding.')

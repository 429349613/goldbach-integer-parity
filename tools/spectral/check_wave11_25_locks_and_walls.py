"""IP-39. Offline finite checks only, Python 3.12+ standard library."""

if not __debug__:
    raise RuntimeError("Assertions are required for these certificates.")


def early_obstructions():
    """Eight early obstructions in six groups, by 429349613."""

    from collections import Counter
    from fractions import Fraction as F
    from itertools import product
    from math import gcd, isclose, isqrt, log


    def factor(n):
        result = Counter()
        for d in range(2, isqrt(n) + 1):
            while n % d == 0:
                result[d] += 1
                n //= d
        if n > 1:
            result[n] += 1
        return result


    def prime(n):
        return factor(n) == {n: 1}


    def mangoldt(n):
        powers = factor(n)
        return log(next(iter(powers))) if len(powers) == 1 else 0.0


    def fourth(matrix):
        return sum(sum(x*y for x, y in zip(a, b))**2 for a, b in product(matrix, repeat=2))


    def check_sps4():
        for p in (43, 127, 991):
            n = 2*p
            squares = {j*j % p for j in range(1, p)}

            def chi(x):
                return 0 if not x % p else (1 if x % p in squares else -1)

            def f(x):
                return (1 + chi(x)) * mangoldt(x) if gcd(x, n) == 1 else 0

            assert prime(p) and chi(-1) == -1
            assert sum(f(x) * f(n-x) for x in range(1, n)) == 0
            rows = list(range(3, isqrt(n)+1, 2))
            true = [[mangoldt(n-a*b) for b in rows] for a in rows]
            diff = [[f(n-a*b)-x for b, x in zip(rows, row)] for a, row in zip(rows, true)]
            for a, b in product(rows, repeat=2):
                assert chi(n-a*b) == -chi(a)*chi(b)
            assert fourth(diff) == fourth(true) > 0
            # Same nonzero centering on both matrices.
            r0, r1 = [[[w(n-a*b)-2 for b in rows] for a in rows] for w in (mangoldt, f)]
            assert 16 * max(fourth(r0), fourth(r1)) >= fourth(true)


    def check_bohr_and_determinant():
        n = 90
        coeff = Counter()
        for m in range(1, n):
            for u in range(1, m+1):
                if m % u == 0:
                    for v in range(1, n-m+1):
                        if (n-m) % v == 0:
                            coeff[u*v] += mangoldt(m//u) * mangoldt((n-m)//v)
        assert isclose(coeff[1], sum(mangoldt(m)*mangoldt(n-m) for m in range(1, n)), rel_tol=1e-13)
        signs = [(-1)**sum(e for p, e in factor(m).items() if p > 5) for m in range(1, n)]
        for a, b in product((7, 11, 13), repeat=2):
            for u, v in product(range(1, 6), repeat=2):
                assert signs[u*a-1]*signs[v*b-1] == signs[u*v-1] == 1

        f = [int(prime(m) and m % 2) for m in range(1, n)]
        d = [int(gcd(m, 30) == 1) for m in range(1, n)]

        def reflected(x, y):
            return sum(a*b for a, b in zip(x, reversed(y)))

        x, y, z = reflected(f, f), reflected(f, d), reflected(d, d)
        assert y*z > 0
        residual = [a-F(y, z)*b for a, b in zip(f, d)]
        assert z*reflected(residual, residual) == x*z-y*y


    def check_ostrowski_and_sos():
        assert 12 == 5 + 7 and all(prime(t) for t in (5, 7))
        for p in (3, 5, 7, 11, 13, 17):
            n = p*p+p
            assert isqrt(n) == p and p < n//2 and factor(n-p) == {p: 2}
        empty = [n for n in range(10, 100, 2) if not prime(n//2)
                 and not any(prime(p) and n % p for p in range(2, isqrt(n)+1))]
        assert empty == [12, 18, 24, 30]
        for cutoff in (1, 2, 3, 5):
            rough = [m for m in range(2, 100) if min(factor(m)) > cutoff]
            for m in rough:
                valuations = Counter()
                for d in rough:
                    if m % d == 0 and len(factor(d)) == 1:
                        valuations[next(iter(factor(d)))] += 1
                assert valuations == factor(m)
        assert 9 + 17 == 26 and not prime(9) and mangoldt(9)*mangoldt(17) > 0


    def check_split():
        for p in (3, 5, 7, 11, 13, 17, 19):
            squares = {x*x % p for x in range(1, p)}
            for r in (3, 5, 7, 11):
                char = 0 if r == p else (1 if r % p in squares else -1)
                if p == r:
                    assert F(1 + char, 2) == F(1, 2) and r % p not in squares
                else:
                    assert (1+char) == 2*int(r % p in squares)
        assert 3 % 5 not in {x*x % 5 for x in range(5)}
        assert 3 not in {x*x % 25 for x in range(25)}
        assert (-1)**factor(25)[5] == 1
        for n in (18, 30, 42, 66, 2310):
            assert all(not (a % 12 in (1, 11) and (n-a) % 12 in (1, 11))
                       for a in range(1, n, 2) if a % 3)


    def check_warti():
        n = 36
        w = [int(prime(a)) for a in range(n)]
        start = w.copy()
        for a in range(1, n//2):
            if w[a] and w[n-a]:
                w[a] += w[n-a]
                w[n-a] = 0
        diff = [x-y for x, y in zip(w, start)]
        assert sum(w) == sum(start)
        assert sum(w[a]*w[n-a] for a in range(1, n)) == 0
        assert all(diff[a] == -diff[n-a] for a in range(1, n))
        for q in range(2, 32):
            good = [a for a in range(q) if gcd(a*(n-a), q) == 1]
            values = {r: sum(diff[r::q]) for r in good}
            assert sum(values.values()) == 0
            assert sum(values[a]*values[(n-a) % q] for a in good) == -sum(t*t for t in values.values())
        for a, b in product(range(1, 6), repeat=2):
            p = F(a, a+b)
            assert p*b-(1-p)*a == 0 and p*b*b+(1-p)*a*a == a*b
        for modulus in (1, 2, 6):
            for stop in (2, 5):
                cut = sum(mangoldt(d) for d in range(2, stop+1))
                for delta in range(2-n, n-1):
                    if delta % modulus:
                        continue
                    x = abs(delta)//modulus
                    small = sum(mangoldt(d) for d in range(2, stop+1) if not x % d)
                    large = sum(mangoldt(d) for d in range(stop+1, x+1) if not x % d)
                    assert isclose(small+large, log(x) if x else cut, abs_tol=1e-12)


    def check_occgb():
        for n in range(6, 80, 2):
            target = sum(mangoldt(a)*mangoldt(n-a) for a in range(2, n-1) if gcd(a, n) == 1)
            terms = [(a, u, v, mangoldt(a//u)*mangoldt((n-a)//v))
                     for a in range(2, n-1) if gcd(a, n) == 1
                     for u in range(1, a) if a % u == 0
                     for v in range(1, n-a) if (n-a) % v == 0]
            for q in (3, 41, 83):
                total = sum(c*(int((u-v) % q == 0)-int((u+v) % q == 0))
                            for _, u, v, c in terms if u*v % q)
                if q > n/2:
                    assert isclose(target, total, abs_tol=1e-10)
                if (n, q) == (22, 3):
                    assert isclose(target-total, 2*log(7)*log(3))
        for x, y in product(range(10), repeat=2):
            def residual(a, b):
                return a*b - a**3 - b**3
            assert residual(x+5, y+5)-residual(x+5, y)-residual(x, y+5)+residual(x, y) == 25


    def main():
        check_sps4()
        check_bohr_and_determinant()
        check_ostrowski_and_sos()
        check_split()
        check_warti()
        check_occgb()
        print("Early obstructions: eight sections in six finite check groups passed", flush=True)

    main()


def later_obstructions():
    """Counterexamples and finite identities for the late obstruction card."""
    from fractions import Fraction as Q
    from math import gcd, log, exp, isqrt
    from cmath import exp as ce
    from math import tau
    from collections import Counter


    def stability():
        bound=646646
        sp=[0]*bound
        sf=bytearray(bound)
        for p in range(2,bound):
            if sp[p]:
                continue
            for k in range(p,bound,p):
                sp[k]=p
                sf[k]+=1
            for k in range(p*p,bound,p*p):
                sf[k]=64
        def expo(n):
            a=[]
            while n>1:
                p=sp[n]
                e=0
                while n%p==0:
                    n//=p
                    e+=1
                a.append(e)
            return tuple(sorted(a))
        def poly(n,squarefree):
            counts=Counter()
            for a in range(2,n-1):
                b=n-a
                if gcd(a*b,30)!=1:
                    continue
                if squarefree and max(sf[a],sf[b])>=64:
                    continue
                counts[expo(a)+expo(b)]+=1
            c=Counter()
            for exps,count in counts.items():
                v=[Q(count)]
                for e in exps:
                    for j in range(e):
                        v=[(x*j+y)/Q(j+1) for x,y in zip(v+[0],[0]+v)]
                for i,t in enumerate(v[2:]):
                    c[i]+=t
            return [c[j] for j in range(max(c)+1)]
        assert poly(210,True)==[38,6,4] and 6**2 < 38*4
        for n,squarefree,expected in [(646646,True,[1,2,246,826]),
                                       (300000,False,[Q(1,2160),Q(1,120),Q(2797,360),Q(116929,360)])]:
            p=poly(n,squarefree)[::-1]
            assert p[:4]==expected
            a,b,c,d=p[:4]
            assert b*c-a*d<0
            print('DLG',n,'Hurwitz minor',b*c-a*d,flush=True)
        for i in range(1,21):
            x=1+Q(i,60)
            for j in range(21):
                assert (x+j)**2-(j+1)*(x*x+j)==-j*(x-1)**2
        # A nonzero displacement in the character sum remains even after mass balancing.
        for n in (206,512,2048,10000,50000):
            if n%3==0:
                continue
            p=[k for k in range(5,n) if sp[k]==k]
            lost=[k for k in p if k<n-k and n-k>=5 and sp[n-k]==n-k]
            assert lost and all((k+n)%3==0 for k in lost)
            def chi(k):
                return 1 if k%3==1 else -1
            tot=sum(map(log,p))
            d=sum(map(log,lost))
            rem=set(p)-set(lost)
            old=sum(log(k)*chi(k) for k in p)
            new=sum(log(k)*chi(k) for k in rem)*tot/(tot-d)
            assert abs(new-old-d*(old+chi(n)*tot)/(tot-d))<1e-8


    def transforms():
        # The unit restriction may prevent all wrap even when M < N-1.
        for k in (1, 5, 7, 11, 19, 101):
            p, w = 3, 2*k
            M, N = p*w, p*w+4
            assert gcd(p, w*N) == 1 and M < N-1
            allowed = {a for a in range(1, N) if gcd(a, M) == 1}
            assert not any(t-a in allowed for a in allowed for t in (N-M, N+M))
            assert any(N-a in allowed for a in allowed)
        for n in (50,70):
            for p in (7,11,13):
                M=6*p
                A=[a for a in range(1,n) if gcd(a,M)==1]
                def e(x):
                    return ce(1j*tau*(x%M)/M)
                target=sum((a+b-n)%M==0 for a in A for b in A)
                fourier=sum(sum(e(a*h) for a in A)**2*e(-n*h) for h in range(M))/M
                assert abs(fourier-target)<1e-8
                if M>=n-1:
                    assert target==sum(n-a in A for a in A)
            a=[1,3,6]
            b=[1,3,n-1]
            def fourth(x):
                return sum(u+v==r+s and u*u+v*v==r*r+s*s for u in x for v in x for r in x for s in x)
            assert fourth(a)==fourth(b)==15
            assert not any(n-i in a for i in a) and sum(n-i in b for i in b)==2
            t1=9*n*n/96
            for u in range((n+3)//4,3*n//4+1):
                for v in range((n+3)//4,3*n//4+1):
                    m=u*v
                    j=m-6
                    if j>=n*n/16:
                        z=t1*log(m/j)
                        assert z>1 and 4*exp(-7.5*z*z)<0.0023
        def haar(q,l):
            phi=sum(gcd(r,q)==1 for r in range(q))
            n=6*l*q
            def f(i):
                return int(0<i<n and gcd(i,q)==1)
            D=sum(sum(f(x+i*q)-f(x+(l+i)*q) for i in range(l))**2 for x in range(-2*l*q,n))
            return Q(D*q*q,4*l*l*phi*phi),Q(q*q,phi)*(Q(l,3)+Q(1,6*l))
        for q in (2,6,30):
            for l in (1,2,4,8,16):
                a,b=haar(q,l)
                assert a==b
        # PHI: the sign is unchanged for equal exponent parity, not just primes.
        def sign(m):
            value = 1
            for p in range(2, isqrt(m)+1):
                while m % p == 0:
                    value = -value
                    m //= p
            return -value if m > 1 else value

        for a in range(1, 7):
            for b in range(1, 7):
                for k, ell in ((1, 1), (5, 7), (9, 11)):
                    actual = 1 - sign(k*3**a)*sign(ell*5**b)
                    predicted = 1 - sign(k)*sign(ell)
                    assert (actual == predicted) == ((a+b) % 2 == 0)
        assert 1-sign(4)*sign(16) == 0
        # PHI-DFLOW: compare primitive local geometric sums at positive real exponents.
        for p in (3,5,7,11,101):
            a,b=Q(1,p*p),Q(1,p**3)
            k=Q(p-1,p-2)
            lhs=1+k*sum((-a)**i+(-b)**i for i in range(1,31))
            rhs=1-k*(a/(1+a)+b/(1+b))
            assert abs(lhs-rhs)<3*a**31
            assert 1-k*a/(1+a) == (1-a/(p-2))/(1+a)
        for z in (31,61,127):
            primes=[k for k in range(2,z+1) if all(k%d for d in range(2,k))]
            N=1
            for p in primes:
                N*=p
            assert all(gcd(k,N)>1 for k in range(2,z+1))
            assert sum(exp(-k/z**0.5) for k in range(z+1,5000))<z**0.5*exp(-z**0.5)
        for u in range(2,56):
            for v in range(1,65):
                if gcd(u,v)==1:
                    assert (u+v)*pow(v,-1,u)%u==1
        print('JMRN no-wrap, PWTA, drift, Haar, character bias, PHI exponent parity and W8 passed', flush=True)

    stability()
    transforms()


def spectral_and_deletion():
    """IP-39. Independent Hecke algebra, probability and lock checks by 429349613."""

    from fractions import Fraction
    from functools import cache
    from math import comb, factorial, gcd, isqrt


    def _hdst_pi():
        def atan(d):
            return sum(Fraction((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(64))

        approx = 16*atan(5) - 4*atan(239)
        err = Fraction(20, 5**129)
        assert int((approx-err)*_HDST_UNIT) == int((approx+err)*_HDST_UNIT)
        return int(approx*_HDST_UNIT)


    _HDST_UNIT = 10**65
    _HDST_PI = _hdst_pi()


    def _hdst_st():
        # X = 4*Beta(1/2,3/2). Its raw moments are the Catalan numbers.
        def cat(n):
            return comb(2*n, n)//(n+1)

        def moment(n, r, s):
            return Fraction(sum(
                comb(n, i)*comb(n-i, j)*6**(n-i-j)*(-1)**(i+j)
                * cat(n+i)**r * cat(n+j)**s
                for i in range(n+1) for j in range(n-i+1)), 2**n)

        assert [moment(n, 1, 2) for n in (1, 2, 3)] == [0, Fraction(73, 2), -3675]
        assert moment(1, 1, 1) == 1 and moment(1, 2, 2) == -1
        pi = Fraction(_HDST_PI, _HDST_UNIT)
        pi_hi = pi + Fraction(1, _HDST_UNIT)

        # P(X + YZ < 6), using the positive density expansion near YZ = 16.
        n = 180
        mu = [Fraction(1)]
        for i in range(n+2):
            mu.append(((Fraction(11, 8)+Fraction(3*i, 2))*mu[i]
                       - Fraction(35*i, 64)*mu[i-1])/(i+2))
        assert mu[1] == Fraction(11, 16)
        a = b = 1
        aseq, bseq = [], []
        mass = 0
        for i in range(n):
            aseq.append(a)
            bseq.append(b)
            coeff = sum(x*y for x, y in zip(aseq, reversed(bseq)))
            mass += mu[i+3]*coeff/(i+3)
            a *= Fraction((2*i+3)**2, 4*(i+3)*(i+1))
            b *= Fraction(2*i+1, 2*i+2)
        lo = 1 - (mass + 8*Fraction(7, 8)**(n+3))/(2*pi)
        hi = 1 - mass/(2*pi_hi)
        assert Fraction(95092525, 10**8) < lo < hi < Fraction(95092526, 10**8)

        # P(XY + ZW < 6). Integrate t+u<3/8 against the log series at zero.
        n = 36
        r = Fraction(3, 8)
        co = [0]*(n+2)
        dc = [0]*(n+2)
        a, d = 1, -4
        for i in range(n):
            for j, factor in enumerate((1, -2, 1)):
                co[i+j] += a*factor
                dc[i+j] += a*d*factor
            a *= Fraction((2*i+3)**2, (2*i+2)**2)
            d += Fraction(2, i+1)-Fraction(4, 2*i+3)
        h, h2 = [0], [0]
        for j in range(1, 2*n+6):
            h.append(h[-1]+Fraction(1, j))
            h2.append(h2[-1]+Fraction(1, j*j))
        g = [Fraction(factorial(2*i), factorial(i)*4**i) for i in range(n+2)]
        z = [dc[i]-co[i]*(2*h[2*i]-h[i]) for i in range(n+2)]
        c0 = c1 = c2 = 0
        for i in range(n+2):
            for j in range(i+1):
                m = i+j+1
                u = z[i]+co[i]*h[m]
                v = z[j]+co[j]*h[m]
                w = (1+(j<i))*r**m*g[i]*g[j]/factorial(m)
                c0 += w*(u*v + co[i]*co[j]*h2[m])
                c1 += w*(u*co[j]+v*co[i])
                c2 += w*co[i]*co[j]

        # L = log(512/3), using 7*log 2 + log(4/3).
        ell = 2*sum(Fraction(7, 3**k*k)+Fraction(1, 7**k*k) for k in range(1, 81, 2))
        ell_hi = ell+Fraction(20, 3**81)
        values = [c0+c1*x+c2*(y*y-p*p/6)
                  for x in (ell, ell_hi) for y in (ell, ell_hi) for p in (pi, pi_hi)]
        err = 36*(n+1)**2*r**n
        low = 16*min(values)/pi_hi**3-err
        high = 16*max(values)/pi**3+err
        assert Fraction(92108295, 10**8) < low < high < Fraction(92108296, 10**8)
        def endpoint(x, upper=False):
            s = 10**11
            z = -((-x*s)//1) if upper else (x*s)//1
            return f"{z//s}.{z%s:011d}"
        print(f"HDST ST probabilities within [{endpoint(lo)}, {endpoint(hi, True)}], "
              f"[{endpoint(low)}, {endpoint(high, True)}] (outward bounds)", flush=True)


    def _hdst_mul(bounds, other):
        u, v = bounds
        x, y = other
        return min(u*x, u*y, v*x, v*y), max(u*x, u*y, v*x, v*y)


    def _hdst_series(m, c, nu):
        # nu=0: cos(2*pi*m/c). Otherwise m^(nu/2)*J_nu(4*pi*sqrt(m)/c).
        unit = _HDST_UNIT
        p = 2*_HDST_PI
        q = p+2
        fac = m if nu else m*m
        x, y = p*p*fac//(unit*c*c), q*q*fac//(unit*c*c)+1
        if nu:
            den = factorial(nu)*unit**(nu-1)*c**nu
            a, b = (p*m)**nu//den, (q*m)**nu//den+1
        else:
            a = b = unit
        lo = hi = 0
        for j in range(1, 101):
            if j & 1:
                lo, hi = lo+a, hi+b
            else:
                lo, hi = lo-b, hi-a
            div = unit*(j*(nu+j) if nu else 2*j*(2*j-1))
            a, b = a*x//div, b*y//div+1
        assert y < div  # the alternating tail begins with a positive term
        return lo, hi+b


    @cache
    def _hdst_cos(t, c):
        return _hdst_series(t, c, 0)


    def _hdst_trace(k, m):
        # Interval for sum_f omega_f a_f(m), a_f(1)=1, using Petersson.
        unit, p = _HDST_UNIT, 2*_HDST_PI
        nu, cut = k-1, 16
        x = y = 0
        for c in range(1, cut+1):
            a = b = 0
            for u in range(c):
                if gcd(u, c) == 1:
                    t = (u + m*pow(u, -1, c)) % c
                    r, s = _hdst_cos(min(t, c-t), c)
                    a += r
                    b += s
            lo, hi = _hdst_mul((a, b), _hdst_series(m, c, nu))
            x += lo//c
            y += hi//c+1
        if k % 4:
            x, y = -y, -x
        lo, hi = _hdst_mul((x, y), (p, p+2))
        # Trivial |S|<=c and |J_nu(x)| <= (x/2)^nu/nu!.
        tail = unit*7*(7*m)**nu//(factorial(nu)*(nu-1)*cut**(nu-1))+1
        mid = unit if m == 1 else 0
        return mid+lo//unit**2-tail, mid+hi//unit**2+tail+1


    def _hdst_sigma(n, r):
        a = [0]*n
        for d in range(1, n):
            p = d**r
            for m in range(d, n, d):
                a[m] += p
        return a


    def _hdst_delta(n):
        # q^r * product(1-q^j)^(24r) via Jacobi's cubic series.
        def delta_power(r):
            a = [0]*n
            a[r] = 1
            sparse = [(j*(j+1)//2, (-1)**j*(2*j+1)) for j in range(1, isqrt(2*n)+1)]
            for m in range(1, n-r):
                numerator = sum(((8*r+1)*t-m)*c*a[r+m-t] for t,c in sparse if t <= m)
                a[r+m], rem = divmod(numerator, m)
                assert not rem
            return a

        f, g = delta_power(1), delta_power(2)
        assert f[2:5] == [-24, 252, -1472]
        return f, g


    def _hdst_basis(k, n, f, g, e4, e6):
        def mul(a, b):
            return [sum(a[i]*b[m-i] for i in range(m+1)) for m in range(n)]

        if k == 12:
            return [f[:n]]
        if k == 24:
            # Delta E4^3 = Delta E12 + (432000/691) Delta^2.
            e12 = [691]+[65520*v for v in _hdst_sigma(n, 11)[1:]]
            z = [x+432000*y for x, y in zip(mul(f, e12), g)]
            assert all(v % 691 == 0 for v in z)
            h = [v//691 for v in z]
            assert h[2] == 696
            return [h, g[:n]]
        dim = k//12-int(k % 12 == 2)
        basis = []
        for j in range(1, dim+1):
            row = f[:n] if j == 1 else g[:n]
            for _ in range(2, j):
                row = mul(row, f)
            weight = k-12*j
            if weight % 4 == 2:
                row = mul(row, e6)
                weight -= 6
            assert weight >= 0
            for _ in range(weight//4):
                row = mul(row, e4)
            basis.append(row)
        return basis


    def _hdst_hecke(k, basis):
        # Express coefficients a_f(n) in the first dim coordinates for all eigenforms.
        d = len(basis)
        assert all(basis[j][j+1] == 1 and not any(basis[j][:j+1]) for j in range(d))
        for i in reversed(range(d)):
            for j in range(i+1, d):
                x = basis[i][j+1]
                basis[i] = [a-x*b for a, b in zip(basis[i], basis[j])]
        coeff = list(zip(*basis))
        prod = {}
        for i in range(1,d+1):
            for j in range(1,d+1):
                prod[i-1,j-1] = tuple(
                    sum(r**(k-1)*coeff[i*j//r**2][h]
                        for r in range(1,min(i,j)+1) if i%r == j%r == 0)
                    for h in range(d))

        def mul(v, w):
            row = [0]*d
            for i,x in enumerate(v):
                for j,y in enumerate(w):
                    z = x*y
                    for h, c in enumerate(prod[i,j]):
                        row[h] += z*c
            return row

        for n in (3, 5, 11, 21):
            assert mul(coeff[2], coeff[n]) == list(coeff[2*n])
        assert mul(coeff[2], coeff[2]) == [
            x+2**(k-1)*u for x,u in zip(coeff[4],coeff[1])]
        tr = [_hdst_trace(k, m) for m in range(1, d+1)]

        def trace(row, den):
            lo = hi = 0
            for x,(u,v) in zip(row, tr):
                lo += min(x*u, x*v)
                hi += max(x*u, x*v)
            return lo//den, hi//den+1

        return coeff, mul, trace


    def _hdst_pairs(n):
        out = []
        for a in range(2, n//2):
            b = n-a
            if gcd(a,b) > 1:
                continue
            def kind(x):
                p = next((j for j in range(2,isqrt(x)+1) if not x%j), x)
                if p**3 <= n:
                    return 0
                return 2 if p == x else (3 if p*p == x else 4)
            r, s = sorted((kind(a), kind(b)))
            if r:
                out.append((a,b,r,s))
        diag = sum(6-r-s for _,_,r,s in out)
        nu = sum(2*(6-r-s) for _,_,r,s in out if r == 2 and s != 2)
        correction = sum(1 for _,_,r,s in out if r == 3 and s == 4)
        return out, diag, nu, correction


    def _hdst_finite():
        f,g = _hdst_delta(2310)
        e4 = [1]+[240*v for v in _hdst_sigma(420,3)[1:]]
        e6 = [1]+[-504*v for v in _hdst_sigma(420,5)[1:]]
        weights = (12,16,18,20,22,24,26,28,30,32,34,36,48)
        expected = (
            (16970,32639), (2891,17078), (3097,9299), (1848,15027), (3059,7816),
            (2156,8540), (3747,15883), (3485,11300), (3036,14407), (3848,10774),
            (4889,4789), (3502,11746), (3843,3484))
        for n in (420, 2310):
            pairs, diag, nu, correction = _hdst_pairs(n)
            print(f"HDST N={n} diagonal={diag} nu={nu} square-distinct={-correction}", flush=True)
            assert (diag, nu, correction) == ((62, 6, 1) if n == 420 else (215, 8, 3))
            for k in (weights if n == 420 else (12,24)):
                basis = _hdst_basis(k, n, f, g, e4, e6)
                coeff, mul, trace = _hdst_hecke(k, basis)
                sqfree_l = sqfree_l_hi = sqfree_p = sqfree_p_hi = 0
                sl = sh = pl = ph = al = ah = pos = total = 0
                for a,b,r,s in pairs:
                    if s == 2:
                        continue
                    x, y = mul(coeff[a],coeff[a]), mul(coeff[b],coeff[b])
                    u, v = a**(k-1), b**(k-1)
                    t = u*v
                    l = mul(mul(x,y), [6*t*e-v*i-u*j for e,i,j in zip(coeff[1],x,y)])
                    p = [6*t*t*e-v*v*i-u*u*j for e,i,j in zip(coeff[1],mul(x,x),mul(y,y))]
                    lo, hi = trace(l, t*t)  # both orders, so no 1/2
                    assert lo > 0 or hi < 0
                    if lo > 0:
                        al += lo
                        ah += hi
                    if r == 2:
                        total += 1
                        pos += lo > 0
                        sl += 2*lo
                        sh += 2*hi
                        low, high = trace(p, t*t)
                        pl += 2*low
                        ph += 2*high
                        if s == 4:
                            sqfree_l += 2*lo
                            sqfree_l_hi += 2*hi
                            sqfree_p += 2*low
                            sqfree_p_hi += 2*high
                unit = _HDST_UNIT
                assert sl > 0 and pl > 0 and al > 0
                assert max(sh-sl, ph-pl, ah-al)*10**6 < unit
                def cents(lo, hi):
                    m = (200*lo+unit)//(2*unit)
                    assert 200*hi < (2*m+1)*unit
                    return m
                values = (cents(sl,sh), cents(pl,ph), cents(al,ah))
                assert min(sqfree_l,sqfree_p) > 8*unit
                if n == 420:
                    assert values[:2] == expected[weights.index(k)]
                else:
                    assert values == {12: (73007,90547,42913), 24: (19596,25644,12178)}[k]
                squarefree = (cents(sqfree_l, sqfree_l_hi), cents(sqfree_p, sqfree_p_hi))
                assert max(sqfree_l_hi-sqfree_l, sqfree_p_hi-sqfree_p)*10**6 < unit
                print(f"HDST k={k} L,P,adv (cents)={values} positive mixed={pos}/{total} "
                      f"squarefree L,P (cents)={squarefree}", flush=True)


    def check_hdst():
        _hdst_st()
        _hdst_finite()


    def _hdst_prime_pool(n, u):
        spf = list(range(n))
        for j in range(2, isqrt(n)+1):
            if spf[j] == j:
                for m in range(j*j, n, j):
                    if spf[m] == m:
                        spf[m] = j
        primes = {p for p in range(2, n) if spf[p] == p and gcd(p, 2*n) == 1}
        small = sorted(p for p in primes if p <= u)
        erased = sorted(p for p in primes if p < n-p and n-p in primes)
        exposed = set()
        count = 0
        for a in range(u+1, (n-1)//(u+1)+1):
            if gcd(a, 2*n) != 1:
                continue
            for b in range(u+1, (n-1)//a+1):
                if gcd(b, 2*n) == 1:
                    exposed.add(n-a*b)
                    count += 1
        pool = {}
        for p in sorted(primes-exposed):
            m = n-p
            if m <= 1:
                continue
            q = spf[m]
            while m % q == 0:
                m //= q
            if m > 1:  # composite complement with >=2 distinct factors
                label = tuple(r for r in small if (n-p) % r == 0)
                assert label
                pool.setdefault(label, []).append(p)
        return erased, pool, small, count, primes, exposed


    def _hdst_pair_locks():
        # A central interval, both coordinates > sqrt(N).
        n = 206
        _, _, _, _, pset, _ = _hdst_prime_pool(n, 5)
        core = {p for p in pset if n <= 4*p <= 3*n}
        g = {p for p in core if n-p in core}
        assert g == {67,79,97,109,127,139}
        pairs = [(p,n-p) for p in g if p < n-p]
        assert len(pairs)*2 == len(g)
        for bits in range(1 << len(pairs)):
            # Formal coefficients of log(p) in the transferred pair masses.
            out = {p: [p] for p in core-g}
            for i,pair in enumerate(pairs):
                out[pair[(bits >> i) & 1]] = pair
            assert sorted(v for entry in out.values() for v in entry) == sorted(core)
            assert all(n-p not in out for p in out)
            # The fair-coin version preserves log(p) log(q) twice per pair.
            assert all((p in out)+(q in out) == 1 for p,q in pairs)
        for cut in (1, 5, isqrt(n)):
            b = {p for p in core if all((n-p)%d for d in range(2, cut+1))}
            assert g <= b
            if cut == 1:
                assert b == core
            if cut == isqrt(n):
                assert b == g
            if cut == 5:
                assert b-g == {73} and {p%3 for p in b} == {1}
                assert {p for p in b if p%5 == 3} == {73}
                assert all(p%5 != 3 for p in g)
                assert all({p for p in core if (n-p)%q} >= b for q in (3,5))
            # Positive rational test weights exercise the exact expectation
            # in addition to the support-only certificate for arbitrary weights.
            w = {p: (p*(n-p))**2*p for p in core}
            delta = Fraction(sum(w[p] for p in g),2*sum(w[p] for p in b))
            drop = {p: (Fraction(1,2) if p in g else 0 if p in b else delta) for p in core}
            bias = {p: w[p]*((1-drop[p])/(1-delta)-1) for p in core}
            assert sum(bias.values()) == 0
            if cut == 5:
                assert all(sum(v for p,v in bias.items() if (n-p)%q == 0) == 0 for q in (3,5))
                assert sum(v for p,v in bias.items() if p%5 == 3) > 0
            if cut == isqrt(n):
                assert not any(bias.values())
        print("Symmetric deletion and Q-rough deletion: N=206, class 3 mod 5 leaks", flush=True)


    def _hdst_evasion(n, u):
        erased, pool, small, count, primes, exposed = _hdst_prime_pool(n,u)
        used = {}
        def receiver(key, choices):
            j = used.get(key,0)
            used[key] = j+1
            return choices[j % len(choices)]

        if n == 50000:
            erased = [p if p > u else n-p for p in erased]
            assert len(erased) == 450 and count == 35160
            receivers = sorted(p for ps in pool.values() for p in ps if p > 1000)
        else:
            assert (n,u,len(erased),len(small),count) == (50002,35,362,9,30914)
            erased.reverse()
            donors = sorted((p for sig,ps in pool.items() if len(sig) == 2 for p in ps),
                            reverse=True)[:len(erased)]
            assert len(donors) == len(erased)
            assert min(d-p for p,d in zip(erased,donors)) == 7504

        # Each independent log(p) is tracked by an integer column.
        touched = set()
        load = {}
        delta15 = 0
        for i,p in enumerate(erased):
            if n == 50000:
                choices = [a for a in receivers if a%21 == p%21]
                r = receiver(p%21, choices)
                col = [(p,-1), (r,1)]
                assert all(p%q == r%q for q in (3,7,21))
            else:
                d = donors[i]
                assert d > p and n-p > u
                col = [(p,-1), (d,-1)]
                for q in small:
                    if (n-d)%q == 0:
                        col.append((receiver(q, [a for a in pool[q,] if a > 1000]),1))
                assert len(col) == 4
                assert all(sum(c for a,c in col if (n-a)%q == 0) == 0 for q in small)
                z = sum(c for a,c in col if (n-a)%15 == 0)
                assert z in (-1,0)
                delta15 += z
            assert sum(c for _,c in col) == 0
            for a,c in col:
                touched.add(a)
                if c > 0:
                    load[a] = load.get(a,0)+1
                    assert n-a not in primes
        assert touched <= primes and not touched.intersection(exposed)
        assert max(load.values()) <= (3 if n == 50000 else 1)
        support = primes-set(erased)
        assert not any(n-p in support for p in support)
        if n == 50002:
            assert delta15 == -156
        print(f"Type-II locks N={n}, U=V={u}, {len(erased)} deletions, "
              f"{count} ordered tests, mod-15 negative columns={-delta15}", flush=True)


    def _hdst_phases():
        n = 256
        u = (3,5)
        def shift(x):
            return x[-8:]+x[:-8]

        def spectrum(x,y):
            # Equality of all cyclic autocorrelations and residue sums mod 8
            # certifies equal Fourier magnitudes and identical protected frequencies.
            assert all(sum(x[j::8]) == sum(y[j::8]) for j in range(8))
            assert all(sum(a*b for a,b in zip(x,x[h:]+x[:h])) ==
                       sum(a*b for a,b in zip(y,y[h:]+y[:h])) for h in range(n))

        multi = [0]*n
        for b in (7,11):
            for a in u:
                multi[n-a*b] += 1
        base = shift(multi)
        spectrum(multi,base)
        def rows(x):
            return [-sum(x[n-a*b] for a in u) for b in (7,11)]
        assert rows(base) == [0,0] and rows(multi) == [-2,-2]
        def beta_symbols(vs, cutoff):
            # Each prime-power divisor above the cutoff contributes log p.
            # Retain primes as formal labels and include the divisor d=v.
            out = [()] * n
            for v in vs:
                terms = []
                for d in range(cutoff+1, v+1):
                    if v % d:
                        continue
                    p = next(i for i in range(2, d+1) if d % i == 0)
                    rest = d
                    while rest % p == 0:
                        rest //= p
                    if rest == 1:
                        terms.append(p)
                out[v] = tuple(terms)
            return out

        old_block = (13, 17, 21, 25)
        old = beta_symbols(old_block, 7)
        shifted = shift(old)
        assert [old[b] for b in old_block] == [(13,), (17,), (), (5,)]
        assert {b for b in range(n) if shifted[b] and b not in old_block} == {33}
        assert shifted[33] == (5,)
        # Half the initial inner product has one term log(5) log(17).
        assert [(i, j) for b in old_block for i in old[b] for j in shifted[b]] == [(5, 17)]

        v = (13, 25, 21, 33)
        labels = beta_symbols(v, 11)
        assert [labels[b] for b in v] == [(13,), (5,), (), ()]
        assert {b for b, terms in enumerate(shift(labels)) if terms} == {21, 33}
        indices = {n-a*b for b in v for a in u}
        assert len(indices) == 8 and min(indices) > 0
        # Polarization checks all quadratic identities for log(13), log(5).
        for weights in ({13: 1, 5: 0}, {13: 0, 5: 1}, {13: 1, 5: 1}):
            beta = [sum(weights[p] for p in terms) for terms in labels]
            twist = shift(beta)
            spectrum(beta, twist)
            signal = [0]*n
            for b in v:
                for a in u:
                    signal[n-a*b] = -twist[b]
            target = [0]*n
            for b in v:
                target[b] = -sum(signal[n-a*b] for a in u)
            assert target == [2*t for t in twist]
            assert sum(z*t for z,t in zip(beta, target)) == 0
            assert sum(z*t for z,t in zip(twist, target)) == 2*sum(z*z for z in beta)
        print("Tier 3/4: exact autocorrelations, protected grid and row contrast. "
              "V=7 fails at 25 and 33. V=11 on (13,25,21,33) passes.", flush=True)


    def check_hdst_locks():
        _hdst_pair_locks()
        _hdst_evasion(50000,13)
        _hdst_evasion(50002,35)
        _hdst_phases()

    check_hdst()
    check_hdst_locks()


if __name__ == "__main__":
    early_obstructions()
    later_obstructions()
    spectral_and_deletion()
    print("IP-39 finite checks passed.", flush=True)

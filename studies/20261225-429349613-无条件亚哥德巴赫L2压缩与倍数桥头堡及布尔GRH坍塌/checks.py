"""Additional checks for SV-79. Integer certificate for 2A and local counterchecks."""
from fractions import Fraction as F
from math import isqrt, gcd, pi, exp
from cmath import exp as cexp


def integral():
    # g(t)^2 = 72 / prod(t^2 + a^2), t=i/h, a=1/2,3/2,5/2.
    h, scale, T = 8192, 10**9, 64
    b = h*h//4
    num = 72 * h**6 * scale**2
    acc = 0
    for i in range(h*T + 1):
        x = i*i
        den = (x+b)*(x+9*b)*(x+25*b)
        cap = isqrt(num//den)+1
        acc += cap * (1 if i in (0,h*T) else 2)
    bound = F(acc,2*h*scale) + F(40*T,12*h*h) + F(3*14142136,10**7*T*T)
    assert 14142136**2 > 2*10**14
    # Machin's identity and alternating partial sums give a lower bound for pi.
    def atan(x,k):
        return sum(F((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(k))
    lower_pi = 16*atan(5,10)-4*atan(239,3)
    assert lower_pi > F(31415926,10**7)
    C = (bound/lower_pi)**2/2
    assert C < F(1115,1000)
    print(f"2A certified upper endpoint {float(C):.10f}",flush=True)


def local():
    for p in (3,5,7,11,13):
        for N in range(p):
            c = sum(1 for x in range(1,p) for y in range(1,p) if (x+y-N)%p != 0)
            fac = F(p*c,(p-1)**3)
            assert fac == (1-F(1,(p-1)**2) if N == 0 else 1+F(1,(p-1)**3))
            c = sum(1 for k in range(p) for x in range(1,p) if (N+2*k*k-x)%p != 0)
            symbol = 0 if N == 0 else (1 if pow(-2*N,(p-1)//2,p)==1 else -1)
            assert F(c,(p-1)**2) == 1+F(symbol,(p-1)**2)
    for q in range(2,31):
        for a in range(1,q):
            if gcd(a,q) != 1:
                continue
            for h in range(q):
                g = sum(cexp(2j*pi*((a*x*x+h*x)%q)/q) for x in range(q))
                assert abs(g)**2 <= 2*q+1e-9
    print("2B local densities and complete quadratic sums passed",flush=True)


def records():
    # Two polynomials with identical absolute values and unequal projection.
    left, right = [2,3,5], [2,4,5]
    def diffs(seq):
        return sorted(x-y for x in seq for y in seq)
    assert diffs(left) == diffs(right)
    assert sum(x%2 == 0 for x in left) != sum(x%2 == 0 for x in right)
    # Check the Gaussian identity on a finite block with both signs.
    N = 128
    terms = {79:-1,80:1,158:-1,160:1}
    block = {n:2*c*exp(-pi*(n/N)**2) for n,c in terms.items()}
    exact = sum(a*b*exp(-pi*(n*n-m*m)**2/(4*N))
                for n,a in block.items() for m,b in block.items())
    step = 1/65536
    numeric = sum(exp(-pi*N*(i*step)**2)*abs(sum(a*cexp(1j*pi*n*n*i*step)
                  for n,a in block.items()))**2 for i in range(-21500,21501))*step*N**.5
    assert abs(numeric-exact)<1e-9
    print("Projection and finite Gaussian Parseval checks passed", flush=True)


if __name__ == "__main__":
    integral()
    local()
    records()

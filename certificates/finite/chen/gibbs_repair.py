"""Conditional directed lower certificates for SV-88 Suite 4, not a sieve transfer."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use a Python interpreter with assertions enabled.")

# Outward inputs from SV-70. Reuse these exact bounds in both SV-88 suites.
SV70_TWO_K = Q("6.75734042")
SV70_L = Q("5.20572725")
SV70_J = Q("0.473468914618")
SV70_D = SV70_L - SV70_TWO_K * SV70_J
assert SV70_TWO_K / 2 == Q("3.37867021")
assert SV70_D == Q("2.00633661563825974044") > Q("2.0063366156")

A=Q(1116615,10**6)
U=10**16

def up(p,q):
    return -(-p//q)

def ln_small_upper(x):
    """Upper on U ln(x), 1<=x<=2. Truncated atanh; y<=1/3."""
    assert 1<=x<=2
    r=(x-1)/(x+1)
    y=up(U*r.numerator,r.denominator)
    a=y
    count=0
    for k in range(1,46,2):
        count+=up(2*a,k)
        a=up(a*y*y,U*U)
    return count+up(2*a*9,47*8)

L2=ln_small_upper(Q(2))

def ln_upper(x):
    assert x>=1
    k=0
    while x>2:
        x/=2
        k+=1
    return ln_small_upper(x)+k*L2

def pow_lower(x,exp):
    """Floor below x^exp × U via exp(exp*ln(1/x)) upper certificate."""
    assert 0<x<1 and exp>0
    z=up(ln_upper(1/x)*exp.numerator,exp.denominator)
    assert 0<=z<4*U
    term=total=U
    for i in range(1,41):
        term=up(term*z,U*i)
        total+=term
    total+=up(term*z,41*U-z)
    return U*U//total

def main():
    # Cost-minimizing fractional fill uses the first band first until at least t0.
    # Ratio at t0 is lower than the second-band minimum and lower than one.
    x=Q(11661,10**5)
    a=Q(1,10)
    assert 2*ln_upper(9*x/(1-x))<Q('0.689517')*U/2
    assert 2*x*(1-x)<Q(2,9) and 4*x*(1-x)<1 and A>1
    n=128
    h=(x-a)/n
    t=[a+j*h for j in range(n)]
    bv=8*h*sum(pow_lower(y*(1-y),A-1) for y in t)/U
    assert bv >= Q('0.1011595') > Q('0.10089')
    print("SV-88 conditional BV lower at alpha=1.116615",bv,"floor(1e7)",(10**7*bv)//1)
    lam=Q(3845,10000)
    K=SV70_TWO_K/2
    B1=SV70_D/2
    print("SV-70 conditional inputs 2K <=", SV70_TWO_K, "L >=", SV70_L, "J <=", SV70_J,
          "D >=", SV70_D)
    loss=0
    n=960
    for i,j,r in [(Q('.09'),Q('.155'),2),(Q('.155'),Q(25,128),3),
                  (Q(25,128),Q('.232'),4),(Q('.232'),Q('.29'),5),(Q('.29'),Q('.5'),7)]:
        h=(j-i)/n
        wt=lam*r/7
        for k in range(n):
            t=i+h*k
            v=t*(1-t)
            gap=max(Q(0),wt-2*Q(pow_lower(v,A),U))
            pen=K*h*gap/v
            loss+=up(pen.numerator*U,pen.denominator)
    gain=lam*B1-Q(loss,U)
    assert gain >= Q('0.3659198') > Q('0.36578') > Q('8.03') * Q('0.04554')
    print("SV-88 conditional Joint_2C lower with lambda=(.3845,0)",gain,
          "floor(1e7)",(10**7*gain)//1,"ratio vs .04554",gain/Q('.04554'))
    print("PASS conditional LP bounds only. Inputs D_hr, B1, K assumed.")
if __name__=='__main__':
    main()

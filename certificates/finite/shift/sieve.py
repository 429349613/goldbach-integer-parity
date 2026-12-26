"""Integer residual enclosures for the normalized linear sieve.

Independent of any study script. The first implementation reconstructs
midpoint/trapezoid tables. The second bounds the delay ODE using polynomial
residuals on half-unit intervals and certifies all nodes by cross products.
"""
from fractions import Fraction as Q
from functools import cache

S = 10**14
LOG_SCALE = 10**25
T = 10**48
DEG = 116


def ceil(a, b):
    return -(-a//b)


def log_bounds(value):
    """Outward bounds on log(value) for 1 <= value <= 3."""
    assert 1 <= value <= 3
    if value == 1:
        return Q(0), Q(0)
    v = (value-1)/(value+1)
    a, b = v.numerator, v.denominator
    assert 0 < 2*a <= b
    # h<=1/2. Propagating floors loses <4/3 units per power and
    # division by an odd integer loses <1 more per term. The tail is
    # <= 2*LOG_SCALE*2^(-81)/(81*(1-1/4)) < 1 unit.
    assert 8*LOG_SCALE < 3*81*2**81
    p, low = LOG_SCALE*a//b, 0
    for j in range(40):
        low += 2*(p//(2*j+1))
        p = p*a*a//(b*b)
    return Q(low,LOG_SCALE), Q(low+201,LOG_SCALE)


def down(x):
    return x.numerator//x.denominator


def up(x):
    return ceil(x.numerator,x.denominator)


def seed(h, split):
    """Enclose Fbar(3+1/h) and fbar(4+1/h) via 64 subintervals."""
    R = 64*h
    A = B = S
    a, b = log_bounds(Q(3))
    C, D = down(S*a), up(S*b)
    for i in range(64):
        l = 2+Q(i,R)
        r = l+Q(1,R)
        m = (l+r)/2
        old_A = A
        A += down(S*(log_bounds(l-1)[0]/l + log_bounds(r-1)[0]/r)/(2*R))
        B += up(S*log_bounds(m-1)[1]/(m*R))
        # Either use the cumulative numerator on this subinterval or
        # bound just 1/u and account for the extra integral once below.
        C += down((old_A if split else S)/((m+1)*R))
        D += up((B if split else S)*(1/(l+1)+1/(r+1))/(2*R))
    if not split:
        old = D
        D += ceil(S,36*h**3)
        # Independent lower bound for true fbar(4+1/h). Omitting the
        # numerator growth cannot be repaired by the old rounding slack.
        x = Q(1,h)
        lo,hi = log_bounds(Q(3))  # log(3+x)=log(3)+log(1+x/3)
        u,v = log_bounds(1+x/3)
        missing_lo = x**3/(6*(1+x)*(2+x)*(3+x))
        assert old < S*(lo+u+missing_lo)
        assert S*(hi+v+x**3/36) <= D
        assert C <= S*(lo+u+missing_lo)
        print(f"Seed H={h}: 1/u-only upper {old} fails, corrected {D} (+{D-old})")
    else:
        print(f"Seed H={h}: cumulative numerator bounds {C} .. {D}, no extra tail")
    return A,B,C,D


def build(h, split=False):
    """Self-contained reconstruction of the two study grid conventions."""
    assert h in (1000,2000)
    N = 14*h
    F0,F1,f0,f1 = ([v]*(N+1) for v in (S,S,0,0))
    P0,P1,p0,p1 = ([v]*(N+1) for v in (S,S,0,0))
    for i in range(h+1,3*h+1):
        P0[i],P1[i] = S*h//i, ceil(S*h,i)
    for i in range(2*h+1,4*h+1):
        a,b = log_bounds(Q(i-h,h))
        f0[i],f1[i] = down(S*a),up(S*b)
        p0[i],p1[i] = f0[i]*h//i,ceil(f1[i]*h,i)
    i,j=3*h+1,4*h+1
    F0[i],F1[i],f0[j],f1[j] = seed(h,split)
    P0[i],P1[i] = F0[i]*h//i,ceil(F1[i]*h,i)
    p0[j],p1[j] = f0[j]*h//j,ceil(f1[j]*h,j)
    for i in range(3*h+2,N+1):
        k=i-h
        F0[i] = F0[i-2]+(p0[k-2]+p0[k])//h
        F1[i] = F1[i-2]+ceil(2*p1[k-1],h)
        P0[i],P1[i] = F0[i]*h//i,ceil(F1[i]*h,i)
        if i>=4*h+2:
            f0[i] = f0[i-2]+2*P0[k-1]//h
            f1[i] = f1[i-2]+ceil(P1[k-2]+P1[k],h)
            p0[i],p1[i] = f0[i]*h//i,ceil(f1[i]*h,i)
    base=(F0,F1,f0,f1,P0,P1,p0,p1)
    if split:
        return base
    A,B,C,D = ([0]*(N+1) for _ in range(4))
    a,b = log_bounds(Q(h+1,h))
    A[h+1],B[h+1] = down(S*a),up(S*b)
    C[2*h+1],D[2*h+1] = F0[3*h+1]-S,F1[3*h+1]-S
    for i in range(h+2,N+1):
        A[i] = A[i-2]+2*P0[i-1]//h
        B[i] = B[i-2]+ceil(P1[i-2]+P1[i],h)
        if i>=2*h+2:
            C[i] = C[i-2]+(p0[i-2]+p0[i])//h
            D[i] = D[i-2]+ceil(2*p1[i-1],h)
    return base+(A,B,C,D)


@cache
def polynomial(j,k):
    """On s=(j+x)/2, (j-2+x)*P'(x)=lagged opposite function."""
    if j<4:
        return ((1-k)*T,)+(0,)*DEG,0
    old,left_err=polynomial(j-1,k)
    lag,lag_err=polynomial(j-2,1-k)
    d=j-2
    c=[sum(old)]
    for i in range(DEG):
        c.append((lag[i]-i*c[i])//(d*(i+1)))
    residual = sum(abs(d*(i+1)*c[i+1]+i*c[i]-lag[i]) for i in range(DEG))
    residual += abs(DEG*c[-1]-lag[-1])
    # Supremum of the residual on [0,1] <= coefficient 1-norm.
    # Integrate the derivative difference from the preceding endpoint.
    return tuple(c),left_err+ceil(lag_err+residual,d)


@cache
def point(i,k):
    """Evaluate at i/2000, flooring Horner terms by <1 unit each."""
    if i<=2000*(3-k):
        return (1-k)*T,(1-k)*T
    j,x=divmod(i,1000)
    c,err=polynomial(j,k)
    v=c[-1]
    for a in reversed(c[:-1]):
        v=a+v*x//1000
    return v-err,v+err+DEG


def audit(grid,h):
    """Verify all tabulated values from 1 through 14 by integer comparisons."""
    assert h in (1000,2000) and len(grid) in (8,12)
    assert all(len(column)==14*h+1 for column in grid)
    count=0
    for i in range(h,14*h+1):
        pos=i*(2000//h)
        a,b=point(pos,0)
        c,d=point(pos,1)
        oracle=[(a,b,T),(c,d,T),(a*h,b*h,T*i),(c*h,d*h,T*i)]
        if len(grid)==12:
            # integral_1^s F(t) dt = fbar(s+1)
            # integral_2^s f(t) dt = Fbar(s+1)-1 with zero extension.
            u,v=point(pos+2000,0)
            oracle.extend([(*point(pos+2000,1),T),(u-T,v-T,T)])
        for idx,(lo,hi,scale) in enumerate(oracle):
            left,right=grid[2*idx][i],grid[2*idx+1][i]
            assert left*scale<=lo*S<=hi*S<=right*scale, (i,h,idx,left,right)
            count+=1
    return count


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    total=0
    for h,split in ((1000,False),(2000,False),(2000,True)):
        g=build(h,split)
        n=audit(g,h)
        total+=n
        assert n==(13*h+1)*(len(g)//2)
        if not split:
            assert g[3][4*h+1]-ceil(S,36*h**3)<g[3][4*h+1]
        print(f"  {n} grid enclosures passed for H={h}, cumulative={split}")
    assert total==338016
    # A partial f interval (3,1,2) contributes log(2)/3 > 0.
    assert log_bounds(Q(2))[0]/3>0
    # For (4,1,2) the F endpoint floor would collapse to 1, although
    # Fbar(4)-1 is strictly positive. The ceiling keeps the support.
    assert 4//3==1 and ceil(4,3)==2 and point(8000,0)[0]>T
    print(f"Sieve residual audit: {total} enclosures")


if __name__=='__main__':
    check()

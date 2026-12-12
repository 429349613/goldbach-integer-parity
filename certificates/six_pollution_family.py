from functools import lru_cache
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


@lru_cache(None)
def moment(k, degree, baseline, width, n=6):
    """Integral against Beta(k,n-k) density, or a point mass."""
    if k in (0, n):
        return max(F(0), 1-2*(baseline+width*(k==n)))**degree
    c = 1-2*baseline
    b = min(F(1), max(F(0), c/(2*width)))
    return F(factorial(n-1),factorial(k-1)*factorial(n-1-k))*sum(
        comb(degree,r)*c**(degree-r)*(-2*width)**r*comb(n-1-k,l)*(-1)**l
        *b**(k+r+l)/(k+r+l) for r in range(degree+1) for l in range(n-k))


@lru_cache(None)
def section(lo, hi):
    """Exact integrals of K1,K3,K5 over lo <= all exponents <= hi."""
    out = [F(0)]*3
    for flagged in range(7):
        width = 1 - 6*lo-flagged*(hi-lo)
        if width<=0:
            continue
        scale = (-1)**flagged*comb(6,flagged)*width**5/F(120)
        for k in range(7):
            for h in range(max(0,k-6+flagged), min(k,flagged)+1):
                mult = scale*(-1)**k*comb(flagged,h)*comb(6-flagged,k-h)
                base = k*lo+h*(hi-lo)
                for j in range(3):
                    out[j] += mult*moment(k,2*j+1,base,width)
    return tuple(out)


def cells():
    lo_knots = [F(i,100) for i in (5,7,9,11,13,15)] + [F(1,6)]
    hi_knots = [F(1,6)] + [F(i,100) for i in (20,23,26,29,32,36,40,45,52,62,75)]
    out=[]
    for (la, lb),(ha,hb) in product(zip(lo_knots,lo_knots[1:]),zip(hi_knots,hi_knots[1:])):
        # Maximal product with min<=lb OR max>=ha, in addition to the global AM-GM bound.
        bound=min(F(1,6)**6, lb*((1-lb)/5)**5, ha*((1-ha)/5)**5)
        a,b,c,d = (section(la,hb),section(lb,hb),section(la,ha),section(lb,ha))
        row=tuple((a[i]-b[i]-c[i]+d[i])/(factorial(6)*bound) for i in range(3))
        if any(row):
            out.append((la,lb,ha,hb,row))
    return out


if __name__ == '__main__':
    import numpy as np
    from scipy.optimize import linprog
    ls=cells(); n=len(ls)
    A=[];Y=[]
    def add(coef, rhs):
        A.append(list(coef)+[0]*(n+3-len(coef)));Y.append(rhs)
    add((1,1,1),3)
    add((-1,-1.32,-1.384),0)
    add((0,F(8,9),F(80,81)),-7)
    add((0,F(96,125),F(576,625)),-7)
    add((0,F(72,125),F(528,625)),-7)
    for i,(_,_,_,_,v) in enumerate(ls):
        add(v,0); A[-1][3+i]=-1
    h=linprog([-1,-1.32,-1.384]+[1]*n,A_ub=np.array(A,dtype=float),b_ub=Y,
              bounds=[(None,None)]*3+[(0,None)]*n,method='highs')
    print(n,h.success,h.fun,h.x[:3])
    print('nonbox',h.ineqlin.marginals[:5])
    print('fractional',[(i,v) for i,v in enumerate(h.ineqlin.marginals[5:]) if -0.999999<v<-0.000001])

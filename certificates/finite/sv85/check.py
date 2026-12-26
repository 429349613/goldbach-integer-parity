"""SV-85 finite LPs, polynomial ranges, pointwise tests and two directed integrals."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def selberg(xs, z):
    return sum((-1)**k * max(0,1-sum(part)/z)
               for k in range(len(xs)+1) for part in combinations(xs,k))


def pointwise():
    # The only nonprincipal character mod 4 is +1 at 1 and -1 at 3.
    chi = {1:1, 3:-1}
    for m in (1,3):
        assert F(chi[-1%4]*chi[m]**2,2) == F(-1,2)
    for p in (3,5,11,2003):
        assert all(p%d for d in range(2,isqrt(p)+1))
        n=2*p
        assert n-p==p and F(3,4)-F(1,4)==F(1,2)
    z=F(1,4)
    for a,b in [(F("0.1254"),F("0.1256")),(F("0.1255"),F("0.1255"))]:
        zin=z-(a+b)/2
        c=2*z-a-b
        xs=[a,b,c,F(1,2)]
        assert z/2<a<=b<=z and zin<c<z and sum(xs)==1
        assert min(sum(pair) for pair in combinations(xs,2))>z
        assert selberg([],zin)==1 and selberg(xs,z)==0
        print("Selberg r=0, s=1",list(map(str,xs)),"inner^2=1 outer=0")
    a,b=F("0.1254"),F("0.1256")
    zin=z-(a+b)/2
    t=F("0.12445")
    xs=[a,b,t,1-a-b-t]
    assert 0<t<zin and selberg([t],zin)**2>0
    assert -t/z==F(-2489,5000)<selberg(xs,z)==F(-311,625)<0
    print("Selberg r=1 outer",selberg(xs,z),">",-t/z)


def open_zero_sets():
    """Open cells where the outer linear Selberg factor vanishes.

    Work in units of 1/100000. Delete the smallest inner part t.
    Every subset of the remaining coordinates is below z even after
    adding t, or above z before adding t. On the whole cell the
    alternating sum is (t/z) times a constant integer.
    """
    z=F(1,4)
    for r,units,want,inner in [
        (2,[12551,12599,10,12421,12480,12490,37449],[1,5,4],F(36,154380625)),
        (1,[12551,12552,10,12481,12482,12483,12484,24957],[1,7,6],F(400,619860609)),
    ]:
        xs=[F(x,100000) for x in units]
        u,v=xs[:2]
        assert sum(xs)==1 and F(".1255") < u < v < F(".20") and z<u+v<F(".37")
        zin=z-(u+v)/2
        a=xs[2:2+r]
        b=xs[2+r:-1] if r==2 else xs[2+r:]
        assert all(0<x<zin for x in a) and all(zin<x<z for x in b)
        assert r==1 or (xs[-1]>z and sum(a)>zin)
        assert selberg(a,zin)**2==inner>0
        t=xs[2]
        other=xs[:2]+xs[3:]
        counts=[]
        for k in range(len(other)+1):
            sums=[sum(part) for part in combinations(other,k)]
            assert all(w+t<z or w>z for w in sums)
            counts.append(sum(w<z for w in sums))
        assert counts==want+[0]*(len(counts)-len(want))
        assert sum((-1)**k*n for k,n in enumerate(counts))==0
        assert selberg(xs,z)==0
        print("Open Selberg zero cell r,s =",r,len(b),"active counts",want,
              "inner^2",inner,"large parts",len(xs)-2-r-len(b))

    # For r=2 the coordinates are affine in h. Check both ends of
    # (0,1/10000], weakly at 0 and strictly at 1/10000. The same
    # active pattern persists throughout, though the cell can shrink.
    for h in [F(0),F(1,10000)]:
        q=z/2
        u,v=q+51*h,q+99*h
        a,y=10*h,q-79*h
        b,c=q-20*h,q-10*h
        rem=3*q-51*h
        zin=z-(u+v)/2
        margin=[u-q,v-u,z-v,a,y-a,zin-y,a+y-zin,b-zin,c-b,z-c,rem-z]
        rest=[u,v,y,b,c,rem]
        assert sum(rest)+a==1
        active={(),(0,),(1,),(2,),(3,),(4,),(0,2),(2,3),(2,4),(3,4)}
        for k in range(len(rest)+1):
            for indices in combinations(range(len(rest)),k):
                w=sum(rest[i] for i in indices)
                margin.append(z-a-w if indices in active else w-z)
        assert min(margin)>=0 and (h==0 or min(margin)>0)
    print("Two-inner-part zero cell verified for 0 < h <= 1/10000.")


def parameters(poly8):
    # Bound K36 by squaring positive rational endpoints.
    lo,hi=F("2.78478790068"),F("2.78478790069")
    assert 0<(18*lo+49)**2<17**2*34<(18*hi+49)**2
    assert F("1.582008")<2-2/(lo+2)<2-2/(hi+2)<F("1.582009")
    def transform(m):
        return 2*m/(1+m)
    assert F("1.225409")<transform(2-2/(lo+2))
    assert transform(F("1.582009"))<F("1.225410")
    assert transform(poly8)==F(12419242,10308121)
    assert 1-1/transform(poly8)==F(2111121,12419242)<F(17,100)
    assert F(".1700")<1-1/transform(F("1.5152"))<F(".1701")
    assert F(".2126")<1-1/transform(F("1.74"))<F(".2127")
    theta=F(17,27)
    assert 4/(4-3*theta)==4/(9*(2-3*theta)**2+2)==F(36,19)
    print("Parameter transforms verified. Boolean rounding requires extra control.")


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    def load(file):
        return runpy.run_path(str(HERE/file))
    pointwise()
    open_zero_sets()
    load("finite.py")["run"]()
    parameters(load("poly8.py")["audit"]())
    d0,q0=load("directed_integral.py")["check"]()
    d1,d2,q2=load("review_integral.py")["main"]()
    assert d0==d1<d2
    assert F("1.3343")<q0<q2 and q2>F("1.334324314145994120")
    print("PASS SV-85. Only the specified continuous layer model gives the final ratio.")


if __name__=="__main__":
    main()

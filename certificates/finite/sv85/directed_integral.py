"""SV-85 §4.2. Check a one-sided integral certificate over exact integers.

Only the two adjoining JSON files are read. No optimizer, triangulator, repo
scripts, floating point, special functions, or sampled values are trusted.
See integral.md for the ordered-simplex and normalization conventions.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm, prod
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
R = 10**15           # upward envelope for 1/omega
T = 10**18           # downward integral unit
TARGET = Q(13343,10000)
if not __debug__:
    raise RuntimeError("Do not disable assertion checks")


def decfloor(q, digits=18):
    n=q.numerator*10**digits//q.denominator
    return f"{n//10**digits}.{n%10**digits:0{digits}d}"


def product_poly(a,b):
    result=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j]+=x*y
    return result


def d01():
    # For 0<=x<=1,
    # (4-x) omega(4-x) = 1+log(2)+int_x^1 (1+log(2-y))/(3-y) dy.
    K=32
    log2lo=2*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(K))
    logpoly=[1+log2lo-Q(1,(K+1)*2**K)]+[-Q(1,j*2**j) for j in range(1,K+1)]
    assert sum(logpoly)>0 and all(v<0 for v in logpoly[1:])
    integrand=product_poly(logpoly,[Q(1,3**(j+1)) for j in range(K+1)])
    ints=[x/(i+1) for i,x in enumerate(integrand)]
    g=[1+log2lo+sum(ints)]+[-x for x in ints]
    omega_lo=product_poly(g,[Q(1,4**(j+1)) for j in range(K+1)])
    # 1-P(x)=x b(x) and 1<=b(x)<=197/100<5, so the cubic wins the minimum.
    b=[Q(197,100),-Q(77,100),-Q(1,5)]
    assert sum(b)==1 and b[0]<5
    h=product_poly(omega_lo,product_poly(b,b))
    return (4*omega_lo[0]-1)/25, Q(4,25)*sum(x/(i+2) for i,x in enumerate(h))


def determinant(v):
    # Independent Gaussian elimination on homogeneous rows.
    a=[list(map(Q,row)) for row in v]
    out=1
    for j in range(len(a)):
        k=next(i for i in range(j,len(a)) if a[i][j])
        if k!=j:
            a[k],a[j]=a[j],a[k]
            out=-out
        piv=a[j][j]
        out*=piv
        for i in range(j+1,len(a)):
            if not a[i][j]: continue
            t=a[i][j]/piv
            for s in range(j,len(a)):
                a[i][s]-=t*a[j][s]
    return out


def verify_roots(r,roots):
    """All roots lie inside the ordered body. Boundary cancellation and
    volume 1 in multiplicity certify a partition up to measure-zero faces.
    Also check all break hyperplanes for both piecewise-polynomial factors.
    """
    sides=defaultdict(list)
    volumes=[]
    planes=[(S,1) for n in range(1,r+1) for S in combinations(range(r),n)]
    planes.append((tuple(range(r)),2))
    for V in roots:
        assert len(V)==r+1
        for v in V:
            assert len(v)==r+1 and all(type(x) is int for x in v)
            assert v[0]>=0 and v[-1]>0 and list(v)==sorted(v)
            assert v[-1]<=sum(v[:-1])<=3*v[-1]
        for S,h in planes:
            tests=[sum(v[j] for j in S)-h*v[-1] for v in V]
            assert min(tests)>=0 or max(tests)<=0
        W=tuple(sorted(V))
        det=determinant(W)
        assert det
        volumes.append(abs(det)/(factorial(r)*prod(v[-1] for v in W)))
        for j in range(r+1):
            sides[W[:j]+W[j+1:]].append((1 if det>0 else -1)*(-1)**j)
    exposed=0
    for face,signs in sides.items():
        outer=(all(v[0]==0 for v in face) or
               any(all(v[j]==v[j+1] for v in face) for j in range(r)) or
               any(all(sum(v[:-1])==c*v[-1] for v in face) for c in (1,3)))
        if outer:
            assert len(signs)==1
            exposed+=1
        else:
            assert sorted(signs)==[-1,1]
    def cutvol(b):
        return sum((-1)**k*comb(r,k)*max(0,b-k)**r for k in range(r+1))
    assert sum(volumes)==Q(cutvol(3)-cutvol(1),factorial(r)**2)
    print(f"r={r} roots={len(roots)} volume={sum(volumes)} internal faces={len(sides)-exposed}"
          f" outer faces={exposed}",flush=True)
    return volumes


def up(a,b):
    return -((-a)//b)


@cache
def inv_omega(u,G):
    # 1 <= u/G <= 3.  For u/G>=2 use log(y), y=u/G-1,
    # bounded from below using z=(y-1)/(y+1) in the atanh expansion.
    assert G<=u<=3*G
    if u<=2*G:
        return up(R*u,G)
    afloor=sum((2*R*(u-2*G)**j)//(j*u**j) for j in range(1,32,2))
    return up(u*R*R,G*(R+afloor))


def secant(V,G):
    scaled=[4*G-sum(v) for v in V]
    lo,hi=min(scaled),max(scaled)
    assert G<=lo<hi<=3*G and not lo<2*G<hi
    l,h=inv_omega(lo,G),inv_omega(hi,G)
    return tuple(up(l*(hi-u)+h*(u-lo),hi-lo) for u in scaled)


@cache
def triples(m):
    return list(combinations_with_replacement(range(m),3))


def linear_moment(V,G,sa,sb,P):
    # Direct cubic polarization on the *final* leaf, not subdivision of
    # a previously computed vector. No data about the coefficients are read.
    r=len(V)-1
    tern=triples(r+1)
    cubic=[0]*len(tern)
    linear=[0]*(r+1)
    for n in range(r+1):
        sign=(-1)**n
        for S in combinations(range(r),n):
            h=[max(0,G-sum(v[j] for j in S)) for v in V]
            if not any(h): continue
            for i,t in enumerate(h):
                linear[i]+=sign*t
            for k,(i,j,l) in enumerate(tern):
                a,b,c=h[i],h[j],h[l]
                cubic[k]+=sign*(137*G*(a*b+b*c+a*c)-60*a*b*c)
    moments=0
    ps=sum(P)
    for h,(i,j,k) in zip(cubic,tern,strict=True):
        x=G*G*(linear[i]+linear[j]+linear[k])
        # Degree-3 coefficients in units of 1/(1500 G^3).
        g=min(sa*500*x, sb*(h-17*x))
        moments+=g*(ps+P[i]+P[j]+P[k])
    return max(moments,0), 1500*G**3*len(tern)*(r+4)


@cache
def multiply_plan(n,degree):
    # Each entry says how index alpha of the new polynomial depends on
    # indices alpha-e_i of the old one. Use monomials multiplied by alpha!.
    indices={(0,)*n:0}
    layers=[]
    for k in range(degree):
        new=defaultdict(list)
        for e,old_index in indices.items():
            for i in range(n):
                d=e[:i]+(e[i]+1,)+e[i+1:]
                new[d].append((old_index,i,e[i]+1))
        layers.append(list(new.values()))
        indices={e:j for j,e in enumerate(new)}
    return layers


def square_moment(V,G,L,P):
    # Direct exact integration of (prod x_i) L P^2 in barycentric monomials.
    # The raw polynomial has degree r+3. Each scaled constant term is positive.
    r=len(V)-1
    coeff=[1]
    for row,index in zip([*zip(*V),L,P,P],multiply_plan(r+1,r+3),strict=True):
        coeff=[sum(coeff[i]*row[j]*k for i,j,k in defs) for defs in index]
    num=factorial(r)*sum(coeff)
    assert num>0
    return num, factorial(2*r+3)*G**r*R


def per_leaf(V,G,vol,witness):
    r=len(V)-1
    assert isinstance(witness,list) and len(witness)==r+3
    assert all(type(t) is int for t in witness)
    sa,sb,*P=witness
    assert sa in (-1,1) and sb in (-1,1) and min(P)>=0
    if not any(P): return 0
    x,y=linear_moment(V,G,sa,sb,P)
    if not x: return 0
    a,b=square_moment(V,G,secant(V,G),P)
    return (4*T*vol.numerator*x*x*b)//(vol.denominator*y*y*a)


def certify_layer(r,rootlist,program):
    roots=[tuple(tuple(v) for v in V) for V in rootlist]
    volumes=verify_roots(r,roots)
    stream=iter(program)
    stats=Counter()
    m=r+1
    def read(V,G,vol,depth):
        record=next(stream)
        if type(record) is not int:
            stats[depth]+=1
            return per_leaf(V,G,vol,record)
        i,j=divmod(record,m)
        assert 0<=i<j<m and depth<60
        W=[tuple(2*x for x in v) for v in V]
        vhalf=vol/2
        mid=tuple(x+y for x,y in zip(V[i],V[j]))
        ans=0
        for k in [j,i]:
            child=W.copy()
            child[k]=mid
            ans+=read(child,2*G,vhalf,depth+1)
        return ans
    tot=0
    for V,vol in zip(roots,volumes,strict=True):
        G=lcm(*(v[-1] for v in V))
        points=[tuple(x*(G//v[-1]) for x in v[:-1]) for v in V]
        tot+=read(points,G,vol,0)
    end=object()
    assert next(stream,end) is end
    leaves=sum(stats.values())
    assert len(program)==2*leaves-len(roots)
    print(f"  leaves={leaves} depth={max(stats)} D{r} >= {decfloor(Q(tot,T))}",flush=True)
    return tot


def check():
    def get(filename):
        raw=(HERE/filename).read_text(encoding="utf8").encode("utf8")
        print(filename,hashlib.sha256(raw).hexdigest())
        return json.loads(raw)
    roots=get("integral_roots.json")
    data=get("integral_certificate.json")
    assert data["format"]=="sv85-ordered-bernstein-v1"
    assert set(roots)==set(data["layers"])=={"2","3","4","5"}
    # Recompute the assigned model normalization.
    coefs=list(map(Q,["-0.17","1.37","-0.20"]))
    assert sum(coefs)==1
    ew=4*sum(a*b*i*j/(i+j-1) for i,a in enumerate(coefs,1)
             for j,b in enumerate(coefs,1))
    assert ew==Q(41509,7500)
    num=4-ew/25
    goal=3-num/TARGET
    print("Model EW2 =",ew,"numerator =",num,"D threshold =",goal)
    terms=[]
    for i,d in enumerate(d01()):
        lo=d.numerator*T//d.denominator
        print(f"D{i} >= {decfloor(Q(lo,T))}")
        terms.append(lo)
    for r in range(2,6):
        terms.append(certify_layer(r,roots[str(r)],data["layers"][str(r)]))
    lower=Q(sum(terms),T)
    assert 0 < goal < lower < 3
    ratio=num/(3-lower)
    assert lower==Q(168137105355053681,T)
    assert ratio==Q(11335856000000000000,8495588683934838957)
    assert ratio>Q("1.334322602203671593")>TARGET
    print("Certified sum D0..D5 >=",decfloor(lower),"=",lower)
    print("Slack in D >=",decfloor(lower-goal))
    print("Assigned model ratio >=",decfloor(ratio),"=",ratio)
    print("PASS: one-sided proof for the specified integral model only. No transfer to prime data.")
    return lower,ratio


if __name__=="__main__":
    check()

"""Joint finite subgradients for the SV-82 and SV-83 40-bin models.

Only the legacy membership reconstruction uses binary64. The corrected
membership, weights, subgradients and objective intervals use fractions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, prod
from pathlib import Path
import json

DIR = Path(__file__).resolve().parent
CERT = DIR/"kkt_certificate.json"


def grid(legacy):
    dt = (0.5 - 1/6) / 40 if legacy else F(1,120)
    start = 1/6 if legacy else F(1,6)
    ts = [start + (i + F(1,2)) * dt for i in range(40)]
    out = {}
    for r in range(2,5):
        for idx in combinations_with_replacement(range(40), r):
            # Reproduce the original unrolled guard before quadrilaterals and quintuples.
            t = [ts[i] for i in idx]
            if r >= 3 and t[0] + 3*t[1] > 1+dt:
                continue
            if r == 4 and t[0]+t[1]+3*t[2] > 1+dt:
                continue
            last = 1
            for a in t:
                last -= a
            if last < t[-1]-dt/2:
                continue
            assert last >= start
            final = int((last-start)/dt)
            sym = prod(factorial(v) for v in Counter(idx).values())
            if last < t[-1]+dt/2:
                sym *= 2
            # Rebuild the same intended rational weights. All t are multiples of 1/240.
            aa = [41+2*i for i in idx]
            wt = F(240*2**r, sym * (240-sum(aa))*prod(aa))
            out[idx] = (idx + ((final,) if final < 40 else ()), wt)
    return out


def unit(sv, i):
    t = F(41+2*i,240)
    if sv == 82:
        T = max(F(4,7), min((1+t)/2, 1-3*t/2)) if 2*t < F(4,7) else F(1,2)
    else:
        if t <= F(1,4):
            b = min((1+t)/2, F(3,4)-7*t/12)
        elif t <= F(9,34):
            b = min(F(7,6)-5*t/2,2-17*t/3)
        else:
            b = 0
        licht = min((1+t)/2,(32-34*t)/39,F(57,64)-3*t/2)
        T = max(F(1,2), licht, b)
        if T <= 2*t:
            T = F(1,2)
    s = 6*(T-t)
    assert 0 < s < 3
    return F(1,10)/max(1,s)/t


def form(sv, G):
    assert sv in (82,83)
    size = 11 if sv == 82 else 10
    U = [unit(sv,i) for i in range(40)]
    linear = sum(U[:size])/2
    penalty = F()
    forced = [F() for _ in U]
    ties = []
    for col, wt in G.values():
        hits = sum(i < size for i in col)
        if hits < 2:
            penalty += F(2-hits,2)*wt
            for i in col:
                forced[i] += wt
        elif hits == 2:
            ties.append((col,wt))
    return size, U, linear, penalty, forced, ties


def prove(size,U,forced,ties,K,raw):
    lam = list(map(F,raw))
    assert len(lam)==len(ties) and min(lam)>=0 and max(lam)<=1
    g = [u-K*a for u,a in zip(U,forced)]
    for v,(col,wt) in zip(lam,ties):
        for i in col:
            g[i] -= K*wt*v
    assert all(t == 0 for t in g[:size]) and min(g[size:]) >= 0
    assert min(g[size:]) > 0
    return min(g[size:])


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = json.loads(CERT.read_text(encoding="utf8"))
    legacy, exact = grid(True), grid(False)
    changed = Counter(len(i)+1 for i in set(legacy)|set(exact)
                      if legacy.get(i) != exact.get(i))
    missing = Counter(len(i)+1 for i in set(exact)-set(legacy))
    assert changed == {3:187, 5:107} and missing == {3:7, 5:13}
    assert not (set(legacy)-set(exact))
    assert (1,29) not in legacy and exact[1,29] == ((1,29,29),F(80,69531))
    assert len(legacy)==992 and len(exact)==1012
    print("Switch grid: legacy=992, rational=1012, changed", dict(changed),
          "missing", dict(missing))
    bands = {(82,'legacy'):('2.14283786','2.14283789'),
             (82,'rational'):('2.17038515','2.17038517'),
             (83,'legacy'):('2.16489111','2.16489116'),
             (83,'rational'):('2.19272609','2.19272614')}
    seen=set()
    for sv, top in ((82,64974841),(83,65653412)):
        for mode,G in (('legacy',legacy), ('rational',exact)):
            size,U,linear,pen,forced,ties=form(sv,G)
            assert len(ties)==(317 if sv==82 else 345)
            # The five-factor model has the same 40 coordinates as the
            # three- and four-factor models, including repeated columns.
            assert all(0<=i<40 for col,_ in G.values() for i in col)
            assert pen>0
            endpoints=[]
            for num in range(64974840 if sv==82 else 65653410,top+1):
                K=F(num,20_000_000)
                key=f"{sv}/{mode}/{num}"
                seen.add(key)
                lam=list(map(F,data[key]))
                slack=prove(size,U,forced,ties,K,lam)
                cost=linear+K*pen
                a,b=map(F,bands[sv,mode])
                assert a<cost<b
                endpoints.append((K,lam))
                print(f"  SV-{sv} {mode}: 2K={2*K}, cost~{float(cost):.10f}, "
                      f"{len(ties)} hinge ties, min inactive slope~{float(slack):.7g}")
            # Every intermediate K is certified by interpolating K*lambda,
            # not lambda itself. Test a non-midpoint as an extra regression.
            (a,x),(b,y)=endpoints[0],endpoints[-1]
            mid=(a+2*b)/3
            z=[(a*v+2*b*w)/(3*mid) for v,w in zip(x,y)]
            prove(size,U,forced,ties,mid,z)
    assert set(data)==seen


if __name__=="__main__":
    check()

"""Exact replay of the SV-85 finite LPs before Gram-Schmidt or pairing compression."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd,isqrt
import json

FILE = Path(__file__).resolve().parent / "finite_certificate.json"


def prime(n):
    return n >= 2 and all(n % p for p in range(2,isqrt(n)+1))


def model(n,d,kind):
    pts = [p for p in range(2,n) if prime(p) and p*2!=n and (kind=="two" or p*2>n)]
    mods = [q for q in range(1,d+1) if gcd(q,n)==1 and
            all(q%(a*a) for a in range(2,isqrt(q)+1))]
    allow = [p for p in pts if not prime(n-p) or kind=="two"]
    cols = [p for p in allow]
    if kind=="signed":
        cols += [-p for p in allow]
    cols += [0]  # upper envelope M
    eq = [{p:(1 if p>0 else -1) for p in cols if p and (n-abs(p))%q==0} for q in mods]
    rhs = [sum((n-p)%q==0 for p in pts) for q in mods]
    ub = []
    for p in cols[:-1]:
        if kind=="two" and prime(n-p):
            if p*2<n:
                ub.append({p:1,n-p:1,0:-1})
        else:
            ub.append({p:1,0:-1})
    return cols,eq,rhs,ub,len(pts),mods


def prove(raw,cols,eq,rhs,ub):
    infeasible = "infeasible" in raw
    y = list(map(F,raw["infeasible" if infeasible else "y"]))
    val = sum(a*b for a,b in zip(rhs,y,strict=True))
    if infeasible:
        assert val==1
        z = [0]*len(ub)
    else:
        x = dict(zip(cols,map(F,raw["x"]),strict=True))
        z = list(map(F,raw["z"]))
        assert max(z)<=0 and min(x.values())>=0 and val==x[0]
        for row,t in zip(eq,rhs,strict=True):
            assert sum(a*x[p] for p,a in row.items())==t
        for row in ub:
            assert sum(a*x[p] for p,a in row.items())<=0
    dual = dict.fromkeys(cols,0)
    for row,v in zip(eq+ub,y+z,strict=True):
        for p,a in row.items():
            dual[p] += a*v
    assert all(t<=int(not infeasible and p==0) for p,t in dual.items())
    return "infeasible" if infeasible else val


def run():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    records = json.loads(FILE.read_text(encoding="utf8"))
    # For every tuple retain *all* squarefree AP constraints, including q=1.
    optima = {
        (1002,5):  (F(51,16), F(51,16)),
        (1002,10): (F(19,4), F(51,16)),
        (1002,20): ("infeasible", F(18,5)),
        (2008,10): (F(17,10), F(17,10)),
        (2008,15): (F(25,11), F(50,23)),
        (2008,25): (F(19,5), F(36,13)),
        (2008,30): (F(45,34),),
    }
    for (n,d),values in optima.items():
        modes = ("one","signed") if d != 30 else ("two",)
        for kind,expected in zip(modes,values,strict=True):
            case = f"{n}/{d}/{kind}"
            cols,eq,rhs,ub,total,mods = model(n,d,kind)
            record = records.pop(case)
            v = prove(record,cols,eq,rhs,ub)
            assert v == expected
            print("full finite LP",case,"AP rows",len(mods),"points",total,"M",v)
            if v=="infeasible":
                assert (n,d,kind)==(1002,20,"one")
                assert rhs==[73,22,13,8,7,3,3]
                witness=[F(t,17) for t in [1,-1,-1,-1,-1,-1,-1]]
                assert prove(dict(infeasible=witness),cols,eq,rhs,ub)==v
            if kind=="two":
                assert total==304 and len(mods)==12
                delta = 1-1/v
                assert delta==F(11,45) and total*delta==F(3344,45)
                assert 30**45 < 2008**22  # theta/2 < delta when D=N**theta
                print("  fractional delta",delta,"nonintegral deletion count",total*delta)
    assert not records


if __name__=="__main__":
    run()

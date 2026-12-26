"""Exact replay of the cube / signed IIS audit (standard library only).

All claims about optima are certified by both directions: a feasible
redistribution and a global pointwise lower bound (plus caps when stated).
Candidate IIS cores were discovered via LP. Only rational proof data are replayed.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from math import comb, gcd, isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def strict_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Repeated JSON key")
    return result


def reject_float(token):
    raise ValueError(f"Use exact rational strings, got {token}")


def load_data(name):
    return json.loads((HERE/name).read_text(encoding="utf-8-sig"),
                      object_pairs_hook=strict_object,
                      parse_float=reject_float, parse_constant=reject_float)


def rational(token):
    assert isinstance(token, str)
    value = F(token)
    assert str(value) == token
    return value


def parse_weights(data):
    assert all(str(int(m)) == m for m in data)
    return {int(m): rational(x) for m, x in data.items()}


RAW = load_data("samples.json")["signed"]
N = RAW["N"]
REF = {m: 1 for m in RAW["reference"]}
B = dict(RAW["weights"])

# The last fields contain nonzero rows / bit count for
# reported IIS representatives. None means no such claim in that cell.
# n, |W|, P,T,Q, D, |S|, phi, recovery %, rho, H error, CH IIS, C IIS
TABLE = [
    (846,58,30,2,0,8,2,28,"93.3","9.33",0,(2,5),(7,15)),
    (848,29,14,1,0,8,2,13,"92.9","4.33",0,(3,9),(6,13)),
    (2010,136,72,3,0,11,2,69,"95.8","23.00",0,(2,5),(9,19)),
    (2012,61,24,5,0,11,3,20,"83.3","5.00",0,(3,9),(9,19)),
    (4014,187,104,9,0,14,3,97,"93.3","24.25",0,(3,7),(12,25)),
    (4016,90,46,4,0,14,3,43,"93.5","10.75",0,(5,15),(11,23)),
    (10002,414,180,27,0,19,5,156,"86.7","26.00",0,(4,9),(20,41)),
    (10004,209,94,13,0,19,5,80,"85.1","13.33",0,(3,7),(17,35)),
    (20136,669,328,32,0,24,5,297,"90.5","49.50",0,(4,9),(26,53)),
    (40014,1231,644,46,0,31,5,610,"94.7","101.67",0,None,None),
    (40016,615,290,40,0,31,7,255,"87.9","31.88",0,None,None),
    (60666,1787,762,158,0,35,7,642,"84.3","80.25",0,(7,15),None),
    (60668,882,372,72,0,35,6,315,"84.7","45.00",0,None,None),
    (100002,3351,1316,334,3,42,9,1058,"80.4","105.80",3,None,None),
    (100004,1404,592,117,0,42,8,502,"84.8","55.78",0,None,None),
]
LIMIT = max(r[0] for r in TABLE)
SPF = list(range(LIMIT+1))
for prime in range(2, isqrt(LIMIT)+1):
    if SPF[prime] == prime:
        for multiple in range(prime**2, LIMIT+1, prime):
            if SPF[multiple] == multiple:
                SPF[multiple] = prime


@lru_cache(None)
def factors(m):
    return () if m == 1 else (SPF[m],) + factors(m//SPF[m])


def support(n, rough=5):
    w = {}
    for m in range(n//4+1, (3*n+3)//4):
        if SPF[n-m] != n-m or SPF[m]**rough <= n:
            continue
        fs = factors(m)
        if len(fs) == len(set(fs)):
            assert n < 4*m < 3*n and len(fs) < rough
            assert gcd(m, n) == 1 or (n == 2*m and len(fs) == 1)
            w[m] = fs
    return w


def cube(n, rough=5):
    d = 1
    while 4*(d+1)**3 <= 3*n:
        d += 1
    return d, {p for p in range(2, d+1) if SPF[p] == p and p**rough > n and n%p}


def phi(fs, ps):
    return (len(fs) % 2)*(1-len(ps.intersection(fs)))


def row(r, m):
    if m % int(r[1:]):
        return 0
    odd = len(factors(m)) % 2
    return {"C": 1, "H": 1-2*odd, "O": odd}[r[0]]


def dot(r, x):
    return sum(a*row(r,m) for m,a in x.items())


def price(y):
    q = lcm(*(F(v).denominator for v in y.values()))
    assert all(y.values())
    return len(y), q, q.bit_length()+sum(1+abs(int(q*t)).bit_length() for t in y.values())


def redistribution(w, ref, rows, x, value, cap=False, mass=True):
    assert x.keys() <= w.keys() and ref.keys() <= w.keys()
    assert all(t >= 0 and (not cap or t <= 1) for t in x.values())
    if mass:
        assert sum(x.values()) == sum(ref.values())
    for r in rows:
        assert dot(r, x) == dot(r, ref), (r, dot(r,x), dot(r,ref))
    assert sum(t for m,t in x.items() if len(w[m]) == 1) == value


def minorant(w, ref, y, value=None):
    assert all(1 <= int(r[1:]) for r in y)
    q = price(y)[1]
    a = [(r, int(q*c)) for r,c in y.items()]
    for m, fs in w.items():
        assert sum(t*row(r,m) for r,t in a) <= q*(len(fs)==1), (m,fs,y)
    v = sum(t*dot(r,ref) for r,t in y.items())
    assert v > 0 and (value is None or v == value), v
    return v


def check_iis_table(n, w, tag, claimed):
    # CH: -H1 + sum(Hp), or O1 - sum(Cp). C: C1 - sum(Cp).
    # In each case every selected mark has a private composite.  On removing
    # that mark one can send *all* prime weight to it. No box in this test.
    ref = dict.fromkeys(w, 1)
    p_mass = sum(len(fs)==1 for fs in w.values())
    x0 = {m: 1 for m,fs in w.items() if len(fs) != 1}
    if tag == "C":
        ps = {fs[0] for fs in w.values() if len(fs)>1}
        if n == 4014:
            ps.remove(43)
        y = {"C1": 1, **{"C"+str(p): -1 for p in sorted(ps)}}
    else:
        ps = {fs[0] for fs in w.values() if len(fs)==3}
        if n in (848,2012,4016):
            if n == 4016:
                ps = {11,13,17}
            y = {"C1": F(1,2), "H1": -F(1,2), **{"C"+str(p): -1 for p in sorted(ps)}}
        else:
            y = {"H1": -1, **{"H"+str(p): 1 for p in sorted(ps)}}
    assert max(ps) <= isqrt(3*n//4) and price(y)[::2] == claimed, (n,tag,y,price(y))
    lower = minorant(w, ref, y)
    private = {p: next(m for m,f in w.items() if len(f)>1 and
                       (tag=="C" or len(f)==3) and ps.intersection(f)=={p}) for p in ps}
    free = next((m for m,f in w.items() if len(f)==2 and not ps.intersection(f)), None)
    for r in y:
        x = x0.copy()
        if r == "C1":
            if "H1" in y:
                x = {m: dot("C"+str(p),ref) for p,m in private.items()}
                x[free] = dot("H1",ref)+sum(x.values())
        else:
            m = free if r=="H1" else private[int(r[1:])]
            x[m] += p_mass
        redistribution(w, ref, set(y)-{r}, x, 0, mass=r!="C1")
    print("  IIS",tag,"rows/q/bits",price(y),"margin",lower,"private marks",sorted(ps))
    return len(y)


def full_table():
    print("\nTable, exact cutoff, deletion tests")
    total = drops = count = 0
    for n, size, p, t, q, d, ns, lb, rate, rho, hfail, ch_iis, c_iis in TABLE:
        w = support(n)
        total += len(w)
        c = Counter(map(len,w.values()))
        assert (len(w), c[1], c[3], c[4]) == (size,p,t,q)
        dc, ps = cube(n)
        assert (dc,len(ps)) == (d,ns)
        hits = Counter()
        hbad = []
        for m,f in w.items():
            assert phi(f,ps) <= int(len(f)==1)
            if len(f) == 3:
                hits[len(ps.intersection(f))] += 1
            if (-1)**len(f)*(len(ps.intersection(f))-1) > int(len(f)==1):
                hbad.append(m)
        assert hits[0]==0 and all(len(w[m]) == 4 for m in hbad)
        assert sum(phi(f,ps) for f in w.values()) == lb == p-hits[2]-2*hits[3]
        assert len(hbad) == hfail
        if n == 100002:
            assert hbad == [46189,55913,62491]
        assert abs(F(lb*100,p)-F(rate)) <= F(1,20)
        assert abs(F(lb,1+ns)-F(rho)) <= F(1,200)
        # The least factor of a hard-to-see composite is also a lower bound
        # on the cutoff: below it that composite has the same rows as a prime.
        cut = []
        for signed in (True,False):
            marks = {f[0] for f in w.values() if len(f)>1 and (not signed or len(f)==3)}
            least = max(marks)
            m0 = next(m for m,f in w.items() if f[0] == least and len(f)>1 and
                      (not signed or len(f)==3))
            assert all(m>least for m in w) and all(m0 % a for a in range(2,least))
            assert not signed or len(w[m0])==3
            # Exact primal witness below cutoff: replace each prime by m0.
            # For d=1 the signs agree when needed. Every 1<d<least vanishes.
            vals = [((len(f)%2) if signed else 1)*(1-len(marks.intersection(f)))
                    for f in w.values()]
            assert all(v <= int(len(f)==1) for v,f in zip(vals,w.values()))
            assert sum(vals) > 0
            # Also reconstruct a full redistribution at the last losing D.
            reduced = {m: 1 for m,f in w.items() if len(f)>1}
            reduced[m0] += p
            # The unchanged composites cancel; compare only the moved columns.
            assert sum(reduced.values()) == len(w)
            assert all(len(w[m])>1 for m in reduced)
            # Every moved prime is >least, hence has C_1=1, H_1=-1
            # and zero entries at all 1<d<least. Test the whole vector.
            assert all(SPF[m] == m > least for m,f in w.items() if len(f)==1)
            for d0 in range(1,least):
                assert row("C"+str(d0),m0) == int(d0==1)
                if signed:
                    assert row("H"+str(d0),m0) == -int(d0==1)
            cut.append((least,m0,sum(vals)))
        if n == 60666:
            assert [item[0] for item in cut] == [29, 199]
        print(n, "size/P/T/Q", (size,p,t,q), "D/S", (d,ns),
              "triple 1/2/3 hits", tuple(hits[i] for i in (1,2,3)),
              "phi", lb, "rho", F(lb,1+ns), "H violations", hbad,
              "signed/unsigned (Dcrit, invisible m, lower at Dcrit)",cut)
        for tag,claim in (("CH",ch_iis),("C",c_iis)):
            if claim:
                drops += check_iis_table(n, w, tag, claim)
                count += 1
    assert (total, count, drops) == (11123, 19, 153)
    print("Table totals",len(TABLE),"support points",total,"IIS",count,"deletions",drops)
    return total


def signed_phase(w):
    print("\nIP-19: optimize over all physical columns")
    assert N == 60666 and len(w) == 1787 and len(REF) == 20
    assert RAW["window"] == ["1/4","3/4"] and RAW["signed"] and RAW["cutoff"] == 280
    assert len(REF)==len(RAW["reference"]) and len(B)==len(RAW["weights"])==20
    assert sum(len(w[m])==1 for m in REF)==1
    assert sum(len(w[m])==3 for m in REF)==9
    assert sum(any(m%d==0 for m in w) for d in range(1,314))*2 == 138
    triples = {m:f for m,f in w.items() if len(f)==3}
    ps = {q for f in triples.values() for q in f}
    big = {f[-1]:m for m,f in triples.items() if f[-1]>280}
    assert big == {281:40183,311:44473,313:44759}
    assert all(sum(q in f for q in big)==int(m in big.values()) for m,f in triples.items())
    assert set(big.values()) <= B.keys() and all(t==1 for t in B.values())
    small = ps-set(big)
    assert max(ps)==313 and len(ps)==50
    assert all((3*row("O1",m) - sum(row("O"+str(p),m) for p in small)
                == 3*(len(f)==1) + int(m in big.values())) for m,f in w.items())
    assert 3*dot("O1",REF)-sum(dot("O"+str(p),REF) for p in small)==3
    # In any legal solution, 3 = 3 P + sum_{q unseen} x_{11*13*q}.
    # Reference has no big hits and each newly observed O_q fixes one to 0.
    for k in range(4):
        for observed in combinations(big, k):
            missing = sorted(set(big)-set(observed))
            rows = [a+str(d) for d in range(1,314) if d not in missing for a in "CH"]
            cone = {m: 1 for m in B if m not in big.values()}
            if missing:
                cone[big[missing[0]]] = 3
            else:
                cone = REF.copy()
            redistribution(w, REF, rows, cone, int(k==3))
            # The box optimum is attained by convex mixing off the large
            # columns and filling each unseen large column to capacity 1.
            box = {m: (F(3-k,3)*B.get(m,0)+F(k,3)*REF.get(m,0))
                   for m in (set(B)|set(REF))-set(big.values())}
            box.update({big[q]:1 for q in missing})
            redistribution(w, REF, rows, box, F(k,3), cap=True)
            binary = B if not k else REF
            redistribution(w, REF, rows, binary, int(k>0), cap=True)
            assert all(t==1 for t in binary.values())
            print("  observe",observed,"cone, box, binary",int(k==3),F(k,3),int(k>0))
    # Objective concerns mass, not the identity of 15227.
    alt = REF.copy()
    del alt[15227]
    other = next(m for m in w if len(w[m]) == 1 and m not in REF)
    alt[other] = 1
    redistribution(w, REF, rows, alt, 1, cap=True)
    assert other == 15233
    print("  alternative optimal prime",other)
    phi_r = sum(phi(w[m],cube(N)[1]) for m in REF)
    assert phi_r == -8
    print("  original reference cube",phi_r)
    # 51 odd rows / 102 standard CH rows give the exact prime indicator.
    y51 = {"O1": 1, **{"O"+str(p): -F(1,3) for p in sorted(ps)}}
    y102 = {a+r[1:]: F(z,2)*v for r,v in y51.items() for a,z in [("C",1),("H",-1)]}
    minorant(w,REF,y102,1)
    assert all(sum(row(r,m)*z for r,z in y102.items()) == int(len(fs)==1)
               for m,fs in w.items())
    assert price(y102) == (102,6,209)
    print("  expanded exact indicator",price(y102))
    return ps


def check_saved(w,ps):
    print("\nExact rational IIS witnesses")
    data = load_data("iis.json")
    expected = {"odd":(46,3,96), "mixed":(48,3,100),
                "sparse":(40,6,150), "CH53":(53,6,164)}
    assert data.keys() == expected.keys()
    total = 0
    for name,cert in data.items():
        assert set(cert) == {"x","y","v","drops"}
        y = {r:rational(t) for r,t in cert["y"].items()}
        assert all(r[1:] == str(int(r[1:])) for r in y)
        assert all(r[0] in ("O" if name=="odd" else "CH") and 1<=int(r[1:])<=313 for r in y)
        if name=="odd":
            omitted = {139,157,193,197,227}
            assert all(17 in f for f in w.values() if len(f)==3 and omitted.intersection(f))
            assert y == {"O1": 1, **{"O"+str(q):-F(1+(q==17),3) for q in ps-omitted}}
            assert price(y) == (46,3,96)
        value = rational(cert["v"])
        assert set(y)==set(cert["drops"]) and value == F(1,3)
        assert price(y) == expected[name]
        minorant(w, REF, y, value)
        x = parse_weights(cert["x"])
        redistribution(w, REF, y, x, value)
        for r,drop in cert["drops"].items():
            x = parse_weights(drop)
            redistribution(w, REF, set(y)-{r}, x, 0, mass=r!="C1")
        total += len(y)
        print(" ", name, "rows/q/bits",price(y),"exact min",value,
              "zero witnesses",len(y),"C1 explicitly used", "C1" in y)
    assert total == 187
    print("  rational deletion witnesses checked", total)


def analytic_diagnostics(w):
    print("\nScope and counterexamples")
    n = 60666
    _, marks = cube(n)
    # Same N and same (P,T,semiprimes) as signed.json, a different subset.
    triples = [m for m,f in w.items() if len(f)==3 and f[0]==11 and f[1]>35][:9]
    new_ref = {m:1 for m in REF if len(w[m])!=3}
    new_ref.update(dict.fromkeys(triples,1))
    assert triples == [24013,24827,25069,26609,28897,30217,31537,32153,32923]
    assert len(new_ref)==20 and sum(len(w[m])==3 for m in new_ref)==9
    assert sum(phi(w[m],marks) for m in new_ref)==1
    tmax = max(f[0] for f in w.values() if len(f)==3)
    assert tmax==29
    y = {"O1":1, **{"O"+str(p):-1 for p in marks if p<=tmax}}
    minorant(w,new_ref,y,1)
    m0 = next(m for m,f in w.items() if len(f)==3 and f[0]==tmax)
    assert m0 == 42253
    alt = new_ref.copy()
    del alt[15227]
    alt[m0]=1
    redistribution(w,new_ref,[a+str(d) for a in "CH" for d in range(1,tmax)],alt,0,cap=True)
    print("  same N and 1:9 => Dcrit",tmax,"zero below via",m0,"alternate triples",triples)
    print("  IP-19 fixed-ramp sufficient 9:1 range N >",4*3**17)
    assert 4*3**17 == 516560652
    # At m=16907 the second factor exceeds the pointwise cube root.
    f=w[16907]
    assert f==(11,29,53) and f[1]**3>16907 and phi(f,marks)==-1
    print("  fixed vs moving cube cutoff",16907,f)
    # Original filter with fifth roughness cannot be reused unmodified at 1/6.
    assert 231 in support(314,6) and gcd(314,231)==1 and 3**5>231 and 3**5<=314
    assert phi(factors(231),cube(314,5)[1])==1 and phi(factors(231),cube(314,6)[1])==0
    print("  sixth-root filter test",314,231,factors(231),314-231)
    for n,m in [(20000,1015),(20130,9889)]:
        assert phi(factors(m),cube(n)[1])==1
        assert SPF[n-m] != n-m and m not in support(n)
        print("  stated warning",n,m,"central",n<4*m<3*n,
              "prime complement",SPF[n-m]==n-m,"gcd",gcd(n,m))
    # 1/2 the square, u=15x-4, v=15y-4.  Integrate each term of three
    # geometric polynomials for 1/(4+u), 1/(4+v), 1/(7-u-v).
    d=30
    m=[sum(F(2*(-1)**j,4**(j+1)*(j+k+1)) for j in range(k%2,d+1,2))
       for k in range(d+1)]
    v=1-F(15,2)*sum(F(comb(i,j),7**(i+1))*m[j]*m[i-j]
                    for i in range(d+1) for j in range(i+1))
    rad=F(2,3)*(2*F(1,4)**(d+1)+F(2,7)**(d+1))
    lo,hi=F("0.723334692213017"),F("0.723334692213018")
    assert lo < v-rad <= v+rad < hi
    print("  integral only: 0.723334692213017 < 1-I < 0.723334692213018")


def main():
    if not __debug__:
        raise RuntimeError("Replay requires enabled assertions")
    full_table()
    w = support(N)
    ps = signed_phase(w)
    check_saved(w,ps)
    analytic_diagnostics(w)
    print("\nPASS: exact finite checks and integral enclosure; no arithmetic limit inferred.")


if __name__ == "__main__":
    main()

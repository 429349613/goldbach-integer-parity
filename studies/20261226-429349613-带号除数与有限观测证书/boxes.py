"""Exact bounded-variable LPs and integer witnesses for divisor observations.

Each accepted LP is checked by replaying the original rows and a matching
dual bound. Integer claims use finite enumeration or exact cuts.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions required")

def sieve(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for m in range(p*p, limit + 1, p):
                if least[m] == m:
                    least[m] = p
    return least

L = sieve(200004)

def factors(m):
    a = []
    while m > 1:
        p = L[m]
        m //= p
        a.append(p)
    return tuple(a)

CENTRAL = (1, 3, 4)
SHORT = (9, 10, 20)

@lru_cache(None)
def support(n, window=CENTRAL):
    """m in (a*n/d, b*n/d), 2 <= m <= n-2, squarefree fifth-rough."""
    a, b, d = window
    assert n % 2 == 0 and 4 <= n < len(L) and 0 <= a < b <= d
    out = {}
    for m in range(max(2, n*a//d + 1), min(n-1, (n*b+d-1)//d)):
        if L[n-m] == n-m and L[m]**5 > n:
            fs = factors(m)
            if len(set(fs)) == len(fs):
                assert 1 <= len(fs) <= 4 and prod(fs) == m
                out[m] = fs
    return out

def trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % k != 0 for k in range(3, isqrt(n)+1, 2))

def independent_window(n):
    """Reconstruct from trial division, without L, for the new witnesses."""
    out = {}
    for m in range(n//4 + 1, (3*n+3)//4):
        if not trial_prime(n-m):
            continue
        a = []
        u, d = m, 2
        while d*d <= u:
            while u % d == 0:
                a.append(d)
                u //= d
            d += 1
        if u > 1:
            a.append(u)
        if len(a) == len(set(a)) and a[0]**5 > n:
            out[m] = tuple(a)
    return out

def features(m, fs, D, signed, extra=''):
    """Use E=(C+H)/2, O=(C-H)/2, an invertible signed row change."""
    tag = ('O' if len(fs) % 2 else 'E') if signed else 'C'
    ds = [1]
    for p in fs:
        ds += [z*p for z in ds if z*p <= D]
    rows = [(tag, d) for d in sorted(ds)]
    if extra and m % 4 == 1 and (extra == 'B' or len(fs) % 2):
        assert extra in ('B', 'OB')
        rows.append((extra, 1))
    return tuple(rows)

def raw_check(W, R, D, signed, extra, weights, U=None, integer=False):
    """Uncompressed replay on *all* C_d, H_d, optional mod-4 row."""
    assert len(set(R)) == len(R) and set(R) <= W.keys()
    assert weights.keys() <= W.keys()
    assert all(x >= 0 and (U is None or x <= U) and
               (not integer or F(x).denominator == 1) for x in weights.values())
    diff = {m: weights.get(m, 0) - int(m in R) for m in W}
    diff = {m: x for m, x in diff.items() if x}
    for d in range(1, D+1):
        assert not sum(x for m,x in diff.items() if m % d == 0), ('C', d)
        if signed:
            assert not sum((-1)**len(W[m])*x for m,x in diff.items()
                           if m % d == 0), ('H', d)
    if extra:
        assert not sum(x for m,x in diff.items() if m % 4 == 1 and
                       (extra == 'B' or len(W[m]) % 2))
    return sum(x for m,x in weights.items() if len(W[m]) == 1)

def bounded_lp(A, b, c, upper):
    """Exact primal bounded-variable simplex, sparse Gauss-Jordan tableaux.

    Initially the identity columns are a basis. Their penalty is a search aid
    only. Primal feasibility and the equality to the original unpenalized
    dual computed from scratch certify every accepted result.
    """
    m, n = len(b), len(c)
    penalty = 1 << (m + 10)
    basis = [n+i for i in range(m)]
    basic = set(basis)
    rows = [row | {n+i: F(1)} for i,row in enumerate(A)]
    x = [F(0)]*n + list(map(F,b))
    caps = upper + [None]*m
    reduced = list(map(F,c)) + [F(0)]*m
    for row in rows:
        for j,v in row.items():
            if j < n:
                reduced[j] -= penalty*v
    for step in range(20000):
        # Least indexed improving variable, then least indexed limiting one.
        j = next((k for k,r in enumerate(reduced) if k not in basic and
                  ((x[k] == 0 and r < 0) or (x[k] > 0 and r > 0))), None)
        if j is None:
            break
        s = 1 if x[j] == 0 else -1
        assert s == 1 or x[j] == caps[j]
        limits = []
        if caps[j] is not None:
            limits.append((caps[j], j, None))
        for i,k in enumerate(basis):
            a = rows[i].get(j,0)*s
            if a > 0:
                limits.append((x[k]/a, k, i))
            if a < 0 and caps[k] is not None:
                limits.append(((caps[k]-x[k])/(-a), k, i))
        delta, leaving, pivot = min(limits)
        assert delta >= 0
        for i,k in enumerate(basis):
            x[k] -= rows[i].get(j,0)*s*delta
        x[j] += s*delta
        if pivot is None:
            continue
        p = rows[pivot][j]
        new_row = {k:a/p for k,a in rows[pivot].items()}
        for i,row in enumerate(rows):
            if i != pivot and j in row:
                scale = row[j]
                for k,v in new_row.items():
                    t = row.get(k,0) - scale*v
                    if t:
                        row[k] = t
                    else:
                        row.pop(k,None)
        old = reduced[j]
        for k,v in new_row.items():
            reduced[k] -= old*v
        rows[pivot] = new_row
        basis[pivot] = j
        basic.remove(leaving)
        basic.add(j)
    else:
        raise RuntimeError("Pivot limit")
    assert all(a == 0 for a in x[n:]), "Artificial columns must disappear"
    assert all(t >= 0 and (u is None or t <= u) for t,u in zip(x[:n],upper))
    assert all(sum(x[k]*v for k,v in row.items()) == h for row,h in zip(A,b))
    dual = [penalty-r for r in reduced[n:]]
    return x[:n], dual

SOLVES = 0

def optimize(W, R, D, signed=False, U=None, extra=''):
    """Equal columns aggregate exactly; a capped class has total capacity U|J|."""
    global SOLVES
    R = frozenset(R)
    assert R <= W.keys() and D > 0 and (U is None or U >= 1)
    groups = defaultdict(list)
    b = Counter()
    for m,fs in W.items():
        obs = features(m, fs, D, signed, extra)
        groups[obs, int(len(fs) == 1)].append(m)
        if m in R:
            b.update(obs)
    # Each transformed row is nonnegative. A zero target kills every
    # incident column. Lift the reduced dual to the omitted columns below.
    zero = {r for obs,cost in groups for r in obs if not b[r]}
    groups = {key:points for key,points in groups.items() if zero.isdisjoint(key[0])}
    tags = sorted({r for obs,cost in groups for r in obs})
    row_id = {r:i for i,r in enumerate(tags)}
    A = [{} for _ in tags]
    c, caps = [], []
    for j,((obs,cost),values) in enumerate(groups.items()):
        for r in obs:
            A[row_id[r]][j] = F(1)
        c.append(cost)
        caps.append(None if U is None else F(U*len(values)))
    x, y = bounded_lp(A, [b[r] for r in tags], c, caps)
    dual = {r:v for r,v in zip(tags,y) if v and
            not (r[0] == 'E' and extra != 'B')}  # E block costs zero if uncoupled
    weights = {}
    for mass,values in zip(x,groups.values()):
        for m in values:
            if not mass:
                break
            a = mass if U is None else min(mass, F(U))
            weights[m] = a
            mass -= a
        assert mass == 0
    val = raw_check(W, R, D, signed, extra, weights, U)
    # Recompute all inequalities without aggregating. Validate the box dual.
    prices = {m:sum(dual.get(k,0) for k in features(m,fs,D,signed,extra))
              for m,fs in W.items()}
    if zero:
        penalty = max(0,max(prices.values()))
        if penalty:
            dual.update({r:-penalty for r in zero})
            prices = {m:sum(dual.get(k,0) for k in features(m,fs,D,signed,extra))
                      for m,fs in W.items()}
    excess = sum(max(0,x-int(len(W[m])==1)) for m,x in prices.items())
    assert U is not None or excess == 0
    cert = sum(prices[m] for m in R) - (U or 0)*excess
    assert val == cert, (D, signed, U, extra, val, cert)
    SOLVES += 1
    return val, weights, dual


A18 = (10387,10439,11297,13079,13889,14257,14467,14573,14839,15023,15049,6049,6103,6107,6127,6169)
B18 = (5059,5083,5353,5423,5767,5893,6919,8437,8987,10127,11609,6049,6103,6107,6127,6169)


# The mod4 column means one *bare* row.
# (n, |W|, P1, P3, S, T, Dmax, unsigned D*_cone,D*_box2,
#  v_cone,v_box2 at Dmax, signed D*_cone,D*_bare,v_box2(1))
TABLE = [
 (846,58,14,16,26,2,25,19,1,24,25,5,5,28),
 (848,29,7,7,14,1,25,17,5,12,12,5,1,13),
 (852,60,14,14,29,3,25,19,5,21,21,5,5,25),
 (2010,136,32,40,61,3,38,31,1,63,63,7,7,69),
 (2012,61,12,12,32,5,38,29,7,17,17,5,5,19),
 (2016,133,31,31,66,5,38,31,5,48,51,5,5,57),
 (4014,187,56,48,74,9,54,47,1,84,86,11,11,95),
 (4016,90,23,23,40,4,54,41,1,38,38,7,1,42),
 (10002,414,88,92,207,27,86,79,7,121,125,13,13,153),
 (10004,209,47,47,102,13,86,83,7,71,71,11,11,81),
 (20136,669,164,164,309,32,122,113,11,243,251,17,17,296),
]

def support_stats(W):
    a = Counter((len(fs),m%4) for m,fs in W.items())
    return tuple((a[k,1], a[k,3]) for k in range(1,5))

def table_check():
    print("TABLE | n | support P(1,3) S T Dmax | D* cone/box2 | end cone/box2 | D* signed/bare | signed box2(1) | onset values")
    for expected in TABLE:
        n = expected[0]
        W = support(n)
        (p1,p3),s,t,q = support_stats(W)
        assert sum(q) == 0
        D = isqrt(3*n//4)
        @lru_cache(None)
        def value(d, sign, U, extra):
            return optimize(W,W,d,sign,U,extra)[0]
        def onset(sign=False,U=None,extra=''):
            lo,hi = 0,D
            # A_D has nested rows, so adjacent optimums suffice to certify D*.
            while hi-lo>1:
                mid = (hi+lo)//2
                if value(mid,sign,U,extra) > 0:
                    hi = mid
                else:
                    lo = mid
            left = value(lo,sign,U,extra) if lo else None
            right = value(hi,sign,U,extra)
            assert left in (None,0) and right > 0
            starts.append(str(right))
            return hi
        starts = []
        got = (n,len(W),p1,p3,sum(s),sum(t),D,onset(),onset(U=2),
               value(D,False,None,''),value(D,False,2,''),onset(True),
               onset(True,None,'B'),value(1,True,2,''))
        print('table', *got, '|', *starts)
        assert got == expected, (got, expected)
        assert got[-1] == p1+p3-sum(t)
        if n == 20136:
            assert value(11,False,2,'') == 50 and value(11,False,None,'') == 0
    reflected = {848:(7,7),852:(14,14),2012:(12,12),2016:(31,31),
                 4016:(23,23),4020:(61,61),10004:(47,47),20136:(164,164),
                 40016:(145,145),60668:(186,186),2010:(32,40),4014:(56,48),
                 40014:(310,334),60666:(376,386)}
    for n, exp in reflected.items():
        W = support(n)
        p, s, t, q = support_stats(W)
        assert p == exp
        primes = {m for m,fs in W.items() if len(fs) == 1}
        assert {n-m for m in primes} == primes
        if n % 4 == 0:
            assert p[0] == p[1] and all(m != n-m and m%4 != (n-m)%4 for m in primes)
        else:
            assert all(m%4 == (n-m)%4 for m in primes)
        if n == 4020:
            assert (len(W),sum(s),sum(t),optimize(W,W,1,True,2)[0]) == (246,115,9,113)
        if n == 60668:
            assert t == (32,40)
    print("reflection | 14 checked | 4020 full signed box2(1)=113 | 60668 T=(32,40)")


CASE = [(846,383,385,SHORT,13,34),(848,229,385,CENTRAL,17,34),
        (852,233,385,CENTRAL,19,34),(2010,907,1001,CENTRAL,31,76),
        (2012,523,715,CENTRAL,29,54),(2016,523,715,CENTRAL,31,54)]

def min_integer_pair(W, R, D, signed=False):
    """C1=2 hence all integer candidates are pairs, possibly repeated."""
    def sig(m):
        return Counter(features(m,W[m],D,signed))
    target = sig(R[0]) + sig(R[1])
    tags = {m:sig(m) for m in W}
    survivors = [m for m,r in tags.items() if r <= target]
    results = {}
    # For each first point, the second must have the complementary vector.
    # The cheapest two in each class suffice, even if repeats are excluded.
    by_signature = defaultdict(list)
    for m in survivors:
        by_signature[frozenset(tags[m].items())].append(m)
    cheapest = {key: sorted(items,key=lambda m: (len(W[m])==1,m))[:2]
                for key,items in by_signature.items()}
    for m in survivors:
        for k in cheapest.get(frozenset((target-tags[m]).items()),()):
            assert tags[m] + tags[k] == target
            cost = int(len(W[m]) == 1) + int(len(W[k]) == 1)
            for mode in (['Z','01'] if m != k else ['Z']):
                if mode not in results or cost < results[mode][0]:
                    results[mode] = cost,(m,k)
    assert len(results) == 2
    for mode,(cost,pair) in results.items():
        assert raw_check(W,R,D,signed,'',Counter(pair),
                         None if mode == 'Z' else 1,True) == cost
    return results

def unsigned_checks():
    for n,q,t,window,first,last in CASE:
        W = support(n,window)
        R = (q,t)
        assert len(W[q]) == 1 and len(W[t]) == 3
        a,b,c = W[t]
        hits = []
        for D in range(1,a*b+1):
            # Reoptimize instead of assuming a candidate t is the entire support.
            int_pair = min_integer_pair(W,R,D)
            vals = [optimize(W,R,D,False,U)[0] for U in (None,1)]
            costs = [int_pair[m][0] for m in ('Z','01')]
            assert 0 <= vals[0] <= vals[1] <= costs[1] <= 1
            if vals == [0,0] and costs == [1,1]:
                hits.append(D)
            if D in (c, first, last, a*b):
                print("unsigned", n, "D",D,"cone box1 Z 01", *vals, *costs,
                      "integer witness",int_pair['01'][1])
        assert hits == list(range(first,last+1))
        # Beyond the final D=a*b a positive LP minimum persists by nesting.
        assert vals == [1,1] and costs == [1,1]
        print("unsigned interval",n,"R",R,"exact gap",hits[0],hits[-1])
    W = support(416,(6,415,416))
    R = (19,385,133)
    S = W[385]
    D = 13
    assert S == (5,7,11) and 11 <= D < 35 and 19 > D
    assert all(fs[0] <= D for m,fs in W.items() if len(fs)>1)
    assert all(not (len(sm)==2 and set(sm) <= set(S))
               for m,fs in W.items() if len(fs) > 1
               for sm in [tuple(p for p in fs if p<=D)])
    for i,m in zip(S,(85,217,187)):
        assert len(W[m]) == 2 and [p for p in W[m] if p <= D] == [i] and m not in R
    x = {19:1,385:1,7:1}
    assert raw_check(W,R,D,False,'',x,1,True) == 2
    assert raw_check(W,R,D,False,'',{133:1,385:F(1,2),85:F(1,2),
                                    217:F(1,2),187:F(1,2)},1) == 0
    actual = sum(x.values()) - sum(v for m,v in x.items() for p in S if m%p==0)
    claimed = sum(x.get(m,0) for m,fs in W.items() if len(fs)==1) - 2*x[385]
    assert (actual,claimed) == (-1,0)
    print("Unsigned parity counterexample N=416 W",len(W),"D=13 R",R,"binary w",x,"LHS",actual,
          "claimed RHS",claimed,"correct P_{>D}=1")


def mod4_checks():
    print("mod4 | n | P,S,T,Q by residue | D=1 cone: B vs joint OB")
    tests = [(692,0,5),(848,1,7),(4016,7,23),(11088,39,133)]
    for n, left,right in tests:
        W = support(n)
        p, s, t, q = support_stats(W)
        assert t[0] > 0 and not t[1] and s[1] > 0
        bare = optimize(W,W,1,True,None,'B')[0]
        joint = optimize(W,W,1,True,None,'OB')[0]
        print("mod4",n,p,s,t,q,bare,joint)
        assert bare == left == max(0,p[1]-s[0]-q[0])
        assert joint == right == p[1]
        if n == 692:
            assert raw_check(W,W,1,True,'B',{235:13,385:11}) == 0
            assert optimize(W,W,4,True,None,'B')[0] == 0
            assert optimize(W,W,5,True,None,'B')[0] > 0
        if n == 11088:
            ts = [m for m,fs in W.items() if len(fs)==3]
            assert ts == [5681,6409,7429]
            print("N=11088 T=(3,0)", ts)

def fmt(d):
    return ' '.join(f'{k}={v}' for k,v in sorted(d.items()) if v)

def ip_checks():
    W = support(20136)
    assert raw_check(W,B18,70,True,'',dict.fromkeys(A18,1),1,True) == 0
    assert raw_check(W,B18,141,False,'',dict.fromkeys(A18,1),1,True) == 0
    assert raw_check(W,B18,79,True,'',dict.fromkeys(B18,1),1,True) == 1
    S = {p for fs in W.values() for p in fs if p<=79}
    T = {p for fs in W.values() if len(fs)%2 for p in fs if p<=79}
    assert len(S) == 18 and len(T) == 17 and S-T == {61}
    y = {m:(1-F(sum(p in T for p in fs),3)) if len(fs)%2 else F(0)
         for m,fs in W.items()}
    exc = {m:v for m,v in y.items() if v > int(len(W[m])==1)}
    assert exc == {14443:F(1,3),14729:F(1,3)}
    assert sum(y[m] for m in B18) == 1
    for U,ans in [(None,F(1,4)),(1,F(1,3)),(2,F(1,4))]:
        val,w,dual = optimize(W,B18,79,True,U)
        assert val == ans and 0 < val <= 1
        mass = w.get(14443,0)+w.get(14729,0)
        assert mass == (2 if U == 1 else F(9,4))
        print("IP18 D=79 U", U, "min",val,"mass(14443,14729)",mass,
              "ILP min 1 by ceiling and reference")
        print("  primal",fmt(w))
        print("  odd dual",fmt({d:a for (tag,d),a in dual.items() if tag=='O'}))
    print("IP18 S17",sorted(T),"slacks",fmt(exc),"dual 1-2/3=1/3")
    W = support(60666)
    R = (15227,15433,16159,16907,17459,21793,23309,24769,25259,25597,
         26063,26077,26123,26147,26167,26179,26329,26363,26413,26483)
    X = (38533,39559,40183,41239,42029,42143,42253,43529,44473,44759)+R[10:]
    assert raw_check(W,R,280,True,'',dict.fromkeys(X,1),1,True) == 0
    print("IP19 signed D=280 unchanged reference | cone/box1/box2/Z/01 all 0, explicit binary upper bound")
    W = support(846, SHORT)
    assert len(W)==8
    assert raw_check(W,(385,389,397),29,False,'',{407:1,413:1,415:1},1,True)==0
    print("short.json unchanged reference | cone/box1/box2/Z/01 all 0 | gap requires changed R")
    for m in (1309,1463):
        assert raw_check(support(2010),(907,1001),13,False,'',{559:1,m:1},1,True)==0
    print("N=2010 D=13 bad2 | 559 plus either 1309 or 1463 is an exact binary witness")


def mask_lemma():
    """Reference prime + triple. There are 128 candidate composite mask families."""
    gaps = []
    for bits in range(128):
        masks = [r for r in range(7) if bits & (1<<r)] + [7]
        cols = masks + [0]  # Last column is the reference prime.
        matrix = [{j:F(1) for j in range(len(cols))}]
        matrix += [{j:F(1) for j,mask in enumerate(cols) if mask & a} for a in (1,2,4)]
        rhs = [2,1,1,1]
        complement = any(7-r in masks for r in masks)
        for bound in (None, F(1)):
            x,y = bounded_lp(matrix,rhs,[0]*len(masks)+[1],[bound]*len(cols))
            excess = [sum(y[k]*row.get(j,0) for k,row in enumerate(matrix))
                      - int(j==len(masks)) for j in range(len(cols))]
            assert bound or max(excess)<=0
            assert x[-1] == sum(a*b for a,b in zip(rhs,y)) - (bound or 0)*sum(max(0,t) for t in excess)
            assert (not x[-1] and not complement) == (masks==[1,2,4,7])
        if not x[-1] and not complement:
            gaps.append(masks)
    assert gaps == [[1,2,4,7]]
    print("mask lemma | 128 families x 2 LPs | unique fractional-only family", gaps)

def search_signed(limit=95306):
    """Exhaust the specified balanced two-point family, not arbitrary R.

    Let t=p*q*r, p<q<r<=D<p*q. At a gap all three singleton masks are
    mandatory. The singleton r needs two distinct primes s,z>D. Thus
    4*r*s*z < 3*n < 12*t. All relevant triple factors are <3*r, because
    the other two factors have product at least p*q. Group D by its last
    prime d: no nonprime divisor of a retained triple is <=D.
    """
    R = 1
    while 4*(R+1)**3 < 3*limit:
        R += 1
    primes = [x for x in range(3,3*R+1,2) if L[x]==x]
    small = [x for x in primes if x<=R]
    checked, below, groups = 0,0,0
    hits = []
    for p,q,r in combinations(small,3):
        t = p*q*r
        high = min(4*t,p**5,limit+1)
        for i,d in enumerate(small):
            if not r<=d<p*q:
                continue
            s,z = primes[i+1:i+3]
            low = 4*r*s*z//3+1
            if low>=high:
                break
            groups += 1
            pool = [x for x in primes if d<x<3*r]
            singles = [[a*x*y for x,y in combinations(pool,2) if 4*a*x*y<3*high]
                       for a in (p,q,r)]
            bad = [a*b*x for a,b in combinations((p,q,r),2) for x in pool if 4*a*b*x<3*high]
            bad += [x*y*w for x,y,w in combinations(pool,3) if 4*x*y*w<3*high]
            for n in range(low+low%2,high,2):
                if L[n-t] != n-t:
                    continue
                checked += 1
                below += n <= 60668
                def present(m):
                    assert m > n//4
                    return 4*m < 3*n and L[n-m] == n-m
                if any(map(present,bad)):
                    continue
                partners = tuple(next(filter(present,group),0) for group in singles)
                if not all(partners):
                    continue
                W = support(n)
                prime = next((m for m,f in W.items() if len(f)==1 and m>d),None)
                if prime is not None:
                    hits.append((n,d,min(s-1,p*q-1,prime-1),prime,t,partners))
    hits.sort()
    assert [(n,d,u,t) for n,d,u,m,t,pts in hits] == [
        (89344,37,40,33263),(90184,37,40,33263),
        (92680,37,40,33263),(95306,37,40,24679)]
    assert (groups,checked,below) == (10,6448,931)
    assert [(n,q,t,tuple(sorted(w))) for n,_,_,q,t,w in hits] == [
        (89344,22367,33263,(55883,62651,65231)),
        (90184,22637,33263,(54653,55883,65231)),
        (92680,23189,33263,(62651,63017,65231)),
        (95306,23827,24679,(51127,57523,71299))]
    print("signed two-point scan | limit",limit,"candidate (p,q,r,d) groups",groups,
          "after support bound + source primality",checked,
          "of which N<=60668",below,"| hits",len(hits))
    return hits

def verify_signed_gap(W,n,D,prime,t,partners,extra=()):
    """All physical columns. Check the integer obstruction with a rank-1 CG cut."""
    S = set(W[t])
    assert len(S)==3 and max(S)<=D and min(a*b for a,b in combinations(S,2))>D
    assert len(W[prime])==1 and prime>D
    R = (prime,t)+extra
    assert len(set(R)) == len(R)
    assert all(len(W[m])==3 and len([a for a in W[m] if a<=D])==1 for m in extra)
    w = {m:F(1,2) for m in (t,)+partners}
    assert set(w).isdisjoint(extra)
    w.update(dict.fromkeys(extra,1))
    assert raw_check(W,R,D,True,'',w,1) == 0
    assert raw_check(W,R,D,True,'',dict.fromkeys(R,1),1,True)==1
    val = optimize(W,R,D,True,1)[0]
    assert val == 0  # cone and any U >= 1 also attain 0
    # H1=-C1 eliminates the entire even layer. All nonselected prime rows
    # are zero. Consequently the following is the *entire* odd composite fiber.
    classes = defaultdict(list)
    for m,fs in W.items():
        f = tuple(p for p in fs if p<=D)
        if len(fs)==3 and set(f)<=S:
            classes[f].append(m)
        if len(fs)==1:
            assert m>D
    assert set(classes)=={(a,) for a in S} | {W[t]}
    assert classes[W[t]]==[t]
    assert all(m in classes[tuple(a for a in W[m] if a<=D)] for m in extra)
    # Tight CG cuts on the original equality system. With
    # L=(C1-sum_{p in S} C_p)/2, round L and -L down independently.
    # Columns killed by zero rows can be omitted after rounding.
    survivors = [m for arr in classes.values() for m in arr]
    def lin(m):
        return F(1-sum(p in S for p in W[m]),2)
    b = sum(lin(m) for m in R)
    assert b == F(-1,2) and b//1 == -1 and (-b)//1 == 0
    live = survivors+[m for m,fs in W.items() if len(fs)==1]
    assert all(lin(m)//1 == -int(m==t) for m in live)  # -x_t <= -1
    assert all((-lin(m))//1 == int(m==t)-int(len(W[m])==1) for m in live)  # x_t - P <= 0
    # Exhaust all surviving 0/1 subsets compatible with a zero prime mass.
    count_binary = 0
    for subset in combinations(survivors,len(R)):
        count_binary += 1
        assert any(sum(m%p==0 for m in subset)!=sum(m%p==0 for m in R) for p in S)
    if not extra:
        assert min_integer_pair(W,R,D,True)['Z'][0] == 1
    # The parity obstruction applies for all integer masses (including no cap).
    if D == 37:
        print("signed gap | N",n,"W",len(W),"D",D,"R",R,
              "half/one",fmt(w),"C1",len(R),"H1",-len(R),
              "tag rows",{p:sum(m%p==0 for m in R) for p in sorted(S)},
              "survivors",sorted(survivors),"binary trials",count_binary,
              "| cone=box1=0; Z=01=1")

def signed_checks():
    mask_lemma()
    for n,d,top,prime,t,partners in search_signed():
        W = support(n)
        assert W == independent_window(n)
        assert len(W) == {89344:1269,90184:1279,92680:2100,95306:1335}[n]
        print("trial-division support matched",n,"D interval",d,top,
              "P,S,T,Q",tuple(map(sum,support_stats(W))))
        for D in range(d,top+1):
            verify_signed_gap(W,n,D,prime,t,partners)
            if n == 95306:
                assert partners == (57523,51127,71299)
                verify_signed_gap(W,n,D,prime,t,partners,(46483,70219,58609))


def scale_bounds(n):
    """Bracket sqrt(n)/log(n)^2 via the positive odd series for atanh."""
    def log_interval(t):
        x = (t-1)/(t+1)
        assert 0 <= x <= F(1,3)
        part = sum(2*x**(2*k+1)/(2*k+1) for k in range(12))
        return part,part + 2*x**25/(25*(1-x*x))
    a = n.bit_length()-1
    lo2,hi2 = log_interval(F(2))
    lo,hi = log_interval(F(n,1<<a))
    lo,hi = lo+a*lo2,hi+a*hi2
    t = isqrt(n*10**12)
    return F(t,10**6)/hi**2, F(t+1,10**6)/lo**2

def robust():
    """D=1, exact C1, H1 error <= e, U=2. Lower bounds plus explicit optima."""
    for n in (100002,100004,200002,200004):
        W = support(n)
        P,S,T,Q = map(sum,support_stats(W))
        lo,hi = scale_bounds(n)
        r = lo*1000//1
        assert hi*1000 < r+1
        # The interval [r/1000, (r+1)/1000] safely encloses the requested scale.
        lowerr,upperr = F(r,1000),F(r+1,1000)
        def best(err):
            v = max(F(0),P-T-err/2,len(W)-2*(S+Q+T))
            odd = max(P+T-err/2,len(W)-2*(S+Q),F(0))
            left = {1:v, 3:odd-v, 0:len(W)-odd}
            x = {}
            for m,f in W.items():
                k = len(f) if len(f)%2 else 0
                x[m] = min(F(2),left[k])
                left[k] -= x[m]
            assert not any(left.values()) and all(0<=a<=2 for a in x.values())
            assert sum(x.values())==len(W)
            assert abs(sum((a-1)*(-1)**len(W[m]) for m,a in x.items()))<=err
            assert sum(a for m,a in x.items() if len(W[m])==1)==v
            return v
        exact = optimize(W,W,1,True,2)[0]
        assert best(F(0)) == exact == P-T
        lower,upper = best(upperr),best(lowerr)
        assert lower > 0 and lower <= upper
        assert lower == {100002:F("980.807"),100004:F("473.807"),
                         200002:F("868.499"),200004:F("1867.499")}[n]
        assert best(2*(P-T))==0
        print("robust",n,"W",len(W),"P S T Q",P,S,T,Q,
              "slack",2*T,"P-T",P-T,"epsilon in",lowerr,upperr,
              "Box2 minimum in",lower,upper,"zero at",2*(P-T))

def main():
    table_check()
    mod4_checks()
    unsigned_checks()
    ip_checks()
    signed_checks()
    robust()
    assert SOLVES == 893
    print("PASS | exact primal-dual support LPs",SOLVES,
          "+ 256 abstract LPs | no asymptotic claim")

if __name__ == '__main__':
    main()

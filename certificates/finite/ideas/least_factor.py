"""Recompute the two-axis least-factor model. Python 3.12+, standard library only, no network.

All arithmetic that decides a result is integral or rational. The profile
calculation uses validated polynomial residuals, not a numerical ODE solver.
The LP below is explicitly a finite model, not an arithmetic theorem.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from heapq import heappop, heappush
from itertools import combinations_with_replacement, product
from math import gcd, isqrt


@dataclass(frozen=True)
class Bound:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def box(a):
        if isinstance(a, Bound):
            return a
        return Bound(Q(a), Q(a))

    def __neg__(self):
        return Bound(-self.hi, -self.lo)

    def __add__(self, b):
        b = self.box(b)
        return Bound(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-self.box(b))

    def __rsub__(self, a):
        return self.box(a) - self

    def __mul__(self, b):
        b = self.box(b)
        v = [x * y for x, y in product((self.lo, self.hi), (b.lo, b.hi))]
        return Bound(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = self.box(b)
        assert b.lo * b.hi > 0
        return self * Bound(1 / b.hi, 1 / b.lo)

    def __rtruediv__(self, a):
        return self.box(a) / self

    def sign(self):
        assert self.lo > 0 or self.hi < 0
        return 1 if self.lo > 0 else -1

    def rounded(self, digits=12):
        def near(x):
            return round(x * 10**digits)
        k = near(self.lo)
        assert k == near(self.hi), (self.lo, self.hi)
        a, b = divmod(abs(k), 10**digits)
        return f'{"-" if k < 0 else ""}{a}.{b:0{digits}d}'

    def decimal(self, digits=12):
        return Q(self.rounded(digits))


SCALE = 10**48
DEG = 116
# On t=(j+x)/2, 0 <= x <= 1, enclose Fbar(t) (k=0), fbar(t) (k=1).
# The normalized delay equations are (j-2+x)*g'(x)=h(x) with h the other
# polynomial shifted back by one. The L1 coefficient sum of the exact
# residual bounds the absolute error of the differential equation.
@cache
def piece(j, k):
    assert j >= 2 and k in (0, 1)
    if j < 4:
        return ((1 - k) * SCALE,) + (0,) * DEG, 0
    prev, e0 = piece(j - 1, k)
    h, e1 = piece(j - 2, 1 - k)
    d = j - 2
    c = [sum(prev)]
    for n in range(DEG):
        c.append((h[n] - n * c[n]) // ((n + 1) * d))
    residual = sum(abs(d * (n+1) * c[n+1] + n*c[n] - h[n]) for n in range(DEG))
    residual += abs(DEG*c[-1] - h[-1])
    # Integrating to any x <= 1 adds at most (residual + lag error)/d.
    return tuple(c), e0 + (residual + e1 + d - 1) // d


@cache
def value(t, k):
    j = int(2*t)
    x = 2*Q(t) - j
    assert 0 <= x < 1
    c, eps = piece(j, k)
    # Integer Horner by rounding down incurs at most DEG more units.
    p = c[-1]
    for a in reversed(c[:-1]):
        p = a + (p*x.numerator)//x.denominator
    return Bound(Q(p - eps, SCALE), Q(p + eps + DEG, SCALE))


def F(t):
    return value(Q(t), 0)


def f(t):
    return value(Q(t), 1)


def B(t):
    return F(t) + f(t)


def signed(t):
    return f(t) - F(t)


def logq(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        return -logq(1/x)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    return f(1+x) + n*f(3)   # fbar(1+x) = log x on [1,2].


def int_rho(u):
    """Integrate rho(t)=Fbar(t+1)-fbar(t+1) exactly up to error bounds."""
    u = Q(u)
    ans = Bound.box(0)
    for j in range(2, 3 + int(2*u)):
        x = min(Q(1), 2*u + 2-j)
        if x <= 0:
            continue
        pc, ep = piece(j, 0)
        qc, eq = piece(j, 1)
        v = sum(Q(a-b, i+1) * x**(i+1) for i, (a, b) in enumerate(zip(pc, qc)))
        err = x*(ep+eq)
        ans += Bound((v-err)/(2*SCALE), (v+err)/(2*SCALE))
    return ans


def root(fn, lo, hi, rounds=60):
    a, b = Q(lo), Q(hi)
    s0 = fn(a).sign()
    assert s0 == -fn(b).sign()
    for _ in range(rounds):
        m = (a + b)/2
        if fn(m).sign() == s0:
            a = m
        else:
            b = m
    return Bound(a, b)


def monotone(fn, t):
    return Bound(fn(t.lo).lo, fn(t.hi).hi)


def c_cost(w):
    return 1 + 4*F(Q(w)/2) - B(w)


def margin(u, w, b):
    c = c_cost(w)
    return 4*f(Q(u)/2) - c*(B(u)-1) - (4-c)*logq(1/Q(b)-1)


CUT = Q(21, 50)
H = logq(1/CUT-1)
MID = B(10)-1-H
J = B(6)-1-H


def profiles():
    print('A | Validated normalized delay equations on [1,16]')
    e = max(piece(j,k)[1] for j in range(2,33) for k in (0,1))
    assert e+DEG < SCALE//10**28
    print(f'piece_length=1/2 degree={DEG} scale={SCALE} max_uniform_error_units={e} extra_Horner_units<={DEG}')
    # Selberg step stationary point. Do not infer a global maximum here.
    t0 = root(lambda t: (t/(t-1)-logq(t-1))*int_rho(t/4) -
              (t/4)*logq(t-1)*signed(t/4+1), 7, 8)
    r0 = 2 * monotone(lambda x: logq(x-1), t0)*monotone(lambda x: int_rho(x/4), t0)/t0
    print('Selberg_step_stationary U=' + t0.rounded() + ' u=' + (1/t0).rounded() + ' ratio=' + r0.rounded())
    assert r0.lo > Q('0.785319339') and r0.hi < Q('0.785319348')
    t1 = root(lambda t: (t-2)*F(t/2) - (t-1)*logq(t-1)*f(t/2-1), 6, 8)
    r1 = monotone(lambda x: logq(x-1), t1)/(2*monotone(lambda x: F(x/2),t1))
    assert r1.rounded(6) == '0.857669'
    assert ((Q('7.2622')-2)*F(Q('7.2622')/2)-(Q('7.2622')-1)*logq(Q('6.2622'))*f(Q('7.2622')/2-1)).lo > 0
    print('linear_step_max U=' + t1.rounded() + ' u=' + (1/t1).rounded() + ' ratio=' + r1.rounded())
    print('U  B(U)  4*f(U/2)  4*F(U/2)  c_U  R_NM  parity_gap')
    for t in (6, 8, 10, 12, 14, 16):
        hi, lo = 4*F(Q(t,2)), 4*f(Q(t,2))
        r = (B(t)+signed(t))/hi
        assert lo.hi < B(t).lo and B(t).hi < hi.lo and r.hi < 1
        print(t, *(v.rounded() for v in (B(t), lo, hi, c_cost(t), r, hi-2*f(t))))
    r = root(lambda t: 4*f(t/2)-B(t)+1, 4, 6)
    print('c=1,b=1/2 first_zero U=' + r.rounded() + ' a=' + (1/r).rounded())
    assert r.rounded(6) == '5.258414'
    b0 = root(lambda b: 1 - 3*logq(1/b-1), Q(2,5), Q(1,2))
    b12 = root(lambda b: margin(10,12,b), Q(2,5), Q(1,2))
    rel = 1/(3*logq(5))
    print('b_crit(10,12)=' + b12.rounded() + ' b_iterated_limit=' + b0.rounded()
          + ' limiting_share=' + rel.rounded())
    # At b=1/2 the high slice is empty.
    k = margin(Q(53,10),10,Q(1,2))
    assert k.rounded(5) == '0.00807'
    print('K(5.3,10,0.50)=' + k.rounded())
    print('U W  b  K_single  K_delete_both  wminus_deficit_single  K_single_minus_deficit')
    for u,w in ((8,10), (10,10), (10,12), (10,14), (12,14), (14,16)):
        for b in (Q(19,50), Q(2,5), CUT, Q(47,100), Q(1,2)):
            ell = logq(1/b-1)
            one = margin(u,w,b)
            gap = (1+signed(u)-ell)*(1+signed(w))
            two = one - (B(u)-1-ell)*ell
            assert (one-gap).hi < 0
            print(u, w, str(b), *(v.rounded() for v in (one, two, gap, one-gap)))
    one = margin(10,12,CUT)
    assert one.rounded(5) == '0.01875'
    print('b=21/50, U=10, W=12 :')
    print('threshold_MC=' + (MID*(B(12)-1)-one).rounded(), 'dropped_MH=' + (MID*H).rounded())
    cost = (4-c_cost(12))*H
    print('ell=' + H.rounded() + ' net_loss=' + cost.rounded() +
          ' nominal_MC=' + (MID*(B(12)-1)).rounded() +
          ' rel_tolerance=' + (one/(MID*(B(12)-1))).rounded())
    print('joint-limit warning: U*(c_W-1) need not tend to zero for arbitrary paths')
    for w in (8,10,12,14,16):
        tau = c_cost(w)-1
        n = int(1/tau.lo)+1
        assert (tau*n).lo > 1
        print('W',w,'U',n,'U*(c_W-1)',(n*tau).rounded(7))
    target = 2*logq(Q(53,47))
    print('unit_check angular HL/H_N=' + target.rounded() +
          ' 4x/H_N=' + (4*target).rounded() +
          ' goal_multiplier=' + (Q(697,1000)/target).rounded())



def full_box_countermodel():
    """An exact zero-PP witness preserving all cells which avoid H."""
    x, y = Q(11,20), Q(9,20)
    assert x+y == 1
    assert (J*H-x).lo > 0
    assert (H*H-(x-y)).lo > 0
    assert (H+y-Q(12,5)*H).hi < 0
    assert (2*logq(Q(53,47))*(1+y/H)).hi < Q(697,1000)
    assert (B(6)-x-4*f(3)).lo > 0 and B(6).hi < 4
    print('B | continuum zero-PP witness (entries ordered P,L,S,J,H)')
    delta = [[Q(0) for j in range(5)] for i in range(5)]
    for i,j,v in [(0,0,-1),(0,3,x),(0,4,y),(3,4,-x),(4,4,x-y)]:
        delta[i][j] = delta[j][i] = Q(v)
    for row in delta:
        assert sum(row) == 0
        print('delta', *row)
    assert all(delta[i][j]==0 for i in (1,2,3) for j in (1,2,3))
    print('JH_remains='+(J*H-x).rounded(), 'PH/HL='+(1+y/H).rounded(),
          'HH/HL='+(1+(x-y)/(H*H)).rounded(),
          '47/100_price/HN='+(2*logq(Q(53,47))*(1+y/H)).rounded())


def simplex(rows, objective):
    """Maximize obj.z subject to A z <= b for *free* z, with b >= 0.

    Each z is split into two nonnegative variables. Integer dictionary
    pivots with a common denominator (fraction-free elimination). Every
    answer is certified by primal feasibility and matching dual objective.
    """
    n = len(objective)
    m = len(rows)
    nb = list(range(2*n))
    basic = list(range(2*n, 2*n+m))
    a = [r + [-v for v in r] + [b] for r,b in rows]
    a.append(objective + [-v for v in objective] + [0])
    den = 1
    assert all(r[-1] >= 0 for r in a)
    for steps in range(10000):
        k = min((j for j in range(2*n) if a[-1][j] > 0), key=nb.__getitem__, default=-1)
        if k < 0:
            break
        r = -1
        for i,row in enumerate(a[:-1]):
            if row[k] <= 0:
                continue
            if r == -1 or (row[-1]*a[r][k], basic[i]) < (a[r][-1]*row[k], basic[r]):
                r = i
        assert r >= 0
        pivot = a[r]
        p = pivot[k]
        for i,row in enumerate(a):
            if i == r:
                continue
            z = row[k]
            if z == 0 and p == den:
                continue
            row[:] = [(p*v-z*u)//den for u,v in zip(pivot,row)]
            row[k] = -z
        pivot[k] = den
        den = p
        basic[r],nb[k] = nb[k],basic[r]
    else:
        raise AssertionError('pivot limit')
    z = [0]*n
    for i,u in enumerate(basic):
        if u < 2*n:
            z[u%n] += a[i][-1]*(1 if u < n else -1)
    dual = [0]*m
    for j,u in enumerate(nb):
        if u >= 2*n:
            dual[u-2*n] = -a[-1][j]
    assert min(dual) >= 0
    assert all(sum(c*x for c,x in zip(row,z)) <= b*den for row,b in rows)
    assert all(sum(row[j]*c for (row,b),c in zip(rows,dual)) == den*objective[j] for j in range(n))
    assert sum(b*c for (row,b),c in zip(rows,dual)) == -a[-1][-1] == sum(v*x for v,x in zip(objective,z))
    return Q(-a[-1][-1],den), steps


def mask_lps(b, mode):
    """Exhaust all 2^7 selections of unordered cells in M x C."""
    scale = 10**12
    def near(z):
        return int(z.decimal()*scale)
    ell = near(logq(1/b-1))
    mass = [scale, near(B(12))-near(B(10)), near(B(10))-near(B(6)), near(B(6))-scale-ell, ell]
    labels = 'PLSJH'
    edges = list(combinations_with_replacement(range(5),2))
    boxes = [(i,j) for i,j in edges if i and (i in (2,3) or j in (2,3))]
    assert len(boxes)==7
    names = [labels[i]+labels[j] for i,j in boxes]
    def ev(i,j):
        r = [0]*len(edges)
        r[edges.index((min(i,j),max(i,j)))] = 1
        return r
    def aggregate(I,J):
        return list(map(sum,zip(*(ev(i,j) for i in I for j in J))))
    nom = [mass[i]*mass[j] for i,j in edges]
    rows = []
    def add(r, lo=None, hi=None):
        y = sum(x*c for x,c in zip(nom,r))
        if hi is not None:
            rows.append((r, hi-y))
        if lo is not None:
            rows.append(([-v for v in r], y-lo))
    for i,j in edges:
        add(ev(i,j),lo=0)
    add(aggregate([0],[0,2,3,4]),lo=near(4*f(5))*scale)
    add(ev(0,4),hi=4*ell*scale)
    add(aggregate([2,3],range(5)),hi=near(4*F(6))*(mass[2]+mass[3]))
    if mode == 'stress':
        # Additional assumptions in this stress test are NOT arithmetic inputs.
        for i,mass_i in enumerate(mass):
            total = sum(mass)*mass_i
            add(aggregate([i],range(5)),total,total)
            for t,js in ((1/b,[0,4]), (6,[0,3,4]), (10,[0,2,3,4])):
                add(aggregate([i],js),near(4*f(Q(t)/2))*mass_i,near(4*F(Q(t)/2))*mass_i)
            for j,a0,a1 in ((1,5,6),(2,3,5)):
                add(ev(i,j),near(4*(F(a1)-F(a0)))*mass_i,near(4*(f(a1)-f(a0)))*mass_i)
        for i,j in edges:
            add(ev(i,j),hi=4*mass[i]*mass[j])
    choices = {}
    maxpivots = 0
    for mask in range(128):
        constraints = rows + [([-v for v in ev(i,j)],0) for k,(i,j) in enumerate(boxes) if (mask>>k)&1]
        gain, pivots = simplex(constraints,[-v for v in ev(0,0)])
        maxpivots = max(maxpivots,pivots)
        choices[mask] = 1-gain/(scale*scale)
        assert 0 <= choices[mask] <= 1
        for k in range(7):
            if (mask>>k)&1:
                assert choices[mask] >= choices[mask^(1<<k)]
    if mode=='literal':
        assert abs(choices[127]-max(0,margin(10,12,b).lo)) < Q(1,10**10)
    avoid_h = sum(1<<k for k,(i,j) in enumerate(boxes) if j != 4)
    if b == CUT:
        assert choices[avoid_h] == 0
    def val(x):
        return Bound.box(x).rounded()
    print('grid',mode,'b',str(b),'certified',len(choices),'positive',sum(v>0 for v in choices.values()),
          'Dmin(all)',val(choices[127]),'Dmin(no-H)',val(choices[avoid_h]),'max_pivots',maxpivots)
    frontier = [s for s,v in choices.items() if v>0 and all(choices[s^(1<<k)]==0 for k in range(7) if s&(1<<k))]
    for s in frontier:
        print('  minimal',s,','.join(c for k,c in enumerate(names) if s&(1<<k)), 'Dmin',val(choices[s]))
    for cost in ('area','near_H_x4','diagonal_x4'):
        def price(s):
            return sum(mass[i]*mass[j]*(4 if (cost=='near_H_x4' and j==4) or
                       (cost=='diagonal_x4' and i==j) else 1) for k,(i,j) in enumerate(boxes) if s&(1<<k))
        best = min(frontier,key=lambda s:(price(s), s),default=None)
        if best is not None:
            print('  cost',cost,'mask',best,'cost_value',val(Q(price(best),scale**2)))
    return choices


def grids():
    print('C | Free symmetric 5 x 5 LP. Every result has exact primal-dual equality.')
    print('order=PLSJH mask bits increasing=LS,LJ,SS,SJ,SH,JJ,JH. Coefficients rounded at 1e-12.')
    for b in (Q(19,50), Q(2,5), CUT):
        a = mask_lps(b,'literal')
        z = mask_lps(b,'stress')
        assert all(a[k]<=z[k] for k in a)



def transport(left, right, price, forbid_pp=False):
    """Complete bipartite transportation except for equal composite labels.
    Solve by min-cost flow with integral potentials; verify the full dual.
    """
    u, v = sorted(left), sorted(right)
    n,m = len(u),len(v)
    total = sum(left.values())
    assert total == sum(right.values())
    if total==0:
        return 0
    s,t=n+m,n+m+1
    adj=[[] for _ in range(t+1)]
    def edge(a,b,cap,c):
        fwd = [b,cap,c,len(adj[b])]
        rev = [a,0,-c,len(adj[a])]
        adj[a].append(fwd)
        adj[b].append(rev)
        return fwd
    for i,p in enumerate(u):
        edge(s,i,left[p],0)
    for j,q in enumerate(v):
        edge(n+j,t,right[q],0)
    candidates = []
    for i,p in enumerate(u):
        for j,q in enumerate(v):
            if p == q and (p!=1 or forbid_pp):
                continue
            c = price(p,q)
            assert 0 <= c <= 2
            fwd = edge(i,n+j,total+1,c)
            candidates.append((i,j,c,fwd))
    pot=[0]*(t+1)
    sent=0
    while sent < total:
        inf=10**9
        dist=[inf]*(t+1)
        dist[s]=0
        heap=[(0,s)]
        parent=[None]*(t+1)
        while heap:
            d,a=heappop(heap)
            if d!=dist[a]:
                continue
            for e in adj[a]:
                b,cap,c,r=e
                if cap==0:
                    continue
                w=c+pot[a]-pot[b]
                assert w>=0
                if d+w<dist[b]:
                    dist[b]=d+w
                    parent[b]=(a,e)
                    heappush(heap,(d+w,b))
        assert dist[t] < inf
        pot=[x+min(d,dist[t]) for x,d in zip(pot,dist)]
        path=[]
        b=t
        while b!=s:
            a,e=parent[b]
            path.append(e)
            b=a
        amount=min(e[1] for e in path)
        for e in path:
            e[1]-=amount
            adj[e[0]][e[3]][1]+=amount
        sent+=amount
    check_u,check_v=Counter(),Counter()
    val=0
    for i,j,c,e in candidates:
        z=total+1-e[1]
        assert z>=0
        d=pot[n+j]-pot[i]
        assert c>=d and (not z or c==d)
        check_u[u[i]]+=z
        check_v[v[j]]+=z
        val+=z*c
    assert check_u==left and check_v==right
    assert val == (sum(pot[n+j]*right[q] for j,q in enumerate(v)) -
                   sum(pot[i]*left[p] for i,p in enumerate(u)))
    return val


def ip22(n, spf):
    # True unit-weight source, not the selected N=60666 reference set.
    patterns=Counter()
    types=Counter()
    for m in range(n//4+1,(3*n-1)//4+1):
        if spf[n-m]!=n-m or spf[m]**5<=n:
            continue
        x=m
        factors=[]
        while x>1:
            factors.append(spf[x])
            x//=spf[x]
        if len(set(factors))<len(factors):
            continue
        types[len(factors)]+=1
        if len(factors)%2 and len(factors)>1:
            patterns[tuple(d for d in range(2,281) if m%d==0)]+=1
    assert max(types)<=4
    # 2 C_odd = C-H, 2 C_even = C+H. Leave even rows exact using the
    # original distribution. Only odd composites may replace primes.
    cols=list(patterns)
    weights=list(patterns.values())
    size=len(cols)
    rows=[]
    for i,w in enumerate(weights):
        r=[0]*size
        r[i]=-1
        rows.append((r,w))
    rows.append(([1]*size,types[1]))
    for d in range(2,281):
        v=[int(d in c) for c in cols]
        if any(v):
            rows.extend(((v,0),([-x for x in v],0)))
    gain,steps=simplex(rows,[1]*size)
    lower=types[1]-gain
    assert lower>0
    print('IP22-signed N',n,'types',sorted(types.items()),'d=1..280',
          'odd_masks',size,'steps',steps,'min_P',lower,
          'max_prime_replacement',gain)


def finite(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for j in range(p*p,n+1,p):
                if spf[j]==j:
                    spf[j]=p
    cap= n**21
    def mid(p):
        return int(p!=1 and p**10>n and p**50<cap)

    def label(x, support):
        p=spf[x]
        if p==x:
            return 1
        if support=='SV61':
            q=x//p
            return p if p**6>n and p<q and spf[q]==q else 0
        return p if p**12>n else 0

    def rate(p,q):
        return mid(p)*int(q!=1)+mid(q)*int(p!=1)

    def pp(p,q):
        return int(p==q==1)

    for support in ('SV61','R12_unit'):
        pairs=[]
        for x in range(n//3+1,(2*n-1)//3+1):
            if gcd(x,n)!=1:
                continue
            a,b=label(x,support),label(n-x,support)
            if a and b:
                assert a!=b or a==1
                pairs.append((x,a,b))
        C=len(pairs)
        P=sum(p==1 for x,p,q in pairs)
        M=sum(mid(p) for x,p,q in pairs)
        T=sum(mid(p) for x,p,q in pairs if q!=1)
        G=sum(pp(p,q) for x,p,q in pairs)
        Lp=sum(p==1 and q!=1 and q**10<=n for x,p,q in pairs)
        Hp=sum(p==1 and q!=1 and q**50>=cap for x,p,q in pairs)
        assert G==P-Lp-Hp-M+T
        print('data',support,n,'size',C,'P',P,'M',M,'G',G,'T',T,'PL',Lp,'PH',Hp)
        for d in (1,5):
            counts=[Counter() for _ in range(d)]
            for x,p,q in pairs:
                counts[x%d][p]+=1
            Gmin=0
            lower=0
            upper=0
            for a in range(d):
                b=(n-a)%d
                if a>b:
                    continue
                left,right=counts[a],counts[b]
                factor=1 if a==b else 2
                # a!=b: take the reflected table to be the transpose.
                # a==b: average with the transpose (real nonnegative model).
                g=transport(left,right,pp)
                assert g==0
                Gmin += factor*g
                lo=transport(left,right,rate,True)
                hi=2*sum(left.values())-transport(left,right,lambda p,q:2-rate(p,q),True)
                lower+=Q(factor*lo,2)
                upper+=Q(factor*hi,2)
            assert 0 <= lower <= upper <= M
            # Check all nominal extrema against row/column identities.
            assert upper <= C-2*P and lower>=M-P
            print('  d',d,'min_G',Gmin,'T_at_zero',[str(lower),str(upper)],
                  'single_T_tolerance',max(0,T-upper),'true_T_reproducible',lower<=T<=upper)
    ip22(n,spf)


def all_checks():
    profiles()
    full_box_countermodel()
    grids()
    print('D | Finite reoptimization: no fixed coupling, exact primal and dual checks')
    for n in (65538,200002):
        finite(n)
    print('PASS: finite statements, conditional budget and countermodel only')


if __name__ == '__main__':
    all_checks()

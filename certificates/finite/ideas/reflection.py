"""Independent finite audit of g-2d-reflection-lattice-cusp-mask.

Default replay uses only the Python standard library and the integer witnesses.
--diagnostics also runs the optional Sinkhorn and spectral comparisons (NumPy, SciPy).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import gcd, isqrt, log, sqrt, fsum
from pathlib import Path
from random import Random

DIAGNOSTICS = False

if not __debug__:
    raise RuntimeError("Assertions are required; run without -O.")

NS = (40014, 65546, 200002)
REF = {  # C, U, D, distinct large factors, strict SV-61 C and U; direct-mask and full-mask counts
    40014: (2666, 1007, 432, 454, 1836, 879, 3502, 3526),
    65546: (2185, 789, 272, 549, 1460, 662, 5176, 5252),
    200002: (4761, 1814, 714, 1097, 3486, 1610, 15232, 15400),
}
CERT = {}
DEST = Path(__file__).resolve().with_name("integer_witnesses.json")


def sieve(n):
    """Sieve the smallest and largest prime factors, Omega, and Moebius."""
    lo, hi = [0] * (n + 1), [0] * (n + 1)
    for p in range(2, n + 1):
        if lo[p] == 0:
            for j in range(p, n + 1, p):
                lo[j] = lo[j] or p
                hi[j] = p
    om, mu = [0] * (n + 1), [0] * (n + 1)
    mu[1] = 1
    for j in range(2, n + 1):
        t = j // lo[j]
        om[j] = 1 + om[t]
        mu[j] = -mu[t] if t % lo[j] else 0
    return lo, hi, om, mu


class Core:
    """R = full double rough interval. S = the actual SV-61 units and strict P2."""
    def __init__(self, n, factors, mode):
        lo, hi, om, mu = factors
        self.n, self.mode, self.hi, self.mu = n, mode, hi, mu
        self.lo, self.om = lo, om
        eligible = {x for x in range(n // 3 + 1, (2*n + 2) // 3)
                    if lo[x]**6 > n and
                    (mode == "R" or (gcd(x, n) == 1 and
                     (lo[x] == x or (om[x] == 2 and lo[x] < hi[x]))))}
        self.X = X = {x for x in eligible if n-x in eligible}
        self.P = P = {x for x in X if x == hi[x]}
        self.A = A = {x for x in X-P if 3*hi[x]**2 > n}
        self.B = X-P-A
        self.C, self.U = len(X), len(P)
        self.D = sum(n-x in P for x in P)
        self.w = Counter(hi[x] for x in A)
        self.q = sorted(self.w)
        self.tag = {x: (0 if x in P else hi[x] if x in A else -1) for x in X}
        self.mid = [x for x in X if 2*x == n]
        self.true = {x: n-x for x in X}
        self.aa = sorted(x for x in A if n-x in A and x != n-x)
        assert all(hi[x] != hi[n-x] for x in self.aa)
        assert not set(self.mid) - A and all(self.w[hi[x]] == 1 for x in self.mid)
        assert self.D % 2 == 0 and self.C >= 2*self.U
        assert mode != "S" or (not self.B and not self.mid)

    def summary(self):
        print(f"{self.mode}: C={self.C} U={self.U} D={self.D} u={self.U/self.C:.7f} "
              f"A={len(self.A)} B={len(self.B)} K={len(self.q)} A/C={len(self.A)/self.C:.7f} "
              f"AA_off={len(self.aa)} center={[(x,self.hi[x]) for x in self.mid]} "
              f"V={self.C-2*self.U}")


def crt(n, q, s):
    v, h = q*(n*pow(q, -1, s) % s), q*s
    assert q != s and 3*h > n
    if n < 3*v < 2*n:
        return v
    if n < 3*(v+h) < 2*n:
        return v+h
    return None


def graph(c):
    """Build direct m0-only and full m0 or m0+qs masks; verify by exhaustive integer scan."""
    n, qs, lo = c.n, c.q, c.lo
    direct, full, by_scan = set(), {}, {}
    for q in qs:
        for s in qs:
            if q == s:
                continue
            v = crt(n, q, s)
            if v is not None:
                full[q, s] = v
                if v < q*s:
                    direct.add((q, s))
    Q = set(qs)

    def candidates(x):
        found = set()
        while x > 1:
            if lo[x] in Q:
                found.add(lo[x])
            x //= lo[x]
        return found

    for m in range(n // 3 + 1, (2*n + 2) // 3):
        for q in candidates(m):
            for s in candidates(n-m):
                if q != s:
                    assert (q, s) not in by_scan
                    by_scan[q, s] = m
    assert full == by_scan and all(full[s, q] == n-m for (q, s), m in full.items())
    assert len(direct) == REF[n][-2] and len(full) == REF[n][-1]
    bad = sorted((q, s, m-q*s, m) for (q, s), m in full.items() if (q, s) not in direct)
    assert all(n < 3*q*s < 2*n for q, s, _, _ in bad)
    missed = [m for m in c.aa if (c.hi[m], c.hi[n-m]) not in direct]
    print(f"CRT: m0only={len(direct)} full={len(full)} delta={len(bad)} "
          f"asymmetric_entries={sum((s,q) not in direct for q,s in direct)*2} "
          f"lost_true_AA={len(missed)} example={bad[0]}")
    if n == 40014:
        assert (127, 131, 2286, 18923) in bad
    return direct, full


def dednum(h, k):
    """Return integer 12*k*s(h,k) at coprime inputs, or 0 when h=0 (k prime)."""
    h %= k
    if h == 0:
        return 0
    # Iterate Euclidean reciprocity backwards, using integer arithmetic.
    stack = []
    while h:
        stack.append((h, k))
        h, k = k % h, h
    assert k == 1
    v = 0
    for h, k in reversed(stack):
        w = h*h + k*k + 1 - k*v
        assert w % h == 0
        v = w // h - 3*k
    return v


def ded_brute(h, k):
    # Direct sawtooth product, valid also when h is zero modulo k.
    return F(3 * sum((2*i-k)*(2*(i*h % k)-k) for i in range(1, k)
                     if i*h % k), k*k)


def reduced_sq(n, m0, qs):
    """Squared successive minima, in the lattice scaled by N. No floats."""
    a,b,x,y = qs,0,m0,n
    while True:
        s,t = a*a+b*b, x*x+y*y
        if s > t:
            a,b,x,y = x,y,a,b
            s,t = t,s
        inner = a*x+b*y
        if abs(2*inner) <= s:
            assert abs(a*y-b*x) == n*qs and (n*qs)**2 <= s*t <= 4*(n*qs)**2//3
            return s,t
        z = (2*inner+s)//(2*s)
        x,y = x-z*a,y-z*b


def residual_sq(n, m, m0, qs):
    # The origin is available. y outside {0,1,2} has vertical distance >=2.
    def d2(y):
        r = (m-y*m0) % qs
        return min(r, qs-r)**2 + (1-y)**2*n*n
    d = min(d2(0), d2(1), d2(2))
    assert d <= m*m+n*n and 9*d < 13*n*n
    return d


def diagnostics(c, full):
    n, hi, A, w = c.n, c.hi, c.A, c.w
    # Exact point tests at truth, and the literal h=2 slice of the *same* set.
    for h in [0,2]:
        X = [(x,n+h-x) for x in sorted(A) if n+h-x in A and hi[x] != hi[n+h-x]]
        if not X:
            print(f"geometry h={h}: empty slice")
            continue
        mats, ds, dd, signs, wsum = [], [], [], [], 0
        for m, z in X:
            q,s = hi[m],hi[z]
            e = n*pow(q,-1,s)%s
            a,b = reduced_sq(n,q*e,q*s)
            d = residual_sq(n,m,q*e,q*s)
            ds.append(d)
            f = F(dednum(e,s),s)
            dd.append(f)
            mats.append((q*s/n,sqrt(a)/n,sqrt(b/a),sqrt(d)/n))
            if h == 0:
                assert full[q,s] == m and d == 0 and 9*a < 13*n*n
                wsum += 1-(-1)**(c.om[m]+c.om[z])
                if 9*q*s > 13*n:
                    assert a == n*n+m*m and b > a and 169*b*n*n >= 81*(q*s)**2*a
                if 3*q*s > 2*n:
                    assert e == m//q and 0 < e < s
                    assert f == F(s,e) + F(e,s) + F(1,e*s) - 3 - F(dednum(s,e),e)
                    if f < 0:
                        signs.append((m,q,s,e,str(f)))
            elif h == 2:
                assert d > 0
        size = len(X)
        means = [fsum(col)/size for col in zip(*mats)]
        print(f"geometry h={h}: pairs={size} det={means[0]:.6f} lambda1={means[1]:.6f} "
              f"max_lambda1={max(row[1] for row in mats):.6f} kappa={means[2]:.6f} "
              f"12s={float(sum(dd)/size):.6f} delta={means[3]:.6f} max_delta={sqrt(max(ds))/n:.6f}")
        if h == 0:
            print(f"  negative_12s_main={len(signs)} first={signs[:1]} "
                  f"Wminus/AA_incl_center={wsum}/{size+len(c.mid)}={wsum/(size+len(c.mid)):.6f}")
        if n == 40014 and h == 2:
            assert size == 126

    # Exhaustive off-diagonal product of measured big-factor margins.
    # No claim that this is the pre-existing minimum-factor model.
    wt = sum(w.values())**2 - sum(x*x for x in w.values())
    ded, mass, l1, kap = defaultdict(int), 0, [], []
    for s in c.q:
        col1 = col2 = 0.0
        for q in c.q:
            if q == s:
                continue
            e = n*pow(q,-1,s)%s
            a,b = reduced_sq(n,q*e,q*s)
            u = w[q]*w[s]
            col1 += u*sqrt(a)/n
            col2 += u*sqrt(b/a)
            ded[s] += u*dednum(e,s)
            mass += u*((q,s) in full)
        l1.append(col1)
        kap.append(col2)
    mean = sum(F(x,s) for s,x in ded.items())/wt
    print(f"all ordered off-diagonal products: weight={wt} lambda1={fsum(l1)/wt:.6f} "
          f"kappa={fsum(kap)/wt:.6f} 12s={float(mean):.6f} "
          f"mask_hit={mass}/{wt}={mass/wt:.7f}")


def sigma2(t, X):
    """Second singular value of symmetric T^(-1/2) X T^(-1/2) (diagnostic only)."""
    assert np.allclose(X, X.T, atol=1e-10) and np.max(abs(X.sum(axis=1)-t)) < 1e-8
    d = np.sqrt(t)
    vals = np.linalg.eigvalsh(X/d[:,None]/d[None,:])
    assert abs(vals[-1]-1) < 1e-9
    return max(abs(vals[0]),abs(vals[-2]))


def sinkhorn(c, support, name, full, legacy):
    """One free P row (PP forbidden), K large rows, one free residual B row.
    Off-diagonal large cells are the only mask/cap variables.  All remaining cells vary.
    Support None means the complete off-diagonal graph.  This solves the row-column
    problem, including the *asymmetric* legacy mask for forensic comparison only.
    """
    k, C = len(c.q), c.C
    t0 = [c.U] + [c.w[q] for q in c.q] + [len(c.B)]
    t = np.array(t0,dtype=float)
    j = {q:i+1 for i,q in enumerate(c.q)}
    adjacency = [set() for _ in t0]
    mask = np.ones((k+2,k+2),dtype=bool)
    mask[0,0] = False
    if support is None:
        np.fill_diagonal(mask[:-1,:-1],False)
    else:
        mask[1:-1,1:-1] = False
        for q,s in support:
            mask[j[q],j[s]] = True
            adjacency[j[q]].add(j[s])
    sym = np.array_equal(mask,mask.T)
    assert sym == (name != "m0only")
    if support is None:
        def mul(z, transpose=False):
            v = z.sum()-z
            v[-1] += z[-1]
            return v
    else:
        mat = csr_matrix(mask,dtype=float)
        tr = mat.T.tocsr()

        def mul(z, transpose=False):
            return (tr if transpose else mat) @ z

    # Use independent row and column scalings. Average equivalent symmetric scales.
    e = t/sqrt(C)
    for step in range(1000):
        d = t/mul(e)
        w = t/mul(d,True)
        if np.max(abs(w/e-1)) < 3e-14:
            break
        e = w
    else:
        raise ArithmeticError("Sinkhorn did not converge")
    if sym:
        d = e = np.sqrt(d*e)
    Y = np.outer(d,e)*mask
    assert max(np.max(abs(Y.sum(0)-t)), np.max(abs(Y.sum(1)-t))) < 1e-8

    # Round factors to dyadics.  Compute exact row and column errors, then fix them
    # on B edges.  Z is feasible and X=d e^T mask is a strictly positive dual point
    # on allowed cells. I(Z)-dual(X) <= sum (Z-X)^2 / X / C.
    b = 1 << 48
    den = b*b
    di, ei = ([int(round(z*b)) for z in x] for x in (d,e))

    def integer_mult(v, transpose):
        total = sum(v)
        if support is None:
            return [total-x for x in v[:-1]] + [total]
        u = [total-v[0]] + [v[0]+v[-1]]*k + [total]
        for i,row in enumerate(adjacency):
            for z in row:
                if transpose:
                    u[z] += v[i]
                else:
                    u[i] += v[z]
        return u

    rows = [a*z for a,z in zip(di,integer_mult(ei,False))]
    cols = [a*z for a,z in zip(ei,integer_mult(di,True))]
    assert sum(rows) == sum(cols)
    dr = [m*den-z for m,z in zip(t0,rows)]
    dc = [m*den-z for m,z in zip(t0,cols)]
    fix = {(i,k+1):r for i,r in enumerate(dr[:-1])}
    fix.update({(k+1,i):r for i,r in enumerate(dc[:-1])})
    fix[k+1,k+1] = dr[-1]-sum(dc[:-1])
    gap = F(0)
    for (i,z), v in fix.items():
        old = di[i]*ei[z]
        assert old+v >= 0 and mask[i,z]
        rows[i] += v
        cols[z] += v
        gap += F(v*v, old*den*C)
    assert rows == cols == [mi*den for mi in t0] and gap < F(1,10**22)
    # A crude uniform upper bound avoids reliance on the float primal for feasibility.
    if support is None:
        peak = max(di[1:-1])*max(ei[1:-1])
    else:
        peak = max(di[j[q]]*ei[j[s]] for q,s in support)
    assert 2*peak < den
    # Direct dual evaluation. The bound on the gap above uses integer arithmetic.
    with localcontext() as ctx:
        ctx.prec = 50
        dual = sum(Decimal(m)*(Decimal(di[i]*ei[i]*C)/Decimal(den*m*m)).ln()
                   for i,m in enumerate(t0)) / C + Decimal(sum(dr))/Decimal(C*den)
    info = float(dual)
    vals = Y[mask]
    ex = np.outer(t,t)[mask]/C
    assert abs(info-float(np.dot(vals,np.log(vals/ex)))/C) < 1e-11
    aamax = Y[1:-1,1:-1].max()
    spec = f"{sigma2(t,Y):.7f}" if sym else "n/a"
    print(f"KL {name}: ordered_edges={int(mask[1:-1,1:-1].sum())} "
          f"density={mask[1:-1,1:-1].mean():.8f} symmetric={sym} "
          f"KL={info:.9f} peakAA={aamax:.9f} sigma2={spec} "
          f"exact_primal_dual_gap<1e-22")
    if support is None:
        mass = float(Y[1:-1,1:-1].sum())
        for label,G in [("m0only",legacy),("full",full)]:
            x = fsum(Y[j[q],j[s]] for q,s in G)
            print(f"  unmasked AA mass outside {label}={1-x/mass:.9f}")
    return info


def save_and_check(c, name, pair, full, *, exact_cc=False, mod=1, local=False,
                   no_diag=False, save=True):
    """Check an explicit point permutation; compression preserves every measured margin."""
    X, P, A, hi, n = c.X, c.P, c.A, c.hi, c.n
    assert set(pair) == X and set(pair.values()) == X
    used = Counter()
    for x in X:
        y = pair[x]
        assert pair[y] == x and not (x in P and y in P)
        assert (x+y-n)%mod == 0
        if x not in P and y not in P:
            if exact_cc:
                assert x+y == n
        elif local and x+y != n:
            # Changed pairs are coprime to N and to each other. All local valuations
            # therefore satisfy the support condition of IP-21 (5), including 2.
            assert gcd(x*y,n) == gcd(x,y) == 1
        if x in A and y in A:
            q,s = hi[x],hi[y]
            if q == s:
                assert not no_diag and x == y == n//2
            else:
                assert (q,s) in full
                if exact_cc:
                    assert full[q,s] == x and crt(n,q,s) == x
            used[q,s] += 1
    assert max(used.values(),default=0) <= 1
    assert sum(x not in P and y not in P for x,y in pair.items()) == c.C-2*c.U
    # One row and one column per original point is stricter than labeled margins.
    if save:
        key = f"{n}/{c.mode}/{name}"
        assert key not in CERT
        CERT[key] = [[x,pair[x]] for x in sorted(X) if x <= pair[x]]
    return sum(used.values())


def extremal(c, full, no_diag):
    """Optimize PP, then AA under PP=0. Explicit integer primal attaining counting dual.

    Neither symmetry nor point-level integrality is relaxed in any primal witness.
    Unrestricted counting bounds also apply to all fractional transports. The odd
    adjustment when diagonal AA is forbidden uses integer symmetry.
    """
    n, X, P, A, B = c.n, c.X, c.P, c.A, c.B
    a, b, U, C = len(A), len(B), c.U, c.C
    lower, upper = max(0,2*a-C), min(a, C-2*U)
    fixed = list(c.mid)
    if no_diag:
        assert len(c.mid) == 1 and B
        lower += lower%2
        upper -= upper%2
        fixed = [min(B)]
    assert lower <= upper
    for label,goal in [("min",lower),("max",upper)]:
        pair = {x:x for x in fixed}
        used = set()
        need = goal - sum(x in A for x in fixed)
        assert need%2 == 0

        def add(x,y):
            assert x != y and x not in pair and y not in pair
            pair[x] = y
            pair[y] = x

        # A legal packing of the target size, not an assumption that other cells
        # are absent. The accompanying global dual bounds close both optima.
        for x in c.aa:
            if need == 0:
                break
            if x < n-x:
                add(x,n-x)
                used.add(tuple(sorted((c.hi[x],c.hi[n-x]))))
                need -= 2
        bins = defaultdict(list)
        for x in sorted(A - set(pair)):
            bins[c.hi[x]].append(x)
        for q,s in sorted(full):
            if need == 0:
                break
            if q < s and (q,s) not in used and bins[q] and bins[s]:
                add(bins[q].pop(),bins[s].pop())
                need -= 2
        assert need == 0
        ra,rb = sorted(A-set(pair)),sorted(B-set(pair))
        count = (len(ra)+len(rb)-U)//2
        assert 0 <= count <= min(len(ra),len(rb))
        for _ in range(count):
            add(ra.pop(),rb.pop())
        assert len(ra)+len(rb) == U
        for x,y in zip(sorted(P),ra+rb):
            add(x,y)
        found = save_and_check(c, f"AA_{label}_{'no_diag' if no_diag else 'center_ok'}",
                               pair, full, no_diag=no_diag)
        assert found == goal
    print(f"  extremal no_diag={no_diag}: minPP=0 integer symmetric AA=[{lower},{upper}] "
          f"trueAA={len(c.aa)+len(c.mid)} (endpoints attained)")


def switch(c, mod):
    """Fixed-residue, unit CC two-edge switches. Minimum displacement in this switch family."""
    n, X, P = c.n, c.X, c.P
    demands, offers = defaultdict(list),defaultdict(list)
    for x in sorted(X):
        y = n-x
        if x >= y or gcd(x,n) != 1:
            continue
        r = x if x%mod <= y%mod else y
        if x in P and y in P:
            demands[r%mod].append(r)
        elif x not in P and y not in P:
            offers[r%mod].append(r)
    for d in [demands,offers]:
        for a in d:
            d[a].sort()
    assert sum(map(len,demands.values()))*2 == c.D

    def match(radius):
        assigned = []
        for a,D in sorted(demands.items()):
            E, i = offers[a],0
            for p in D:
                while i < len(E) and E[i] < p-radius:
                    i += 1
                if i == len(E) or E[i] > p+radius:
                    return None
                assigned.append((p,E[i]))
                i += 1
        return assigned

    low,high = -1,n
    assert match(high) is not None
    while high-low > 1:
        mid = (high+low)//2
        if match(mid) is None:
            low = mid
        else:
            high = mid
    assigned = match(high)
    assert match(high-1) is None and 2*len(assigned) == c.D
    pair = dict(c.true)
    for p,x in assigned:
        pair[p],pair[n-p],pair[x],pair[n-x] = n-x,x,n-p,p
    assert high == max(abs(x+y-n) for x,y in pair.items())
    return pair,high


def point_spectrum(c,pair):
    keys = sorted(set(c.tag.values()))
    idx = {q:i for i,q in enumerate(keys)}
    L = np.zeros((len(keys),len(keys)),dtype=float)
    for x,y in pair.items():
        L[idx[c.tag[x]],idx[c.tag[y]]] += 1
    t = L.sum(1)
    val = sigma2(t,L)
    # K >= 2. A disconnected support has a second stationary vector; a connected
    # bipartite graph has eigenvalue -1. This certifies sigma2=1 without floats.
    sides, todo, bip = {0:0}, [0], True
    while todo:
        i = todo.pop()
        for j in np.flatnonzero(L[i]):
            if j not in sides:
                sides[j] = 1 - sides[i]
                todo.append(j)
            elif sides[j] == sides[i]:
                bip = False
    exact_one = len(sides) < len(keys) or bip
    if exact_one:
        assert abs(val-1) < 1e-9
    if c.mode == "S" and (pair is c.true or all((x+y-c.n)%5==0 for x,y in pair.items())):
        assert exact_one
    return val


def changes(c,pair):
    def ms(mapping):
        return (sum(c.mu[y] for x,y in mapping.items() if x in c.P),
                sum(c.mu[x]*c.mu[y] for x,y in mapping.items()),
                sum((-1)**(c.om[x]+c.om[y]) for x,y in mapping.items()))
    return tuple(a-b for a,b in zip(ms(pair),ms(c.true)))


def thin(c,full):
    """Cyclic mixture of exact integer witnesses. Every distinct-endpoint CC pair
    survives with the *same* probability, hence all conditional statistics agree.
    Midpoint (when present) is kept fixed. This test alone imposes no local conditions.
    """
    n, X, P = c.n, c.X, c.P
    pp = sorted(x for x in P if x < n-x and n-x in P)
    cc = sorted(x for x in X-P if x < n-x and n-x in X-P)
    d, k = len(pp),len(cc)
    assert d*2 == c.D and 0 < d < k
    removed = Counter()
    for start in range(k):
        selected = (cc+cc)[start:start+d]
        assert len(set(selected)) == d
        removed.update(selected)
    assert set(removed) == set(cc) and set(removed.values()) == {d}
    # Check an explicit seeded perturbation, without imposing a target spectrum.
    rng = Random(20261226 + n)
    rng.shuffle(cc)
    pair = dict(c.true)
    for p,x in zip(pp,cc):
        pair[p],pair[n-p],pair[x],pair[n-x] = n-x,x,n-p,p
    save_and_check(c,"random_switch",pair,full,exact_cc=True)
    print(f"  cyclic mixture: {k} rotations, all distinct-endpoint CC retention={F(k-d,k)} "
          f"conditional total variation=0.")
    if DIAGNOSTICS:
        print(f"  Seeded single sigma2={point_spectrum(c,pair):.7f}")


def stress(c,full):
    c.summary()
    extremal(c,full,False)
    if c.mid:
        extremal(c,full,True)
    if DIAGNOSTICS:
        print(f"  sigma2_true={point_spectrum(c,c.true):.7f}")
    print(f"  capacity of true PC={c.U-c.D} vs U={c.U}")
    for d in (1,5):
        pair,h = switch(c,d)
        cnt = save_and_check(c,f"switch_d{d}",pair,full,mod=d,exact_cc=True,local=True)
        if DIAGNOSTICS:
            print(f"  sigma2={point_spectrum(c,pair):.7f}")
        print(f"  unit switch d={d}: PP=0 AA={cnt} max|h|={h} "
              f"valuation_support=True "
              f"change(Pmu,mumu,lambda.lambda)={changes(c,pair)}")
    thin(c,full)
    if c.mode == "S":
        for d in (5,7,11,13,17):
            # All PP-free L1 couplings require enough composite slots in each
            # reflective residue. This lower bound needs no geometric assumptions.
            px = Counter(x%d for x in c.P)
            cx = Counter(x%d for x in c.X)
            floor = sum(max(0,px[a]+px[(c.n-a)%d]-cx[a]) for a in range(d))
            if d == 5:
                assert floor == 0
            if floor:
                print(f"  negative control: d={d} forces PP>={floor} by residue counts alone")
                break
        else:
            raise AssertionError("missing negative control")


def main(with_diagnostics):
    global DIAGNOSTICS, np, csr_matrix
    DIAGNOSTICS = with_diagnostics
    if with_diagnostics:
        import numpy as np
        from scipy.sparse import csr_matrix
    for k in range(2,51):
        for h in range(1,k):
            if gcd(h,k) == 1:
                assert F(dednum(h,k),k) == ded_brute(h,k)
    assert ded_brute(1,3) == F(2,3)  # (cot^2(pi/3)+cot^2(2pi/3))/3 = 2/9
    print("Direct 12*s(1,3)=2/3 vs stated cotangent RHS=2/9.")
    print("Origin gives delta^2 <= 1+(m/N)^2 < 13/9 for every central m.")
    print("R = all central double rough; S = SV-61 units with primes and strict semiprimes.")
    print("P=prime; A=large composite; B=remaining composite; all counts ordered.")
    for n in NS:
        print(f"\n=== N={n} ===",flush=True)
        factors = sieve(n)
        c,r = Core(n,factors,"R"),Core(n,factors,"S")
        assert (c.C,c.U,c.D,len(c.q),r.C,r.U) == REF[n][:6] and r.D == c.D
        direct,full = graph(c)
        diagnostics(c,full)
        u = c.U/c.C
        print(f"KL binary I_min={-2*(1-u)*log(1-u)+(1-2*u)*log(1-2*u):.9f}")
        if with_diagnostics:
            k0 = sinkhorn(c,None,"unmasked",full,direct)
            k1 = sinkhorn(c,direct,"m0only",full,direct)
            k2 = sinkhorn(c,full,"full",full,direct)
            print(f"KL increments: m0only={k1-k0:.9f} full={k2-k0:.9f}")
            assert k0 < k2 < k1
        for core in (c,r):
            stress(core,full)
    payload = json.dumps(CERT,sort_keys=True,separators=(",",":"))+"\n"
    assert len(CERT) == 34
    assert json.loads(DEST.read_text(encoding="ascii")) == CERT
    print(f"\nInteger certificates={len(CERT)} canonical SHA256={hashlib.sha256(payload.encode('ascii')).hexdigest()}")
    print("PASS: exact finite count, CRT, lattice, reciprocity and integer checks.")
    if with_diagnostics:
        print("PASS: masked transportation primal-dual gaps.")
    print("Logarithms, roots and singular values are numerical diagnostics. No asymptotic conclusion.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--diagnostics",action="store_true")
    main(parser.parse_args().diagnostics)

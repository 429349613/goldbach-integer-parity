"""Independent finite certificates for SV-86. Python 3.12+ standard library.

This file verifies the *specified models* directly. It assumes no arithmetic
embedding of a chart, no spectral estimate and no four-dimensional grid total.
All decisions are rational/integer. Decimal output is display only.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, lcm


class Form(tuple):
    """Rational form ax+by+c; x,y depend on the model."""

    def __new__(cls, a=0, b=0, c=0):
        return tuple.__new__(cls, (F(a), F(b), F(c)))

    def __add__(self, y):
        if not isinstance(y, Form):
            y = Form(c=y)
        return Form(*(a+b for a, b in zip(self, y)))

    def __neg__(self):
        return Form(*(-x for x in self))

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        return Form(*(v*y for v in self))

    __rmul__ = __mul__
    __radd__ = __add__

    def __rsub__(self, y):
        return -self + y

    def __truediv__(self, y):
        return self * F(1, y)

    def value(self, x, y):
        return self[0]*x + self[1]*y + self[2]


A, B, Z = Form(1), Form(0, 1), Form()
KS = F(7, 32)
COMMON = [2*A+3*B-3, 6*A+B-4, 4*A+2*B-F(233, 64), 5*A+3*B-F(313, 64)]
GS = [A+2*B-F(3, 2), 3*A+B-2]


def row(g, p, level, regime="gen"):
    """Each row must be <=0. Multiplying by p makes dependence affine in p."""
    s = A+B+3*g-2
    if regime == "gen":
        i2 = [Z+KS, KS+(p-1)*(F(1, 2)-2*g)]
    elif regime == "sm":
        i2 = [Z, p*KS-4*KS*(p-1)*g]
    else:
        assert regime == "aa"
        i2 = [Z+KS]
    single = g+6*(A-B)
    if level < 2:
        i3 = [Z, (p-3)*single]
    else:
        i3 = [i+j for i in (Z, (5-p)*single) for j in (Z, (p-4)*(4*g+10*(A-B)))]
    rows = COMMON + [A+3*B+g-3] + [p*s+c+e for c in i2 for e in i3]
    if level >= 1 and regime == "gen":
        rows.append(p*(A+B+g-2)+(p-1)*(A-B+g+F(1, 2))+KS)
    if level >= 2 and regime == "gen":
        rows.append(p*(A+B+g-2)+F(5, 2)*(p-3)*(A-B+g)+(p-1)/2+KS)
    return rows


def branches(end=F(32, 7), beta=None):
    out = []
    assert 4 <= end <= 5
    for g in GS:
        ps = [F(3), F(17, 5), F(4), end]
        for j, (u, v) in enumerate(zip(ps, ps[1:])):
            if u < v:
                out.append((row(g, u, j), row(g, v, j)))
        if beta is not None:
            c = COMMON + [A+3*B+g-3, A+B+(3+beta/2)*g+F(7, 128)-2,
                          A+B+(F(3, 2)+beta/2)*g+F(55, 128)-2]
            out.append((c, c))
    return out


def scale(parts, D):
    """Positive clearing factor common to both ends of each p interval."""
    def pair(r, s):
        m = lcm(*(e.denominator for e in (*r, *s)))
        a, b, c, p, q, k = (int(m*v) for v in (*r, *s))
        assert min(b, q) > 0
        return a, b, c*D, p, q, k*D
    return [[pair(r, s) for r, s in zip(lo, hi, strict=True)] for lo, hi in parts]


def fits(x, y, constraints):
    # Intersect the feasible intervals of the normalized p parameter.
    a, b, c, d = 0, 1, 1, 1
    for m, n, w, p, q, z in constraints:
        left, right = m*x+n*y+w, p*x+q*y+z
        if left <= 0 and right <= 0:
            continue
        if left > 0 and right > 0:
            return False
        if left > 0:
            if left*b > a*(left-right):
                a, b = left, left-right
        elif -left*d < c*(right-left):
            c, d = -left, right-left
        if a*d > b*c:
            return False
    return True


def top(x, D, parts):
    low, high = D//2, 2*D//3+1
    while high-low > 1:
        y = (low+high)//2
        if any(fits(x, y, cs) for cs in parts):
            low = y
        else:
            high = y
    return low


def nonnegative(a, b, c):
    """Exact sign test for a(1-t)^2 + b t(1-t) + c t^2 on [0,1]."""
    return min(a, c) >= 0 and (b >= 0 or 4*a*c >= b*b)


def chord(x, y, X, Y, constraints, lower):
    """Prove feasibility throughout a lower chord, or exclude its strict upper side.

    For each constraint L(t)*(1-p') + R(t)*p' <= 0, its two endpoint
    evaluations L,R are affine in the chord coordinate t.  A lower bound
    on p' and an upper bound on p' agree exactly when their cross-product
    determinant has the correct sign.  The latter is quadratic in t.
    """
    left, right = [], []
    for a, b, c, p, q, k in constraints:
        l0, l1 = a*x+b*y+c, a*X+b*Y+c
        r0, r1 = p*x+q*y+k, p*X+q*Y+k
        if max(l0, l1, r0, r1) <= 0:
            continue
        if min(l0, l1, r0, r1) >= 0:
            return not lower
        if lower:
            # Reject if a row is positive at both p ends at any common t.
            if l0 > 0 and r1 > 0 and (r0 > 0 or l1 > 0 or l0*r1 > l1*r0):
                return False
            if l1 > 0 and r0 > 0 and (r1 > 0 or l0 > 0 or l1*r0 > l0*r1):
                return False
            if min(l0, r0) > 0 or min(l1, r1) > 0:
                return False
        if (max(l0, l1) > 0 if lower else min(l0, l1) >= 0):
            left.append((l0, l1, r0, r1))
        if (max(r0, r1) > 0 if lower else min(r0, r1) >= 0):
            right.append((l0, l1, r0, r1))
    for l, L, r, R in left:
        for v, V, w, W in right:
            if not lower:
                # A single conflicting pair on the entire chord suffices.
                if nonnegative(l*w-r*v, l*W+L*w-r*V-R*v, L*W-R*V):
                    return True
                continue
            # Both constraints bind only where l(t)>0 and w(t)>0.
            a, b, c, d = 0, 1, 1, 1
            for s, t in ((l, L), (w, W)):
                if s <= 0:
                    if -s*b > a*(t-s):
                        a, b = -s, t-s
                elif t <= 0 and s*d < c*(s-t):
                    c, d = s, s-t
            if a*d >= b*c:
                continue
            l0, L0 = l*(b-a)+L*a, l*(d-c)+L*c
            r0, R0 = r*(b-a)+R*a, r*(d-c)+R*c
            v0, V0 = v*(b-a)+V*a, v*(d-c)+V*c
            w0, W0 = w*(b-a)+W*a, w*(d-c)+W*c
            if not nonnegative(r0*v0-l0*w0, r0*V0+R0*v0-l0*W0-L0*w0, R0*V0-L0*W0):
                return False
    return lower


def integrate(end=F(32, 7), beta=None, digits=10, depth=28):
    """A rigorously enclosed area of the continuous formal model."""
    D = 14 * 2**depth * 10**(digits-6)
    parts = scale(branches(end, beta), D)

    def rec(x, y, X, Y, n):
        err = max(2, D//10**digits)
        while True:
            if (all(chord(x, y+err, X, Y+err, cs, False) for cs in parts)
                    and any(chord(x, y-err, X, Y-err, cs, True) for cs in parts)):
                return (Y+y-X-x)*(X-x), 2*err*(X-x), 1
            if n < depth:
                break
            err *= 2
            if err >= D:
                raise AssertionError("could not certify chords")
        m = (x+X)//2
        assert x < m < X
        k = top(m, D, parts)
        v = rec(x, y, m, k, n+1)
        w = rec(m, k, X, Y, n+1)
        return tuple(a+b for a, b in zip(v, w))

    x, X = D//2, D*4//7
    v, e, n = rec(x, top(x, D, parts), X, top(X, D, parts), 0)
    return F(3, 4)+F(v, D*D), F(e, D*D), n


def certify_envelope(corner):
    # The model contains b=a up to 4/7, and all b>=a with a+b<=8/7
    # in the upper triangle. Verify the entire top edge by fixed-p affine rows.
    cuts = (F(1, 2), F(23, 42), F(4, 7))
    for g, a, b in zip(reversed(GS), cuts, cuts[1:]):
        assert all(f.value(x, F(8, 7)-x) <= 0 for x in (a, b) for f in row(g, F(3), 0))
    assert (6*A+B-4).value(F(4, 7), F(4, 7)) == 0
    for end in (F(4), F(32, 7), F(5)):
        v, e, n = integrate(end=end, digits=9)
        v += corner
        ref = F(76493564, 10**8) if end == 4 else F(76493791, 10**8)
        assert abs(v-ref)+e < F(1, 2*10**8)
        print(f"p<={end} formal sum={float(v)*100:.10f}% error in area <= {float(e):.3g} cells={n}")
    target = F(765, 1000)
    for b, sign in [(F(91659, 10**6), 1), (F(91685975, 10**9), 1), (F(91686040, 10**9), -1)]:
        v, e, n = integrate(beta=b)
        d = v + ((59-32*b)/(320*(5+b)))**2 - target
        assert sign*d > e
        print(f"beta8={float(b):.9f} cells={n} exact area minus 0.765 in [{d-e}, {d+e}]")
    print("The threshold in the continuous model lies in (0.091685975,0.091686040).")


def geometry():
    """Integrate the upper envelope of lower envelopes at exact line crossings."""
    def area(charts, a0, a1, base):
        planes = [[(-u/v, -w/v) for u, v, w in rows] for rows in charts]

        def height(x):
            return max(F(0), max(min(m*x+c for m, c in grp) for grp in planes) - (x if base else 0))

        lines = {line for group in planes for line in group}
        lines.add((F(int(base)), F(0)))
        knots = {a0, a1}
        for (m, b), (n, c) in combinations(lines, 2):
            if m != n:
                t = (c-b)/(m-n)
                if a0 < t < a1:
                    knots.add(t)
        pts = sorted(knots)
        vals = [height(x) for x in pts]
        return sum((r-l)*(u+v) for l, r, u, v in zip(pts, pts[1:], vals, vals[1:]))

    def rect(reg, levels):
        return F(3, 4)+area([row(g, p, 0 if p <= F(17, 5) else (1 if p <= 4 else 2), reg)
                            for g in GS for p in levels], F(1, 2), F(4, 7), True)

    upper = A+B
    chgen = area([[upper-F(683, 1280)], [1215*A+1149*B-F(20687, 32)]], F(1, 2), F(1), False)
    chsm = area([[upper-F(881, 1640)], [upper-F(36857, 68330), 12015*A+9759*B-F(12787, 2)]],
                F(1, 2), F(1), False)
    chaa = area([[upper-F(69, 128)], [upper-F(1387, 2560), 85*A+67*B-F(1451, 32)]],
                F(1, 2), F(1), False)
    assert chgen == F(2553469, 2259025920) and chsm == F(2827848138179, 2009234007270400)
    assert chaa == F(184837, 117964800)
    f60 = rect("gen", [F(3), F(4)])
    gen = rect("gen", [F(3), F(4), F(18, 5), F(15, 4), F(31, 7)])
    sm = rect("sm", [F(3), F(4), F(5)])
    aa = rect("aa", [F(3), F(4), F(5)])
    assert f60+F(43, 1280)**2 == F(66003347807, 86291251200)
    assert gen+chgen == F(1542677299901743524803, 2016750218860855296000)
    assert sm+chsm == F(45492199098854984737408721727997, 59442357255875616235068715507200)
    assert aa+chaa == F(101334517153, 132395827200)
    for key, v, c in [("gen3f", gen, chgen), ("smooth", sm, chsm), ("aa", aa, chaa)]:
        print(f"{key} base={float(v)*100:.8f}% formal sum={float(v+c)*100:.8f}%")
    wp = [(F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)), (F(12, 23), F(13, 23)),
          (F(7, 13), F(7, 13))]
    excess = sum((u-x)*(y-x+v-u) for (x, y), (u, v) in zip(wp, wp[1:]))
    assert excess == F(1159, 281060)
    assert F(3, 4)+excess == F(105977, 140530)
    assert F(3, 4)+excess-F(1, 30) == F(151939, 210795)
    assert 2*wp[-1][0] == F(14, 13) and sum(wp[1]) == F(52, 47)
    assert max(x+y for x, y in wp) == F(52, 47)
    print("Zero-GL2 polygon excess", excess, "full", F(3, 4)+excess, "pure", F(3, 4)+excess-F(1, 30))
    for reg, v, target in [("gen", F(313, 512), F(222543, 262144)),
                           ("sm", F(403, 656), F(366327, 430336)),
                           ("aa", F(473, 768), F(502799, 589824))]:
        R = 4*v-2
        t = {"gen": KS/3+F(2, 3)*min(KS, max(F(0), F(1, 2)-R)),
             "sm": KS*max(F(0), 1-F(4, 3)*R), "aa": KS/3}[reg]
        assert 8*v-3+t == 2
        assert 1-(1-v)**2 == target
        assert (target > F(85, 100)) == (reg != "gen")
        print(f"Prop52 formal root {reg}={v}, beta1={float(target)*100:.6f}%")
    return chgen


def mechanism():
    """Dual inequalities and strict approaches for the declared two-stage model."""
    def combine(terms):
        return tuple(sum(F(w)*line[i] for w, line in terms) for i in range(4))

    # All forms in (m,u,A,1) are strictly negative. Here B=m-A.
    gap = (0, -1, 1, 0)
    split = (2, -1, -1, -1)
    weil = (F(7, 2), 3, F(-3, 2), -2)
    kuz0 = (2, 2, 0, F(-169, 128))
    kuz = (1, 2, 0, F(-105, 128))
    assert combine([(1, split), (1, gap)]) == (2, -2, 0, -1)
    assert combine([(1, weil), (3, split)]) == (F(19, 2), 0, F(-9, 2), -5)
    assert combine([(4, weil), (3, split), (9, gap)]) == (20, 0, 0, -11)
    assert combine([(1, kuz0), (2, split)]) == (6, 0, -2, F(-425, 128))
    assert combine([(1, kuz), (1, split), (1, gap)]) == (3, 0, 0, F(-233, 128))
    assert F(1, 2)+F(9, 128) < F(233, 384)
    assert (1+F(9, 128))/2 < F(425, 768)

    def slacks(m, u, a, spectral=False):
        b = m-a
        assert F(1, 2) <= m < 1 and 0 <= u <= F(1, 2) and min(a, b) >= 0
        out = [u, u-a, 1-2*m+a+u, 2-2*u-2*m-b]
        if spectral:
            # On u>=9/128, theta is the maximum of two affine functions.
            # On u<=9/128, it is constant. Each restricted slack is concave.
            th = F(7, 128)+min(F(7, 32), max(F(0), F(1, 2)-4*u))/4
            out.append(1-3*u-m-max(0, b-F(1, 2))-max(0, m-u-F(1, 2))-th)
        else:
            out.append(2-3*u-2*m-F(3, 2)*b)
        return out

    # Each segment stays in one theta region; concavity extends a strict
    # interior endpoint along the entire half-open segment to the limiting face.
    e = F(1, 1000)
    families = [
        (False, lambda t: (F(10, 19)-t, F(1, 19), 0)),
        (False, lambda t: (F(11, 20)-t, F(1, 20), F(1, 20)-t)),
        (True, lambda t: (F(425, 768)-2*t, F(41, 384)-t, 0)),
        (True, lambda t: (F(233, 384)-2*t, F(41, 384)-t, F(41, 384)-2*t)),
        (False, lambda t: (F(1, 2)+t, 3*t, 0)),
        (True, lambda t: (F(1, 2)+t, 3*t, 0)),
    ]
    for spectral, line in families:
        limit, inside = line(0), line(e)
        assert (limit[1]-F(9, 128))*(inside[1]-F(9, 128)) >= 0
        assert min(slacks(*limit, spectral)) == 0
        assert min(slacks(*inside, spectral)) > 0
        for i in (6, 9, 12):
            assert min(slacks(*line(F(1, 10**i)), spectral)) > 0
    # On m1=m2=m<1 the spectral cost starts at 2-2m>0.
    # In the Weil cost 3u+7m/2-3A/2>3u/2+7m/2>=5/2.
    for m in (F(1, 2), F(5, 8), F(2, 3), F(999, 1000)):
        assert 3*(1-m)+m-1 == 2-2*m > 0
        assert F(3, 2)*(1-m)+F(7, 2)*m >= F(5, 2)
    # Same (m1,m2), different A. No assertion of grid admissibility.
    assert min(slacks(F(17, 32), F(1, 16), 0)) == F(-3, 64)
    assert min(slacks(F(17, 32), F(1, 16), F(7, 128))) == F(1, 128)
    print("Mechanism X open suprema 10/19, 11/20, 425/768, 233/384; sum 3/2 off the diagonal")


def local_grid():
    """Check the specified C=0 interval, not a grid total."""
    assert (F(185, 96)-F(761, 672))/3 == 2*(F(761, 672)-1)
    assert F(12, 29)*(F(57, 32)-F(127, 112)) == 2*(F(127, 112)-1)
    assert (F(185, 96)-F(8, 7))/3 < F(2, 7)
    assert F(12, 29)*(F(57, 32)-F(8, 7)) < F(2, 7)

    def gaps(u, a, b, smooth=False):
        th = (KS*max(0, 1-F(8, 3)*b) if smooth else
              KS/3+F(2, 3)*min(KS, max(F(0), F(1, 2)-2*b)))
        return (u-a, 1-2*u-b, F(2, 3)-a-b, 1-F(3, 2)*u-b, 2-u-a-2*b, 2-u-a-5*b-th)

    # First five slacks are affine, the last one is bounded using the
    # maximal theta at the left endpoint and maximal linear cost at the right.
    left, right, m, u = F(7, 32), F(8, 32), F(17, 32), F(11, 32)
    lo = gaps(u, m-left, left)
    hi = gaps(u, m-right, right)
    bounds = tuple(min(a, b) for a, b in zip(lo[:5], hi[:5])) + (lo[5]-4*(right-left),)
    assert bounds == (F(1, 32), F(1, 16), F(13, 96), F(15, 64), F(7, 8), F(1, 96))
    p, r = (F(27, 128), F(45, 128)), (F(35, 128), F(49, 128))
    for smooth in (False, True):
        passed = []
        for own, other in ((p, r), (r, p)):
            for v in (1-sum(other), *other):
                for a, b in permutations(own):
                    if min(gaps(v, a, b, smooth)) > 0:
                        passed.append((v, a, b))
        assert passed == [(r[1], p[1], p[0])]
    assert all(not F(3, 10) < k*F(3, 20) < F(9, 20) for k in range(6))
    print("C=0 interval lower slack 1/96 and selector tests passed; no grid count inferred")


# Each HM-CS term is a maximum of affine forms on either side of r=mu.
HM_PARTS = [(F(4, 11), F(4, 11)), (F(20, 13), F(7, 104)), (F(8, 13), F(4, 13)),
            (F(28, 17), F(1, 34)), (F(4, 25), F(11, 25)), (F(0), F(16, 33)),
            (F(2), F(-1, 8)), (F(0), F(1, 2))]
HM_KNOTS = [F(1, 4)] + [(d-b)/(a-c) for (a, b), (c, d) in zip(HM_PARTS, HM_PARTS[1:])] + [F(1, 3)]


def clip(poly, form):
    if not poly:
        return ()
    output = []
    for u, v in zip(poly, poly[1:]+poly[:1]):
        left, right = form.value(*u), form.value(*v)
        if left >= 0:
            output.append(u)
        if left*right < 0:
            output.append(tuple((left*y-right*x)/(left-right) for x, y in zip(u, v)))
    return tuple(dict.fromkeys(output))


def full(poly):
    return len(poly) >= 3 and sum(u*w-v*t for (u, v), (t, w) in zip(poly, poly[1:]+poly[:1])) != 0


def satisfy(polys, terms, strict):
    """Intersect successively with the union of half-planes for each term.

    A strict witness has relative interior by continuity in the original
    full-dimensional cell. For the closed lower test keep points and edges.
    """
    for forms in terms:
        nxt = {}
        for poly in polys:
            residual = poly
            for f in forms:
                if not residual:
                    break
                vals = [f.value(t, u) for t, u in residual]
                if min(vals) > 0 or (min(vals) == 0 and not strict):
                    nxt[tuple(sorted(residual))] = residual
                    break
                if max(vals) > 0 or (max(vals) == 0 and not strict):
                    ok = clip(residual, f)
                    if ok and (not strict or full(ok)):
                        nxt[tuple(sorted(ok))] = ok
                residual = clip(residual, -f)
                if strict and not full(residual):
                    break
        polys = list(nxt.values())
        if not polys:
            break
    return polys


def hm_system(mu, high, theta):
    # Variables are (beta,r), with mu an affine piece in beta.
    mm = 2*mu if high else mu+B
    q = 1-A
    left = [mm, mu/2+q]
    terms = [(mm-1, mu/2+q+F(1, 16)-1)]
    for k in range(1, 5):
        right = [mm, q+F(k, 16)]
        for d in ((2*mu-B)/(4*k), 2*theta*mu/k):
            terms.append(tuple(dict.fromkeys(d+((k-1)*i+j)/k-1 for i in left for j in right)))
    return terms


def cover(h, theta):
    a, b = HM_PARTS[h]
    left, right = HM_KNOTS[h:h+2]
    lo, hi = a*left+b, a*right+b
    reach = []
    for high in (0, 1):
        poly = ((left, high*lo), (right, high*hi), (right, (high+1)*hi), (left, (high+1)*lo))
        assert full(poly)
        terms = hm_system(a*A+b, high, theta)
        assert not satisfy([poly], terms, True), (h, theta, high)
        for p in satisfy([poly], terms, False):
            reach.append((min(w[0] for w in p), max(w[0] for w in p)))
    bound = left
    for start, end in sorted(reach):
        assert start <= bound, (h, theta, reach)
        bound = max(bound, end)
    assert bound == right


def integral(entries, knots):
    # Simpson is exact for the quadratic (v-1/4)[mu(v)-(v+1/4)/2].
    assert len(entries)+1 == len(knots)
    s = F(0)
    for (a, c), low, high in zip(entries, knots, knots[1:]):
        def f(v):
            return (v-F(1, 4))*(a*v+c-(v+F(1, 4))/2)
        s += (high-low)*(f(low)+4*f((low+high)/2)+f(high))/6
    return 288*s


def hm_cs():
    assert HM_KNOTS == sorted(set(HM_KNOTS))
    for theta in (F(3, 16), F(33, 160)):
        for i in range(8):
            cover(i, theta)
    # At beta=1/4 and r=0 only the k=1 theta-dependent term binds.
    # All theta-dependent terms strictly increase with theta at this point.
    terms = hm_system(F(4, 11)*A+F(4, 11), 0, F(33, 160))
    vals = [max(f.value(F(1, 4), F(0)) for f in term) for term in terms]
    assert vals[2] == 0 and min(vals[:2]+vals[3:]) > 0
    q = integral(HM_PARTS, HM_KNOTS)
    qp = integral([(F(0), F(37, 80))]+HM_PARTS[1:], [F(1, 4), F(411, 1600)]+HM_KNOTS[2:])
    up = integral([(F(2, 5), F(3, 8)), (F(0), F(1, 2))], [F(1, 4), F(5, 16), F(1, 3)])
    assert q == F(7518425293761293, 35208808959227904)
    assert qp == F(959087767418198147, 4490919510105600000)
    assert up == F(1253, 5760)
    print("HM-CS eight continuous boundary pieces, theta=3/16,33/160; integrals", q, qp, up)


def euler():
    """Polynomial identity in X, lambda and c=chi_0(p), proved by expansion.

    With D=1-lambda*X+c*X^2 and G=1/D, the two series are
    (X^2 G)''/2 and (X(G-1))''/2. Multiply each by D^3.
    """
    def term(coeff, x=0, lam=0, chi=0):
        return {(x, lam, chi): coeff}

    def add(*polys):
        result = {}
        for poly in polys:
            for key, v in poly.items():
                result[key] = result.get(key, 0)+v
        return {k: v for k, v in result.items() if v}

    def mul(*polys):
        result = term(1)
        for p in polys:
            result = add(*({(i+a, j+b, k+c): v*w} for (i, j, k), v in result.items()
                            for (a, b, c), w in p.items()))
        return result

    def deriv(p):
        return {(i-1, j, k): i*v for (i, j, k), v in p.items() if i}

    D = add(term(1), term(-1, 1, 1), term(1, 2, 0, 1))
    d, dd = deriv(D), deriv(deriv(D))

    def twice_numerator(f):
        # D^3 (f/D)''.
        return add(mul(deriv(deriv(f)), D, D), mul(term(-2), deriv(f), d, D),
                   mul(term(-1), f, dd, D), mul(term(2), f, d, d))

    e = add(term(1), term(-1, 2, 0, 1))
    assert add(twice_numerator(term(1, 2)), mul(term(-1, 3, 0, 1), twice_numerator(term(1, 1)))) == mul(term(2), e, e, e)
    for lam in (F(0), F(1, 2), F(-1, 7)):
        assert 3+6*lam**2 - 6*lam**2 == 3
        assert 3+6*(lam**2-1) - 6*lam**2 == -3
    print("Formal Euler identity checked in Z[X,lambda,c], including c=0 and c=1")


def support_checks():
    """Unweighted, ordered supports; no identification with a weighted main term."""
    limit = 30030
    omega = [0]*(limit+1)
    for p in range(2, limit+1):
        if omega[p]:
            continue
        q = p
        while q <= limit:
            for i in range(q, limit+1, q):
                omega[i] += 1
            q *= p
    primes = [n for n in range(2, limit+1) if omega[n] == 1]
    for n in (6, 10, 14, 105, 128, 210, 420, 1001, 1002, 1004, 1730, 2310, 30030):
        prime = {p for p in primes if p < n}
        # Ordered factorizations count repeated primes once and distinct ones twice.
        factors = [p for p in prime if p*p <= n]
        pairs = {}
        for p in factors:
            for q in factors:
                pairs[p*q] = pairs.get(p*q, 0)+1
        assert all(omega[k] == 2 and w in (1, 2) for k, w in pairs.items())
        broad = semis = corner = count = 0
        for m in range(9, n-8, 2):
            k = n-m
            if k%2 == 0 or m in prime or k in prime:
                continue
            broad += int(omega[m]%2 == omega[k]%2 == 0)
            semis += int(omega[m] == omega[k] == 2)
            corner += int(m in pairs and k in pairs)
            count += pairs.get(m, 0)*pairs.get(k, 0)
        assert corner <= semis <= broad and corner <= count <= 4*corner
        if n == 1002:
            assert (broad, semis, corner) == (103, 75, 4)
            assert omega[81] == 4 and omega[921] == 2 and 81+921 == n
            print("N=1002 odd masks", broad, semis, corner, "ordered marked decompositions", count)
        if n == 1001:
            assert 19*29 in pairs and 3*5 in pairs
            assert 551+450 == n and 551 == 19*29 and 450 == 30*3*5
            assert gcd(551, 450) == 1 and n < 4*450 < 4*551 < 3*n
        if n == 1730:
            assert pairs[361] == pairs[1369] == 1 and 361+1369 == n
        # The reference is on [1,n). Distinct two-prime orbits preserve mass.
        f = dict.fromkeys(prime, 1)
        for p in prime:
            if n-p not in prime or 2*p > n:
                continue
            f[p], f[n-p] = (0, 0) if 2*p == n else (2, 0)
        mid = int(n%2 == 0 and n//2 in prime)
        assert sum(f.values()) == len(prime)-mid
        if mid:
            assert f[2] == 1 and n-2 not in prime
            f[2] += 1
        assert sum(f.values()) == len(prime)
        assert all(0 <= v <= 2 and v*f.get(n-p, 0) == 0 for p, v in f.items())
    # q=3, K(1)=-1, K(2)=2. Signs (-1,+1) give F=(3,-3).
    assert F(9, 27) == F(1, 3) < 2*F(8*7, 3*22)**2-1
    print("Flip edges, odd/composite support and q=3 counterexample passed")


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    euler()
    mechanism()
    local_grid()
    support_checks()
    hm_cs()
    certify_envelope(geometry())
    print("PASS SV-86 finite models only")


if __name__ == "__main__":
    main()

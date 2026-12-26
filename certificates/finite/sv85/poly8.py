"""Exact value-range audit for the *finite-part formula* of SV-85, C1.

This does not transfer the model to primes or prove any arithmetic input.
All decimals in the two coefficient arrays are read as exact rationals.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from math import factorial, prod, lcm
O = (0,0,0)


class P(dict):
    def __init__(self, v):
        if not isinstance(v, dict):
            v = {O:F(v)}
        super().__init__((e,t) for e,t in v.items() if t)

    def __add__(self, other):
        r = self.copy()
        for e,v in P(other).items():
            r[e] = r.get(e,0)+v
        return P(r)
    __radd__ = __add__

    def __neg__(self):
        return P({e:-v for e,v in self.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) + (-self)

    def __mul__(self, other):
        r = {}
        for (a,b,c),v in P(other).items():
            for (i,j,k),w in self.items():
                e = a+i, b+j, c+k
                r[e] = r.get(e,0) + v*w
        return P(r)
    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (1/F(other))

    def __pow__(self, n):
        r = P(1)
        for _ in range(n):
            r = r*self
        return r

    def integrate(self, dim, lo, hi):
        m = max(e[dim] for e in self) + 1
        powers = {k:(P(hi)**k-P(lo)**k)/k for k in range(1,m+1)}
        base = {k:{} for k in powers}
        for e,v in self.items():
            a = e[:dim]+(0,)+e[dim+1:]
            base[e[dim]+1][a] = v
        return sum((P(base[k])*powers[k] for k in powers),P(0))

    def at(self, u=0, v=0, w=0):
        args = [u,v,w]
        tables = [[P(t)**k for k in range(1+max(e[j] for e in self))]
                  for j,t in enumerate(args)]
        return sum((a*tables[0][i]*tables[1][j]*tables[2][k]
                   for (i,j,k),a in self.items()),P(0))

    def scalar(self):
        assert set(self) <= {O}
        return self.get(O,F())


X,Y,Z = (P({t:F(1)}) for t in ((1,0,0),(0,1,0),(0,0,1)))
H = F(1,2)
ETA = F(35,1000)
T = 2/(F("2.0985")+2)
A = (1-ETA)*(1-T)
B = (1-ETA)*T
M0 = (1-ETA)*(2-T)+ETA*F(8,5)
MAX = M0


def read_constants():
    # Exact decimal inputs of the two centered symmetric polynomials.
    return {
        "W3_RAW_INIT": list(map(F, (
            "-34.055", "2439.0201", "-10661.2433", "-2449.0839", "10579.8455",
            "26383.162", "1046.3965", "-41120.9232", "12115.3694", "2010.1799",
        ))),
        "W4_COEF": list(map(F, (
            "-14221.3879", "-78760.8025", "-102690.6258", "335393.5472", "822730.1693",
            "-1760802.9992", "-244509.9077", "-567439.8671", "2491898.8464", "-485491.5521",
            "-808543.1954", "128417.2363", "444890.377", "-182447.0629", "11534.5506",
        ))),
    }


def form3(a,b,c,coeff):
    p = 12*(a*b+b*c+c*a-F(7,24))
    q = 27*(a*b*c-F(1,54))
    base = [p**i*q**j for i in range(5) for j in range(3) if 2*i+3*j<=8]
    return sum(t*v for t,v in zip(base,coeff,strict=True))


def form4(a,b,c,d,coeff):
    args = (a,b,c,d)
    p = 8*(sum(x*y for x,y in combinations(args,2))-F(5,16))
    q = 16*(sum(x*y*z for x,y,z in combinations(args,3))-F(1,32))
    r = 256*(a*b*c*d-F(1,512))
    base = [p**i*q**j*r**k for i in range(5) for j in range(3) for k in range(3)
            if 2*i+3*j+4*k<=8]
    return sum(t*v for t,v in zip(base,coeff,strict=True))


@cache
def splits(n,d):
    if d==1:
        return [(n,)]
    return [(k,*s) for k in range(n+1) for s in splits(n-k,d-1)]


def bern(poly,n,d):
    # x,y,z are barycentric coordinates 1,2,3.  Coordinate 0 is implicit.
    # Compute n! times a common positive denominator times each control value.
    den = lcm(*(a.denominator for a in poly.values()))
    out = dict.fromkeys(splits(n,d+1),0)
    for e0,val in poly.items():
        assert not any(e0[d:])
        e = (0,*e0[:d])
        rem = n - sum(e)
        t = int(den*val)*factorial(rem)
        for h in splits(rem,d+1):
            a = tuple(i+j for i,j in zip(e,h))
            out[a] += t*prod(factorial(i)//factorial(j) for i,j in zip(a,h))
    return list(out.values())


@cache
def plan(n,d,i,j):
    # Order each Bernstein line from i to j, keeping other exponents fixed.
    groups = {}
    for k,e in enumerate(splits(n,d+1)):
        key = tuple(u for a,u in enumerate(e) if a!=i and a!=j)
        groups.setdefault(key,[]).append((e[j],k))
    return [[v for _,v in sorted(s)] for s in groups.values()]


def split(coeff,n,d,i,j):
    x, y = [0]*len(coeff),[0]*len(coeff)
    for ids in plan(n,d,i,j):
        vals = [coeff[k] for k in ids]
        for step in range(len(ids)):
            x[ids[step]] = vals[0] << (n-step)
            y[ids[-1-step]] = vals[-1] << (n-step)
            vals = [a+b for a,b in zip(vals,vals[1:])]
    return x, y


def positive(poly,d,label):
    n = max(sum(e) for e in poly)
    ctrl = bern(poly,n,d)
    corners = [(0,)*d] + [tuple(int(i==j) for j in range(d)) for i in range(d)]
    pending = [(ctrl,corners,0)]
    ends = [k for k,e in enumerate(splits(n,d+1)) if n in e]
    leaves = depth = 0
    while pending:
        b,v,m = pending.pop()
        if min(b)>=0:
            leaves += 1
            depth = max(depth,m)
            continue
        for k in ends:
            if b[k] < 0:
                p = v[splits(n,d+1)[k].index(n)]
                pt = [F(a,2**m) for a in p]
                val = poly.at(*pt).scalar()
                assert val < 0
                raise ValueError((label,"negative vertex",pt, float(val), str(val)))
        assert m<100, ("unresolved",label,m)
        i,j = max(combinations(range(d+1),2),
                  key=lambda ij:sum((a-b)**2 for a,b in zip(v[ij[0]],v[ij[1]])))
        mids = tuple(a+b for a,b in zip(v[i],v[j]))
        vv = [tuple(2*a for a in p) for p in v]
        left,right = split(b,n,d,i,j)
        for arr,t in ((left,j),(right,i)):
            z = vv.copy()
            z[t] = mids
            pending.append((arr,z,m+1))
    print(f"  {label:19s} Bernstein degree {n}, leaves {leaves}, max depth {depth}",flush=True)


def case(title,d,expr,den=1):
    positive(P(expr),d,title+" lower")
    positive(MAX*P(den)-expr,d,title+" upper")


def audit():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    print("Poly8 exact finite-part inequalities, all calculations over Q",flush=True)
    coeff = read_constants()
    raw = form3(X,Y,1-X-Y,coeff["W3_RAW_INIT"])
    norm = raw.integrate(1,H-X,H).integrate(0,0,H).scalar()/6
    assert norm == F(21504010949,43008000000)
    c3 = [v*H/norm for v in coeff["W3_RAW_INIT"]]
    c4 = coeff["W4_COEF"]
    p3 = raw*H/norm
    p4 = form4(X,Y,Z,1-X-Y-Z,c4)
    core = p4.integrate(2,H-X-Y,H)
    IA = core.integrate(1,0,H-X)
    IB = p4.integrate(2,0,1-X-Y).integrate(1,H-X,H)
    i3 = p3.integrate(1,H-X,H)
    h2div = i3/2+IA/3-IB/6
    iat,ibt = (p.integrate(0,0,H).scalar() for p in (IA,IB))
    assert iat == ibt and i3.integrate(0,0,H).scalar()/6 == H
    assert -1+h2div.integrate(0,0,H).scalar()-H-iat/4+(iat+ibt)/24 == 0
    # Marked factorial fibers, density 1/(k! prod(x_i)).  For one fixed
    # mark u<1/2 the two residual k=3 outer faces yield -IA/2 and the
    # residual k=4 interior gives (IA+IB)/6. For two marks with sum <1/2
    # only the k=3 outer face and k=4 interior remain. For >=3 marks no
    # nonempty stratum remains. This calculation is a.e. on the open faces.
    assert h2div - i3/2 - IA/2 + (IA+IB)/6 == P(0)
    assert -core/2 + p4.integrate(2,H-X-Y,H)/2 == P(0)
    print("  empty, one-, two-mark polynomial fiber identities exact; normalization",
          norm,"tail bound",float(M0),flush=True)
    assert M0 == MAX < F(50,33) < F("1.5152")
    # k=2: u<1/2, with the endpoint u=1/2 handled separately.
    u = X/2
    h2 = u*(1-u)*h2div.at(u)
    f2 = A*2*(1-u)+B*(1+h2)+ETA*(F(6,5)*(1-u)+F(2,5)*(1+12*u*u*(1-u)))
    assert f2.at(0).scalar() == M0 == F(6209621,4098500)
    case("P2",1,f2)
    f2_mid = f2.at(1).scalar() - A - ETA*F(3,5)
    assert 0 <= f2_mid <= MAX
    # k=3, inside the open triangle. Sorted coordinates span these vertices.
    a,b = F(1,3)+(X+Y)/6, F(1,3)-X/12+Y/6
    c = 1-a-b
    f3 = M0-a*b*c*(B*form3(a,b,c,c3)+ETA*F(48,5))
    case("T3",2,f3)
    # k=3, outer face. 0 < u <= v and u+v < 1/2.
    u,v = X/4, X/4+Y/2
    s = u+v
    d3 = (1-u)*(1-v)
    h3 = -(1-s)*u*v*core.at(u,v)/2
    f3o = (A*2*s+B*(1+h3)+ETA*(F(6,5)*s+F(2,5)))*d3-A*2*u*v*(2-s)
    case("T3-out",2,f3o,d3)
    # k=4. x_i+x_j=1/2 planes split the octahedron into eight tetrahedra.
    # Up to permutations only two types remain. Sort |2(x_1+x_j)-1|.
    w3 = Z/3
    w2 = Y/2+w3
    w1 = X+w2
    for sig in (-1,1):
        t = [sig*w for w in (w1,w2,w3)]
        p = (1+sum(t))/4
        z = [p]+[(1+w)/2-p for w in t]
        assert sum(z)==P(1)
        d4 = prod(1-x for x in z)
        f4 = (B*(1+prod(z)*form4(*z,c4))+ETA*F(2,5))*d4
        for i,j in combinations(range(4),2):
            if (i==0) == (sig<0):
                f4 += A*2*z[i]*z[j]*(2-z[i]-z[j])*prod(1-z[k] for k in range(4) if k not in (i,j))
        case(f"Q4 {sig:+d}",3,f4,d4)
    print("PASS Poly8 finite-part supremum",MAX,"(no arithmetic transfer)")
    return MAX


if __name__ == "__main__":
    audit()

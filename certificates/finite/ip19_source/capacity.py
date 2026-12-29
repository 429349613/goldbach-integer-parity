"""Rational continuum test for the three-, four- and five-factor profile."""
from fractions import Fraction as F
from math import factorial

# Coordinate unit, function unit, table resolution, outer and inner meshes.
U, S, H = 24*10**9, 10**16, 50000
A, B = 145031901*(U//10**9), U//2
XSTEP, YSTEP, KNOT = U//6000, U//4000, U//200
INDEX = (
    0, 0, 0, 0, 0, 0, 39666, 283794, 385946,
    480311, 552593, 610817, 659525, 701433, 738257, 771121, 800799, 827831,
    852952, 877952, 903546, 930331, 921734, 912256, 901452, 889380, 875614,
    860156, 842510, 822594, 799813, 773964, 744304, 710453, 671453, 626655,
    574823, 514967, 445377, 364466, 269764, 158709, 27567, 0, 0,
    0, 0, 0, 0, 0, 0,
)


def make_tables():
    # J_k here has argument r=total/lower, the reciprocal of the lower
    # fraction in the paper. J_1=1. Use J_k(r)=integral J_{k-1}(t)/t
    # from k-1 to r-1, zero for r<=k. Here r is total exponent / lower limit.
    prev = [S]*(6*H+1)
    out = []
    for k in (2, 3, 4):
        table = [0]*(6*H+1)
        for i in range(k*H+1, 6*H+1):
            t = i-H
            table[i] = table[i-1]+(prev[t-1]//(t-1)+prev[t]//t)//2
        out.append(table)
        prev = table
    return out


def J(table, total, lower=A):
    i, r = divmod(total*H, lower)
    assert 0 <= i < 6*H
    return table[i]+(table[i+1]-table[i])*r//lower


def phi(y):
    if y <= U//4:
        return 0
    j, r = divmod(y-U//4, KNOT)
    if j == 50:
        assert r == 0
        return 0
    return (INDEX[j]*(KNOT-r)+INDEX[j+1]*r)*S//(KNOT*10**6)


def midpoints(lo, hi):
    """The global grid includes every profile knot. Also cut at 1/2-a."""
    y = lo
    while y < hi:
        end = min(hi, (y//YSTEP+1)*YSTEP)
        if y < B-A < end:
            end = B-A
        assert (y+end) % 2 == 0
        yield (y+end)//2, end-y
        y = end


def integral(s, lo, hi, kind, j2, j3):
    value = 0
    for t, width in midpoints(lo, hi):
        v = s-t
        assert min(t, v) >= A
        K = S*U//t+S*U//v
        if kind == "low":
            factor = phi(t)*J(j2, v, max(A, B-t))
        elif kind == "pair":
            factor = phi(t)*S
        elif kind == "incident":
            factor = J(j3, v)*S
        elif kind == "other":
            factor = J(j2, t)*J(j2, v)
        elif kind == "triple":
            factor = J(j3, v, max(A, B-t))*S
        elif kind == "both":
            factor = J(j2, v, max(A, B-t))*S
        else:
            assert kind == "inside"
            factor = J(j2, v)*S
        value += width*K*factor
    return value//(U*S*S)


def single(x, j2, j3, j4):
    s, c = U-x, max(A, B-x)
    g = J(j2, s, c)
    top = phi(x)*J(j3, s, c)//S
    low = integral(s, max(x, B-x), min(B, s-2*A), "low", j2, j3)
    all_four = 3*J(j4, s)
    edge1 = integral(s, c, s-3*A, "incident", j2, j3)
    edge2 = integral(s, B, s-2*A, "other", j2, j3)
    star = integral(s, max(B-x, (B+x)//2), s-3*A, "triple", j2, j3)
    extra = all_four-edge1-edge2+2*(J(j4, s, c)+star)
    return g+low-top+extra, low+all_four, top, extra


def pair(x, j2, j3):
    s = U-x
    top = integral(s, s//2, min(B, s-A), "pair", j2, j3)
    inside = integral(s, A, s-B, "inside", j2, j3)
    star = integral(s, max(B-x//2, x), s-2*A, "both", j2, j3)
    return top+J(j3, s)-inside+2*star


def error_budget():
    # Keep all breakpoints on the coordinate grid. The only halved moving
    # endpoints are (B+x)/2, (U-x)/2 and B-x/2 in coordinate units.
    assert len(INDEX) == 51 and INDEX[0] == 0 and max(INDEX) <= 10**6
    assert min(INDEX) >= 0 and max(abs(i-j) for i, j in zip(INDEX, INDEX[1:])) <= 250000
    assert U % 6000 == U % 4000 == 0 and KNOT % XSTEP == KNOT % YSTEP == 0
    assert all(k % 4 == 0 for k in (U//6, KNOT, XSTEP, YSTEP, A))
    delta = F(1, 10**8)
    assert F(145, 1000) < F(A, U)-delta < F(A, U)+delta < F(146, 1000)
    # Bounds for differentiating the J recursion and for the two triple loads.
    exp_lower = lambda x: sum(x**j/factorial(j) for j in range(8))
    assert exp_lower(F(2)) > 5 and exp_lower(F(1)) > F(5, 2)
    a = F(145, 1000)
    assert (F(1, 2)-2*a)*(1-4*a)/(2*a*a) < exp_lower(F(3, 4))
    assert (F(1, 2)-a)/a < exp_lower(F(9, 10))
    # The integrand of each recursion has second derivative bounded by 2.
    # The trapezoidal rule covers length <=4. Each update loses <2/S.
    err = F(0)
    for _ in (2, 3, 4):
        err = 4*err+F(8, 12*H**2)+F(8*H, S)
    err += F(1, 8*H**2)+F(1, S)
    assert err < F(1, 10**8)
    # No integrand uses more than two J factors and a profile. All J <= 2,
    # the reciprocal sum <= 14, the integrated widths <= 1/4.
    unit = 100*err+F(100, S)
    rounding = F(2, 10**6)
    assert 5*unit/4+7*err+F(20, S) < rounding

    # Bound W, Wx, Wt, Wxx, Wtt, Wa for W=R_s(t) times the J factors.
    # |J|<=2, |J'|, |J''|<=1. Reciprocal sum and partial derivatives
    # are bounded by 14,49,1372. A moving c(t) costs 35 and 490.
    assert 1/a < 7
    def kernel(m, x, t, xx, tt, da, linear=False):
        val = 14*m
        dt = 49*m+14*t
        return (val, 49*m+14*x, dt+50*val*linear,
                1372*m+98*x+14*xx, 1372*m+98*t+14*tt+100*dt*linear, 14*da)
    def estimates(row, width):
        # Midpoint coefficient, outer second derivative, outer and a slopes.
        v, x, t, xx, tt, da = row
        return width*tt, width*xx+4*x+2*t, width*x+2*v, width*da+6*v
    short, long = F(65, 1000), F(1, 4)
    assert F(1, 2)-3*a <= short
    inc = estimates(kernel(2, 7, 7, 49, 49, 42), short)
    other = estimates(kernel(4, 28, 28, 294, 294, 168), short)
    star = estimates(kernel(2, 7, 35, 49, 1715, 42), short)
    low = estimates(kernel(2, 7, 7, 49, 49, 42, True), long)
    edge = estimates(kernel(1, 0, 0, 0, 0, 0, True), long)
    direct = (0, 4*49+3*1715+3500, 4*7+3*35+100, 7*42)
    totals = (zip(inc, other, star, star, low, direct),
              zip(inc, star, star, edge, (0, 49, 7, 42)))
    for terms in totals:
        assert all(sum(entry) <= limit for entry, limit in
                   zip(terms, (11000, 25000, 700, 1800), strict=True))
    # Compare a displaced label to the nearest label in the original domain.
    return rounding+F(11000, 24*4000**2)+F(25000, 8*6000**2)+delta*(1800+2*700)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    err = error_budget()
    j2, j3, j4 = make_tables()
    knots = [U//4+i*KNOT for i in range(51)]
    singles = sorted({A, U//6, B-2*A, U//3, B-A, U-4*A, B}
                     | {U-2*A-z for z in knots} | set(range(0, B+1, XSTEP)))
    pairs = sorted({2*A, U//3, B-A, B}
                   | {U-A-z for z in knots} | set(range(0, B+1, XSTEP)))
    peaks = [single(x, j2, j3, j4) for x in singles if A <= x <= B]
    edges = [pair(x, j2, j3) for x in pairs if 2*A <= x <= B]
    def upper(values):
        return F(max(values), S)+err
    net, reserve, top, _ = map(upper, zip(*peaks))
    edge, raw = upper(edges), upper([J(j3, U-2*A)])
    assert net < F(9999, 10000) and edge < F(9999, 10000)
    assert reserve < F(476, 1000) and top < F(24, 100) and raw < F(378, 1000)
    print("a=0.145031901 +/- 10^-8. Uniform bounds rounded up in millionths")
    print("net single, net pair, L+3J4, top, J3:", *[-((-v*10**6)//1)
          for v in (net, edge, reserve, top, raw)])


if __name__ == "__main__":
    check()

"""Rational certificate for the G, Q profile and the unique G-density threshold.

No external files, floating point arithmetic, or optimizer. See the companion
note for the row integrals, derivative bounds and the real-prime transfer.
"""
from fractions import Fraction as F
from functools import lru_cache

N = 4000
K = 2*N
A = 277*K//2000
B = K//2
SCALE = 10**20
STEPS = 80
INDEX = (500000, 0, 426932, 612129, 694633, 749729, 793185, 830538, 863270,
         892704, 918989, 947048, 940029, 929672, 915316, 895565, 869139,
         833679, 786669, 723823, 639951, 526555, 372122, 157816, 0, 0)


@lru_cache(None)
def log_value(k):
    """Approximate SCALE*log(k/K) to absolute error < 1e-15*SCALE."""
    assert K//8 <= k <= K
    a, b = K-k, K+k
    power = SCALE*a//b
    result = 0
    for j in range(STEPS):
        result += (2*power)//(2*j+1)
        power = (power*a*a)//(b*b)
    return -result


def profile(k):
    if k <= K//4:
        return INDEX[0]*SCALE//10**6
    pos, step = k-K//4, K//100
    j, rem = divmod(pos, step)
    if j == len(INDEX)-1:
        assert rem == 0
        return INDEX[-1]*SCALE//10**6
    num = (step-rem)*INDEX[j]+rem*INDEX[j+1]
    assert (num*SCALE) % (step*10**6) == 0
    return num*SCALE//(step*10**6)


def log_mid(z):
    """Midpoint approximant using the odd powers of (z-1)/(z+1)."""
    u = (z-1)/(z+1)
    assert isinstance(u, F) and abs(u) <= F(3, 4)
    return 2*sum(u**k/k for k in range(1, 256, 2))


def li(z):
    assert abs(z)<=F(3, 5)
    return sum(z**k/k**2 for k in range(1, 121))


def j_value(a):
    p = a/(1-a)
    q = (1-2*a)/(1+2*a)
    log2 = log_mid(F(2))
    return (li(q)-2*li(-q)+li(-p)-2*li(p)-log_mid(p)*log_mid(1/q)+li(p*q)
            -li(F(1, 2))-log2**2/2)/3


def check_root():
    left = F('0.13850101381816412307318097')
    right = F('0.13850101381816412307318098')
    assert F(A, K) < left < right < F('0.138502')
    # Three logarithms, two products. All involved logs and approximants
    # are bounded by 4. The sum of absolute dilog coefficients is 8.
    r = F(3, 4)
    log_err = 2*r**257/(257*(1-r*r))
    dilog_err = F(3, 5)**121/(121**2*(1-F(3, 5)))
    err = (8*dilog_err+12*log_err)/3
    assert err < F(1, 10**29)
    # The same primitive bounds the additional mass needed at the upper endpoint.
    edge = F("0.138502")
    assert j_value(edge)-err > F(1, 2)-F(28, 10**7)
    full = F(3, 20)
    five = F(20, 3)*F(5, 3)**4/(2880*F(8, 3))
    assert 2*(j_value(full)+err)+6*five < F(98, 100)
    assert j_value(left)-err > F(1, 2) > j_value(right)+err
    print('G threshold in (0.13850101381816412307318097, 0.13850101381816412307318098)')


def check_derivatives():
    # Bounds for g, g', g'' and for 1/(x(1-x)), its first two derivatives.
    a = F(A, K)
    assert 1/a < F(73, 10)
    assert F(73, 10)**2 + 4 < 58 and 2*F(73, 10)**3+16 < 800
    # log(4) < 7/5, directly from terms of degrees 0 through 6.
    u = F(7, 5)
    term = val = F(1)
    for i in range(1, 7):
        term *= u/i
        val += term
    assert val > 4
    assert 800*u+2*58*8+10*64 < 3000
    # C, C_x, C_y, C_xx, C_yy for the two log kernels and the pair kernel.
    # K = 1/y + 1/(1-x-y) with reciprocal bounds V and W.
    def kernel(V, W, raw = False):
        c, cx, cy = V+W, W**2, V**2+W**2
        cxx, cyy = 2*W**3, 2*(V**3+W**3)
        if raw:
            return c, cx, cy, cxx, cyy
        return c*u, cx*u+8*c, cy*u+8*c, cxx*u+16*cx+64*c, cyy*u+16*cy+64*c
    low = kernel(4, 4)
    high = kernel(8, 4)
    pair = kernel(4, 8, True)
    # Integral in y with endpoints affine of slope at most 1.
    # The interpolated profile has |slope| <= 50.
    for bounds, width, mid_limit, second_limit in (
        (low, F(1, 4),13000, 2200), (pair, F(1, 4),10000, 2000)
    ):
        c, cx, cy, cxx, cyy = bounds
        assert cyy+100*cy <= mid_limit
        assert width*cxx+2*(2*cx+cy+50*c) <= second_limit
    c, cx, cy, cxx, cyy = high
    assert cyy <= 4000
    assert ((cxx/2+2*(2*cx+cy))+100*(cx/2+2*c))/3 < 3800
    assert 2200+3800+64 < 6500


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert A == 1108 and K % 400 == 0 and A % 4 == 0
    assert B == K//2 and len(INDEX)==26
    assert min(INDEX)>=0 and max(INDEX)<=10**6
    assert max(abs(x-y) for x, y in zip(INDEX, INDEX[1:]))<=500000
    check_root()
    check_derivatives()
    # All breakpoints lie on the 2/N mesh. This includes 1/2-a and 1/2-2a.
    assert all(j % 4 == 0 for j in (K//4, K//100, B-A, B-2*A, 2*A))
    # Repeated floors cost at most three units per power, seven per term.
    r = F(7, 9)
    assert 1/(1-r*r)<3
    err = F(7*STEPS, SCALE)+2*r**(2*STEPS+1)/((2*STEPS+1)*(1-r*r))
    assert err < F(1, 10**15)
    roundoff = F(1, 10**12)
    inv = [0]+[K*SCALE//k for k in range(1, K+1)]
    logs = [log_value(k) if k >= K//8 else None for k in range(K+1)]
    phi = [profile(k) for k in range(B+1)]
    # g(x)=log((1-x-c)/c) where c = max(a, 1/2-x).
    def g(x):
        b = max(A, B-x)
        return logs[K-x-b]-logs[b]

    total = sum(g(x)*(inv[x]+inv[K-x]) for x in range(A+1, B, 2))
    mass = F(total, 3*N*SCALE**2)
    max_low = max_high = max_net = 0
    # x and y use units of 1/(2*N). Inner integration uses odd midpoints.
    for x in range(A, B+1, 2):
        low = 0
        for d in range(max(x, B-x)+1, min(B, K-x-2*A),2):
            b = max(A, B-d)
            low+=phi[d]*(inv[d]+inv[K-x-d])*(logs[K-x-d-b]-logs[b])
        b = max(A, B-x)
        high = 0
        for y in range(b+1, K-x-2*b, 2):
            high+=(inv[y]+inv[K-x-y])*(logs[K-x-y-b]-logs[b])
        high*=phi[x]
        assert min(high, low)>=0
        max_low = max(max_low, low)
        max_high = max(max_high, high)
        max_net = max(max_net, 3*N*SCALE**2*g(x)+3*low-high)
    # A prescribed low-low edge of exponent sum s uses the equal-pair
    # lower endpoint (1-s)/2 as an upper bound on its total demand.
    max_pair = 0
    for s in range(2*A, B+1, 4):
        val = sum(phi[d]*(inv[d]+inv[K-s-d]) for d in range((K-s)//2+1, min(B, K-s-A),2))
        max_pair = max(max_pair, val)
    low, high = F(max_low, N*SCALE**3), F(max_high, 3*N*SCALE**3)
    net, pair = F(max_net, 3*N*SCALE**3), F(max_pair, N*SCALE**2)
    # On each smooth mesh interval, midpoint integration error <= length*M*h^2/24.
    # In x and s, linear interpolation costs <= M*h^2/8 and M*(2*h)^2/8.
    mass_floor = mass-roundoff-F(3000*(B-A),K*3*24*N**2)
    low_ceil = low+roundoff+F(13000, 4*24*N**2)+F(2200, 8*N**2)
    high_ceil = high+roundoff+F(4000, 2*3*24*N**2)+F(3800, 8*N**2)
    net_ceil = net+roundoff+F(13000, 4*24*N**2)+F(4000, 2*3*24*N**2)+F(6500, 8*N**2)
    pair_ceil = pair+roundoff+F(10000, 4*24*N**2)+F(2000*4, 8*N**2)
    assert mass_floor>F(500001, 1000000)
    assert low_ceil<F(422, 1000) and high_ceil<F(285, 1000)
    assert net_ceil<F(9996, 10000) and pair_ceil<F(9996, 10000)
    # Increasing a only harms the signed bound through removal of top Q.
    assert net_ceil + 3*F(1, 6)*F(1, 2)*8**3*F(2, 10**6) < F(9999, 10000)
    extra = F(3, 2000)
    assert net_ceil + F(256, 10**6) + extra*F(5, 96) < 1
    assert pair_ceil + extra/6 < 1
    assert 6*extra*F(874, 10**6) > 2*F(28, 10**7)
    print('G lower bound, scaled by 10^9 and rounded down', mass_floor*10**9//1)
    print('Q low, Q high, net and pair upper bounds, scaled by 10^9 and rounded up',
          *[-((-x*10**9)//1) for x in (low_ceil, high_ceil, net_ceil, pair_ceil)])


if __name__=='__main__':
    check()

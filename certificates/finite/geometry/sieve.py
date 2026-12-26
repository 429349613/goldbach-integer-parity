"""SV-81 directed-integer tables and flat-level budget. Original table author: nap.

These are finite computations. The arithmetic distribution assumptions and
the conversion of the integral model to a prime lower bound stay external.
"""
from array import array
from fractions import Fraction as Q


# ---------------------------------------------------------------------------
# Exact global rational constants & directed-integer parameters
# ---------------------------------------------------------------------------
SCALE = 10**14
DEN = 500
MAX_S = 14
L = 10**9
SLACK_L = 500
VSC = 10**12
GUARD_MUL = 10**12
GUARD_V = VSC * GUARD_MUL  # 10^24 exact integer guard scale for log_bounds_int

THETA_KS = Q(7, 32)
MU = Q(25, 128)
PEAK = Q(153, 256)
T0_WZS = Q(49, 100)
H_WZS = Q(1, 500)
A6 = Q(1, 6)
BETA_CHEN = Q(117, 500)  # 0.234 exact rational cutoff

# Preprint inputs, conditional on their analytic applicability.
SV70_2K_CERT = Q(675734042, 10**8)
SV70_K_CERT = SV70_2K_CERT / 2  # 3.37867021
LICHTMAN_K = Q(3439028, 10**6)


def ceil_div(a, b):
    return -(-a // b)


def floor_L(q):
    return (q.numerator * L) // q.denominator


def ceil_L(q):
    return -(-(q.numerator * L) // q.denominator)


MU_LO = floor_L(MU)
MU_HI = ceil_L(MU)
PEAK_LO = floor_L(PEAK)
PEAK_HI = ceil_L(PEAK)
V_CONST_L = floor_L(Q(57, 64))
assert V_CONST_L == 890625000 and PEAK_LO == 597656250 and PEAK_HI == 597656250


def log_bounds_q(val):
    """Certified rational bounds (lo, hi) for log(val), val >= 1."""
    if val == 1:
        return Q(0), Q(0)
    y = (val - 1) / (val + 1)
    y2 = y * y
    one_m_y2 = 1 - y2
    p = y
    lo = Q(0)
    for k in range(1, 120, 2):
        lo += 2 * p / k
        p *= y2
        rem = 2 * p / ((k + 2) * one_m_y2)
        if rem.numerator * 10**19 < rem.denominator:
            return lo, lo + rem
    return lo, lo + 2 * p / (121 * one_m_y2)


def log_bounds_int_V(a, b):
    """Rigorously certified directed-integer bounds (lo, hi) with
    lo / VSC <= log(b / a) <= hi / VSC for integers b >= a > 0."""
    if b == a:
        return 0, 0
    u = b - a
    v = b + a
    u2 = u * u
    v2 = v * v
    den_tail = v2 - u2
    t_lo = (2 * GUARD_V * u) // v
    t_hi = ceil_div(2 * GUARD_V * u, v)
    lo = 0
    hi = 0
    k = 1
    while k <= 301:
        lo += t_lo // k
        hi += ceil_div(t_hi, k)
        t_lo = (t_lo * u2) // v2
        t_hi = ceil_div(t_hi * u2, v2)
        rem_hi = ceil_div(t_hi * v2, (k + 2) * den_tail)
        if rem_hi <= 10**6:
            hi += rem_hi
            break
        k += 2
    else:
        hi += ceil_div(t_hi * v2, 303 * den_tail)
    return lo // GUARD_MUL, ceil_div(hi, GUARD_MUL)


def log_lo_V(a, b):
    return log_bounds_int_V(a, b)[0]


def log_hi_V(a, b):
    return log_bounds_int_V(a, b)[1]


# ---------------------------------------------------------------------------
# Suite 1: O(h^2) directed-integer linear-sieve & Buchstab tables
# ---------------------------------------------------------------------------
def build_sieve_grids(den=DEN, s_max=MAX_S):
    H = 2 * den
    N = s_max * H
    bF_lo = array("q", [SCALE]) * (N + 1)
    bF_hi = array("q", [SCALE]) * (N + 1)
    bf_lo = array("q", [0]) * (N + 1)
    bf_hi = array("q", [0]) * (N + 1)
    F_lo = array("q", [SCALE]) * (N + 1)
    F_hi = array("q", [SCALE]) * (N + 1)
    f_lo = array("q", [0]) * (N + 1)
    f_hi = array("q", [0]) * (N + 1)
    IF_lo = array("q", [0]) * (N + 1)
    IF_hi = array("q", [0]) * (N + 1)
    If_lo = array("q", [0]) * (N + 1)
    If_hi = array("q", [0]) * (N + 1)

    for k in range(H + 1, 3 * H + 1):
        F_lo[k] = (SCALE * H) // k
        F_hi[k] = ceil_div(SCALE * H, k)
    for k in range(2 * H + 1, 4 * H + 1):
        lo, hi = log_bounds_q(Q(k - H, H))
        bf_lo[k] = (lo.numerator * SCALE) // lo.denominator
        bf_hi[k] = ceil_div(hi.numerator * SCALE, hi.denominator)
        f_lo[k] = (bf_lo[k] * H) // k
        f_hi[k] = ceil_div(bf_hi[k] * H, k)

    Mseed = 64
    HM = H * Mseed
    s0_lo = s0_hi = 0
    for m in range(Mseed):
        qa, qb = Q(2 * HM + m, HM), Q(2 * HM + m + 1, HM)
        qm = Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1)
        lb, _ = log_bounds_q(qb - 1)
        _, hm = log_bounds_q(qm - 1)
        fl = (la / qa + lb / qb) / (2 * HM)
        fh = (hm / qm) / HM
        s0_lo += (fl.numerator * SCALE) // fl.denominator
        s0_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    bF_lo[3 * H + 1] = SCALE + s0_lo
    bF_hi[3 * H + 1] = SCALE + s0_hi
    F_lo[3 * H + 1] = (bF_lo[3 * H + 1] * H) // (3 * H + 1)
    F_hi[3 * H + 1] = ceil_div(bF_hi[3 * H + 1] * H, 3 * H + 1)

    s1_lo = s1_hi = 0
    for m in range(Mseed):
        qa, qb = Q(3 * HM + m, HM), Q(3 * HM + m + 1, HM)
        qm = Q(6 * HM + 2 * m + 1, 2 * HM)
        fl = (1 / qm) / HM
        fh = (1 / qa + 1 / qb) / (2 * HM)
        s1_lo += (fl.numerator * SCALE) // fl.denominator
        s1_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    bf_lo[4 * H + 1] = bf_lo[4 * H] + s1_lo
    # At 4+h, bf' = F(3+t), not just 1/(3+t), for 0 < t <= h = 1/H.
    # f(2+v) = log(1+v)/(2+v) <= v/2. Thus the extra integral of
    # (integral_0^t f(2+v) dv)/(3+t) lies in [0, h^3/36].
    seed_tail = ceil_div(SCALE, 36 * H**3)
    assert (seed_tail - 1) * 36 * H**3 < SCALE <= seed_tail * 36 * H**3
    bf_hi[4 * H + 1] = bf_hi[4 * H] + s1_hi + seed_tail
    f_lo[4 * H + 1] = (bf_lo[4 * H + 1] * H) // (4 * H + 1)
    f_hi[4 * H + 1] = ceil_div(bf_hi[4 * H + 1] * H, 4 * H + 1)

    for i in range(3 * H + 2, N + 1):
        ja, jm, jb = i - 2 - H, i - 1 - H, i - H
        bF_lo[i] = bF_lo[i - 2] + (f_lo[ja] + f_lo[jb]) // (2 * den)
        bF_hi[i] = bF_hi[i - 2] + ceil_div(f_hi[jm], den)
        F_lo[i] = (bF_lo[i] * H) // i
        F_hi[i] = ceil_div(bF_hi[i] * H, i)
        if i >= 4 * H + 2:
            bf_lo[i] = bf_lo[i - 2] + F_lo[jm] // den
            bf_hi[i] = bf_hi[i - 2] + ceil_div(F_hi[ja] + F_hi[jb], 2 * den)
            f_lo[i] = (bf_lo[i] * H) // i
            f_hi[i] = ceil_div(bf_hi[i] * H, i)

    if_seed_lo, if_seed_hi = log_bounds_q(Q(H + 1, H))
    IF_lo[H + 1] = (if_seed_lo.numerator * SCALE) // if_seed_lo.denominator
    IF_hi[H + 1] = ceil_div(if_seed_hi.numerator * SCALE, if_seed_hi.denominator)
    for i in range(H + 2, N + 1):
        IF_lo[i] = IF_lo[i - 2] + F_lo[i - 1] // den
        IF_hi[i] = IF_hi[i - 2] + ceil_div(F_hi[i - 2] + F_hi[i], 2 * den)

    if0_lo = if0_hi = 0
    for m in range(Mseed):
        qa, qb = Q(2 * HM + m, HM), Q(2 * HM + m + 1, HM)
        qm = Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1) if qa > 2 else (Q(0), Q(0))
        lb, _ = log_bounds_q(qb - 1)
        _, hm = log_bounds_q(qm - 1)
        fl = (la / qa + lb / qb) / (2 * HM)
        fh = (hm / qm) / HM
        if0_lo += (fl.numerator * SCALE) // fl.denominator
        if0_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    If_lo[2 * H + 1] = if0_lo
    If_hi[2 * H + 1] = if0_hi
    for i in range(2 * H + 2, N + 1):
        If_lo[i] = If_lo[i - 2] + (f_lo[i - 2] + f_lo[i]) // (2 * den)
        If_hi[i] = If_hi[i - 2] + ceil_div(f_hi[i - 1], den)

    return bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, If_lo, If_hi, H


def make_sieve_ops(grids):
    bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, If_lo, If_hi, DH = grids
    MAX_IDX = len(F_lo) - 1
    f_lo_max = f_lo[MAX_IDX]
    F_hi_max = F_hi[MAX_IDX]
    If_lo_max = If_lo[MAX_IDX]
    If_hi_max = If_hi[MAX_IDX]

    def F_lo_r(num, den):
        if num <= den:
            return SCALE
        if num <= 3 * den:
            return (SCALE * den) // num
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bF_lo[idx] + (f_lo[idx - DH] * rem) // (den * DH)) * den) // num

    def F_hi_r(num, den):
        if num <= den:
            return SCALE
        if num <= 3 * den:
            return (SCALE * den + num - 1) // num
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bF_hi[idx] + ((bF_hi[idx + 1] - bF_hi[idx]) * rem + den - 1) // den
        return (bfh * den + num - 1) // num

    def f_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bf_lo[idx] + ((bf_lo[idx + 1] - bf_lo[idx]) * rem) // den) * den) // num

    def f_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bf_hi[idx] + (F_hi[idx - DH] * rem + den * DH - 1) // (den * DH)
        return (bfh * den + num - 1) // num

    def If_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return If_lo_max + (f_lo_max * (num - MAX_S * den)) // den
        rem = nh - idx * den
        return If_lo[idx] + (f_lo[idx] * rem) // (den * DH)

    def If_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return If_hi_max + ceil_div(F_hi_max * (num - MAX_S * den), den)
        rem = nh - idx * den
        return If_hi[idx] + ceil_div((If_hi[idx + 1] - If_hi[idx]) * rem, den)

    def Phi_F_lo(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        be = b if R >= 3 * b else R // 3
        if be <= a:
            return 0
        va = (F_lo_r(R, a) * L) // a
        vb = ceil_div(F_hi_r(R, be) * L, be)
        return va - vb if va > vb else 0

    def Phi_F_hi(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        be = b if R >= 3 * b else ceil_div(R, 3)
        if be <= a:
            return 0
        va = ceil_div(F_hi_r(R, a) * L, a)
        vb = (F_lo_r(R, be) * L) // be
        return va - vb if va > vb else 0

    def Phi_f_lo(R, a, b):
        if R <= 2 * b or b <= a:
            return 0
        va = (f_lo_r(R, a) * L) // a
        vb = ceil_div(f_hi_r(R, b) * L, b)
        return va - vb if va > vb else 0

    def Phi_f_hi(R, a, b):
        # For 2a < R <= 2b only the second endpoint vanishes.
        if R <= 2 * a or b <= a:
            return 0
        va = ceil_div(f_hi_r(R, a) * L, a)
        vb = (f_lo_r(R, b) * L) // b
        return va - vb if va > vb else 0

    def Psi_f_lo(A1, A3, a, b):
        if b <= a:
            return 0
        u_star = (A3 - A1) // 2
        total = 0
        b1 = min(b, u_star, (2 * A1) // 5)
        if b1 > a and A1 > 0:
            v_hi = If_lo_r(2 * A1 - a, 2 * a)
            v_lo = If_hi_r(2 * A1 - b1, 2 * b1)
            if v_hi > v_lo:
                total += ((v_hi - v_lo) * L) // A1
        a3 = max(a, ceil_div(A3 - A1, 2))
        b3 = min(b, (2 * A3) // 9)
        if b3 > a3 and A3 > 0:
            v_hi = If_lo_r(2 * A3 - 5 * a3, 2 * a3)
            v_lo = If_hi_r(2 * A3 - 5 * b3, 2 * b3)
            if v_hi > v_lo:
                total += ((v_hi - v_lo) * L) // A3
        return total

    def F_mid(s):
        if s <= 1.0:
            return 1.0
        if s <= 3.0:
            return 1.0 / s
        idx = int(s * DH)
        if idx >= MAX_IDX:
            return 0.5 * (F_lo[MAX_IDX] + F_hi[MAX_IDX]) / SCALE
        r = s * DH - idx
        return (0.5 * (F_lo[idx] + F_hi[idx]) * (1.0 - r) + 0.5 * (F_lo[idx + 1] + F_hi[idx + 1]) * r) / SCALE

    def f_mid(s):
        if s <= 2.0:
            return 0.0
        idx = int(s * DH)
        if idx >= MAX_IDX:
            return 0.5 * (f_lo[MAX_IDX] + f_hi[MAX_IDX]) / SCALE
        r = s * DH - idx
        return (0.5 * (f_lo[idx] + f_hi[idx]) * (1.0 - r) + 0.5 * (f_lo[idx + 1] + f_hi[idx + 1]) * r) / SCALE

    return (F_lo_r, F_hi_r, f_lo_r, f_hi_r, Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi, Psi_f_lo, F_mid, f_mid)


def check_seed(H):
    '''A rational lower bound already exceeds the old purported upper seed.'''
    h = Q(1, H)
    # log(1+v) >= v/(1+v) and each denominator is maximal at h.
    extra_lo = h**3 / (6*(1+h)*(2+h)*(3+h))
    a, b = log_bounds_q(Q(3))
    c, d = log_bounds_q(1 + h/3)
    lower = a + c + extra_lo
    upper = b + d + h**3/36
    old = ceil_div(b.numerator*SCALE, b.denominator)
    for j in range(64):
        l = 3 + h*j/64
        r = 3 + h*(j+1)/64
        area = (1/l + 1/r)*h/128
        old += ceil_div(area.numerator*SCALE, area.denominator)
    tail = ceil_div(SCALE, 36*H**3)
    assert Q(old, SCALE) < lower < upper <= Q(old+tail, SCALE)
    print(f'sieve seed H={H}: old upper below exact lower, correction +{tail}/{SCALE}')
    return old + tail


# Fixed beta=.27, uniform distribution-level model. No optimizer over weights.
a, b = Q(1, 6), Q(27, 100)
lo, hi, logh, cd = floor_L, ceil_L, log_hi_V, ceil_div
V, S = VSC, SCALE


def partition(x,y,n):
    h=(y-x)/n
    for i in range(n):
        yield x+i*h,x+(i+1)*h


def triple(n):
    acc=0
    for left,right,price in [(a,b,2),(b,Q(1,3),1)]:
        for x,y in partition(left,right,n):
            u,v=lo(x),hi(y)
            z=max(u,lo(b))
            if L-u>2*z:
                acc+=cd(logh(u,v)*logh(z,L-u-z)*L,price*(L-v))
    return Q(acc,V*V)


def quadruple(n):
    # b > 1/4. A fourth factor is possible only for t1 <= 1 - 3*b.
    assert b>Q(1,4) and 1-3*b < b
    acc=0
    for x,y in partition(a,1-3*b,n):
        u,v=lo(x),hi(y)
        tmp=0
        for t,z in partition(b,(1-x)/3,n):
            l,r=lo(t),hi(z)
            if L-u>3*l:
                tmp+=cd(logh(l,r)*logh(l,L-u-2*l)*L,L-v-r)
        acc+=cd(logh(u,v)*tmp,2*V)
    return Q(acc,V*V)


def calc(theta, n, ops, e3, e4):
    Fhi,flo=ops[1],ops[2]
    base=Q(12*flo(6*theta.numerator,theta.denominator),S)
    sub=0
    for x,y in partition(a,b,n):
        u,v=lo(x),hi(y)
        sub+=6*logh(u,v)*Fhi(6*(lo(theta)-v),L)
    sub=Q(sub,S*V)
    net=base-sub-2*(e3+e4)/theta
    return dict(theta=theta, base=base, sub=sub, e3=e3, e4=e4, lower=net, margin=net-Q('1.98'))


def check_flat(ops):
    e3, e4 = triple(24000), quadruple(180)
    results = []
    for theta in map(Q, ('0.9849', '0.98499', '0.985')):
        row = calc(theta, 30000, ops, e3, e4)
        assert row['lower'] == row['base'] - row['sub'] - 2*(row['e3']+row['e4'])/theta
        assert row['lower'] > Q('1.98002232')
        results.append(row['lower'])
        print(f"flat model theta={theta}: exact lower {row['lower']} (~{float(row['lower']):.10f})")
    assert results[0] < results[1] < results[2]


def check():
    grids = build_sieve_grids()
    assert grids[3][4*grids[-1]+1] == check_seed(grids[-1])
    check_seed(2000)
    ops = make_sieve_ops(grids)
    assert ops[7](2*L, L, 2*L) == 0 < ops[7](3*L, L, 2*L)
    assert ops[7](4*L, L, 2*L) > 0
    assert ops[5](3*L, L, 2*L) == 0 < ops[5](3*L+1, L, 2*L)
    check_flat(ops)


if __name__ == '__main__':
    check()

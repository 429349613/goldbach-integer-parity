"""Rational interval certificate for tau'(0) and the factor exp(tau'(0))."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

ref = run_path(str(Path(__file__).with_name("threshold.py")))
A, C = ref["A"], ref["C"]
T0, T1 = ref["LOWER"], ref["UPPER"]
SCALE = ref["SCALE"]
LOG_ERR, INT_ERR = ref["LOG_ERROR"], ref["INTEGRAL_ERROR"]
log_mid = ref["log_mid"]


def integral(lo, hi, a, b, one=False):
    """Integral of (1_one+log(a+bx))/(x(1-x)), with error < INT_ERR."""
    assert A <= lo < hi <= C
    mid, rad = (lo+hi)/2, (hi-lo)/2
    kernel = ref["kernel_poly"](mid, rad)
    factor = ref["log_poly"](mid, rad, a, b)
    if one:
        factor[0] += SCALE
    assert sum(map(abs, factor)) <= 16*SCALE
    assert sum(map(abs, kernel)) <= 16*SCALE
    product = ref["multiply"](factor, kernel)
    moment = sum(Q(2*product[j], j+1) for j in range(0, len(product), 2))
    return rad*moment/SCALE**2


def q_mid(t):
    # z = (s-t)/(1-t) in the univariate integral for q.
    return integral(A/(1-t), (C-t)/(1-t), 4-5*t, -5*(1-t))/3


def boundary_mid(t):
    # x = (4/5) z in the integral for a H_a.
    return Q(5,4)*integral(Q(1,4), Q(5,4)*t, 3, -4, one=True)


def exp_bounds(lo, hi):
    """Round the argument outwards, then sum positive terms and bound the tail."""
    scale = 10**25
    x, y = Q((lo*scale)//1, scale), Q(-((-hi*scale)//1), scale)
    assert 0 < x <= lo <= hi <= y < 8
    tx = ty = sx = sy = Q(1)
    count = 80
    for j in range(1, count+1):
        tx *= x/j
        ty *= y/j
        sx += tx
        sy += ty
    sy += ty*y/(count+1)/(1-y/(count+2))
    return sx, sy


def display(name, lo, hi):
    assert 0 < hi-lo < Q(1,10**17)
    print(name, ref["interval"]((hi+lo)/2, (hi-lo)/2, 18))


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    ref["check_d"]()
    assert ref["LEFT"] < T0 < T1 < ref["RIGHT"]
    assert ref["value"](T0)-ref["F_ERROR"] > 1
    assert ref["value"](T1)+ref["F_ERROR"] < 1
    # q(t) and r(t) decrease. Boundary integral and t(1-t) increase.
    n0 = 1-log_mid(4-5*T0)-q_mid(T0)-LOG_ERR-INT_ERR/3
    n1 = 1-log_mid(4-5*T1)-q_mid(T1)+LOG_ERR+INT_ERR/3
    h0, h1 = n0/(T1*(1-T1)), n1/(T0*(1-T0))
    a0 = boundary_mid(T0)-Q(5,4)*INT_ERR
    a1 = boundary_mid(T1)+Q(5,4)*INT_ERR
    assert 0 < h0 < h1 and 0 < a0 < a1
    # -2 integral log(u) du over [1/4,3/4].
    c = 1+2*log_mid(Q(2))-Q(3,2)*log_mid(Q(3))
    c0, c1 = c-4*LOG_ERR, c+4*LOG_ERR
    assert c0 > 0
    # H=0, so H_s=-t H_t-a H_a. Set lambda=-tau'(0)>0.
    lo, hi = c0*(T0+a0/h1), c1*(T1+a1/h0)
    e0, e1 = exp_bounds(lo, hi)
    assert Q("0.173701733227541071") < 1/e1 < 1/e0 < Q("0.173701733227541072")
    display('H_t', h0, h1)
    display('a H_a', a0, a1)
    display('H_s', -T1*h1-a1, -T0*h0-a0)
    display("tau'(0)", -hi, -lo)
    display("exp(tau'(0))", 1/e1, 1/e0)
    assert Q("1.371951973369030140") < lo*h0 <= hi*h1 < Q("1.371951973369030141")
    display("-tau'(0) H_t", lo*h0, hi*h1)


if __name__ == '__main__':
    check()

"""Rational enclosures for the one-label threshold. No floating point or solver."""
from fractions import Fraction as Q
from functools import lru_cache

A, B, C = Q(1, 5), Q(2, 5), Q(3, 5)
LEFT, RIGHT = Q(35, 100), Q(352, 1000)
LOWER = Q(35105286536672108528, 10**20)
UPPER = LOWER + Q(1, 10**20)
DEGREE, TERMS, SCALE = 96, 64, 10**40
LOG_ERROR = Q(1, 2**(2*TERMS))
HALF = Q(1, 2)
ROUND_ERROR = Q(DEGREE+1, SCALE)
LOG_POLY_ERROR = LOG_ERROR + ROUND_ERROR + HALF**DEGREE/(DEGREE+1)
KERNEL_ERROR = ROUND_ERROR + 8*HALF**DEGREE
FACTOR_ERROR = max(3*LOG_POLY_ERROR, KERNEL_ERROR)
# Every approximate polynomial has coefficient 1-norm <= 16, checked below.
# True and approximate factors thus have absolute value <= 17 on [-1,1].
assert FACTOR_ERROR < 1
INTEGRAL_ERROR = 3 * 17**2 * FACTOR_ERROR
# Total absolute coefficients of the integrals in 1-H(1,t) are at most 5/2.
F_ERROR = LOG_ERROR + 3*INTEGRAL_ERROR
assert F_ERROR < Q(1, 10**23)


@lru_cache(None)
def log_mid(v):
    """Use 2 atanh((v-1)/(v+1)). Error < LOG_ERROR."""
    u = (v-1)/(v+1)
    assert isinstance(u, Q) and abs(u) <= HALF
    assert 2*HALF**(2*TERMS+1)/((2*TERMS+1)*(1-HALF**2)) < LOG_ERROR
    power = u
    out = Q(0)
    for j in range(TERMS):
        out += power/(2*j+1)
        power *= u*u
    return 2*out


def scaled(x):
    return (x.numerator*SCALE)//x.denominator


def log_poly(center, radius, a, b):
    """Log(a+b*x) with x=center+radius*y and |y|<=1."""
    v = a+b*center
    q = -b*radius/v
    assert v > 0 and abs(q) <= HALF
    coeff = [scaled(log_mid(v))]
    power = q
    for k in range(1, DEGREE+1):
        coeff.append(scaled(-power/k))
        power *= q
    return coeff


def kernel_poly(center, radius):
    """1/(x(1-x)) = 1/x + 1/(1-x)."""
    u, v = 1/center, 1/(1-center)
    p, q = -radius*u, radius*v
    assert u+v <= 8 and max(abs(p), abs(q)) <= HALF
    coeff = []
    for _ in range(DEGREE+1):
        coeff.append(scaled(u+v))
        u, v = p*u, q*v
    return coeff


def multiply(x, y):
    prod = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            prod[i+j] += a*b
    return prod


@lru_cache(None)
def integral(lo, hi, second=()):
    """Integral of log(4-5x)/(x(1-x)), optionally times a signed sum of logs."""
    assert A <= lo < hi <= C
    mid, rad = (lo+hi)/2, (hi-lo)/2
    factors = [kernel_poly(mid, rad), log_poly(mid, rad, 4, -5)]
    if second:
        assert len(second) <= 3
        factor = [0]*(DEGREE+1)
        for sign, a, b in second:
            assert sign in (-1, 1)
            coeff = log_poly(mid, rad, a, b)
            factor = [c+sign*d for c, d in zip(factor, coeff)]
        factors.append(factor)
    product = [1]
    for poly in factors:
        assert sum(map(abs, poly)) <= 16*SCALE
        product = multiply(product, poly)
    moment = sum(Q(2*product[j], j+1) for j in range(0, len(product), 2))
    return rad*moment/SCALE**len(factors)


LOG_5X_MINUS_1 = ((1, -1, 5),)
J3 = integral(A, C)/3
J4 = integral(B, C, LOG_5X_MINUS_1)/6


def value(t):
    """Change z=x+y in the q integral and first integrate over x."""
    assert LEFT <= t <= RIGHT
    low = integral(B, t+A, LOG_5X_MINUS_1)
    # log(5t) + log(5z-1) - log(5(z-t)).
    high = integral(t+A, C, ((1, 5*t, 0), (1, -1, 5), (-1, -5*t, 5)))
    return log_mid((1-t)/t)+integral(A, t)+(2*low+high)/3-J3-J4


def fixed(k, places):
    sign = '-' if k < 0 else ''
    a, b = divmod(abs(k), 10**places)
    return f'{sign}{a}.{b:0{places}d}'


def interval(v, err, places):
    unit = 10**places
    low = ((v-err)*unit)//1
    high = -((-(v+err))*unit//1)
    return f'[{fixed(low,places)}, {fixed(high,places)}]'


def check_d():
    # q(x) <= (v log v-v+1)/2, v=3-5x. At t=RIGHT the majorant
    # increases up to x=1-2t, then decreases. See accompanying proof.
    x0 = 1-2*RIGHT
    assert A < x0 < LEFT < RIGHT
    log_two_up = log_mid(Q(2))+LOG_ERROR
    derivative = 2/(1-A-RIGHT)-5/(4-5*x0)-Q(5, 2)*log_two_up
    assert derivative > 0
    v = 3-5*x0
    peak = log_mid(4-5*x0)+(v*log_mid(v)-v+1)/2-1
    err = (1+v/2)*LOG_ERROR
    assert peak+err < -Q(17,1000)
    print('D majorant at x=37/125', interval(peak, err, 16))


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    check_d()
    print('J3', interval(J3, INTEGRAL_ERROR/3, 20))
    print('J4', interval(J4, INTEGRAL_ERROR/6, 20))
    assert LEFT < LOWER < UPPER < RIGHT
    for t in (LEFT, RIGHT):
        v = value(t)
        assert (v-F_ERROR > 1) if t == LEFT else (v+F_ERROR < 1)
        print('1-H(1,t)', t, interval(v, F_ERROR, 18))
    left_gap, right_gap = value(LOWER)-1, value(UPPER)-1
    assert left_gap-F_ERROR > 0 > right_gap+F_ERROR
    print('-H(1,lower)', interval(left_gap, F_ERROR, 26))
    print('-H(1,upper)', interval(right_gap, F_ERROR, 26))
    print('root between', fixed((LOWER*10**20)//1, 20),
          'and', fixed((UPPER*10**20)//1, 20))


if __name__ == '__main__':
    check()

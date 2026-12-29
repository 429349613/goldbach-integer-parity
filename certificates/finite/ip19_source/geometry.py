"""Rational bounds for the three-prime density, degree ratio and dual test."""
from fractions import Fraction as Q
from math import factorial


def log_approx(x):
    """One logarithm, absolute error below 2^-118."""
    def unit(t):
        u = (t-1)/(t+1)
        assert 0 <= u <= Q(1, 3)
        return 2*sum(u**k/k for k in range(1, 81, 2))
    assert Q(1, 32) <= x <= 32
    sign = 1 if x >= 1 else -1
    x = x if sign == 1 else 1/x
    e = 0
    while x > 2:
        x /= 2
        e += 1
    assert e <= 5 and 6*3*Q(1, 3)**81 < Q(1, 2**118)
    return sign*(unit(x)+e*unit(Q(2)))


def dilog(x):
    assert 0 <= x <= Q(3, 4)
    assert 4*Q(3, 4)**301 < Q(1, 2**120)
    return sum(x**k/k**2 for k in range(1, 301))


def negative(t):
    return -dilog(t/(1+t))-log_approx(1+t)**2/2


def density(a, b, theta):
    assert 0 < a < 1-b-a < b < 1-theta < Q(1, 2)
    l, m, u = a/(1-a), (1-a-b)/(a+b), b/(1-b)
    first = log_approx(u)*log_approx(m/l) + dilog(u*m)-dilog(u*l)-negative(m)+negative(l)
    second = -log_approx(l)*log_approx(u/m)-dilog(l*u)+dilog(l*m)+negative(u)-negative(m)
    err = Q(1, 2**100)
    assert log_approx(b/a)+err < 2
    J = (first+second)/3
    lo = (10**9*(J-err))//1
    hi = -((-10**9*(J+err))//1)
    assert lo > 501000000 and hi-lo <= 2
    print(f"a={a}, b={b}, theta={theta}: {lo} < 10^9 J < {hi}")


def path_geometry():
    """Bound every product of consecutive bins, including the central joint."""
    width, step = Q(1001, 1000), Q(101, 100)
    low, edge, long = Q(55, 100), Q(44, 100), Q(11, 10)
    assert edge/low*width < 1 < step < long
    assert Q(1, 4)*step < edge <= edge*step**2*width**2 < Q(3, 4)
    assert Q(1, 4)*step < low*long <= low*long*width**2 < Q(3, 4)
    assert edge*step**2*width**2 < 1
    assert Q(1, 8) < 1-Q(13, 25)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    path_geometry()
    density(Q(1, 8), Q(197, 400), Q(507, 1000))
    density(Q(2, 25), Q(479, 1000), Q(13, 25))
    assert sum(Q(339, 400)**k/factorial(k) for k in range(7)) > Q(7, 3)
    assert Q(339, 400)+Q(1, 12)+Q(5, 216) < Q(477, 500)
    print("The density upper bound for cap 2 and at most three factors is below 0.954.")


if __name__ == "__main__":
    check()

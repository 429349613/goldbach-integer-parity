"""以有理数核验两素项、三素项及联合主系数的余量。"""
from fractions import Fraction as Q
from math import comb


def binom_tail(n, k, t):
    return sum(comb(n, j) * t**j * (1-t)**(n-j) for j in range(k, n+1))


def beta_integral(n, j):
    # Integral from 0 to 1 of x^(2(n-j)) (1-x^2)^j.
    h = 2*(n-j)+1
    result = Q(1, h)
    for i in range(1, j+1):
        result *= Q(2*i, h+2*i)
    return result


def upper_log(q):
    assert 1 <= q <= 4
    t = (q-1)/(q+1)
    return sum(2*t**(2*j+1)/(2*j+1) for j in range(12)) + 2*t**25/(25*(1-t*t))


def upper_simplex(a0):
    # Ordered triple integral, bounded by the left Riemann sum.
    step = (Q(1, 3)-a0)/4096
    scale = 10**15
    total = 0
    for j in range(4096):
        a = a0+j*step
        x = step*upper_log((1-2*a)/a)/(a*(1-a))*scale
        total += -(-x.numerator//x.denominator)
    return Q(total, scale)


n2, k2, t0 = 200, 146, Q(13, 20)
i2 = 2*sum(comb(n2, j)*beta_integral(n2, j) for j in range(k2, n2+1))
i2 -= 2*binom_tail(n2, k2, t0)
assert Q(1024973, 10**6) < i2 < Q(1024975, 10**6)
assert 4*Q(201, 1000)*(1-Q(201, 1000)) < t0

n3 = 10**10
k3 = n3*399//2000
assert Q(k3, n3) == Q(399, 2000)
assert Q(n3, k3) < 6
assert Q(n3, 4)/(n3*Q(1, 5)-k3)**2 <= Q(1, 10000)
g = k3-1-(n3-1)*Q(199, 1000)
assert g > 0 and Q(n3-1, 4)/g**2 < Q(1, 8000)
scale3 = 7*Q(10000, 9999)**3
rough_integral = upper_simplex(Q(199, 1000))
i3_upper = scale3*(rough_integral+Q(6**3, 12*8000))
assert i3_upper < Q(73, 25)
assert 2*(3-i3_upper) > Q(4, 25)

print(f"I2 in (1.024973,1.024975), value={float(i2):.12f}")
print(f"ordered integral from .199 < {float(rough_integral):.12f}")
print(f"I3 < {float(i3_upper):.12f}, joint coefficient > {float(2*(3-i3_upper)):.12f}")

# A rational Chebyshev polynomial gate of much smaller degree, with the
# same transition endpoints. For K=T_d(v)^2, its normalized density
# outside the transition is at most 4/(gap * base^(2d)).
gap, d = Q(1, 2000), 11000
base = 1 + Q(17, 10)*gap
assert Q(4, 1)/gap * 10000 < base**(2*d)
assert Q(17, 10)**2 < 3
cheb_upper = scale3*(rough_integral + Q(36, 10000*12))
assert cheb_upper < Q(29, 10)
print(f"Chebyshev gate degree {4*d+1}, I3 < {float(cheb_upper):.12f}, "
      "fixed joint coefficient = 1/5 with prime row I3+1/10 < 3")

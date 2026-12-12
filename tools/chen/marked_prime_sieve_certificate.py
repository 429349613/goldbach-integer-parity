"""Exact exponent-polytope and logarithm checks for reflected marked-prime rows."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial


class Affine(tuple):
    """c + a*t + b*u."""
    def __new__(cls, c=0, a=0, b=0):
        return super().__new__(cls, map(F, (c, a, b)))

    def __add__(self, other):
        if not isinstance(other, Affine):
            other = Affine(other)
        return Affine(*(x+y for x, y in zip(self, other)))

    __radd__ = __add__

    def __mul__(self, n):
        return Affine(*(x*n for x in self))

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def at(self, t, u):
        return self[0] + self[1]*t + self[2]*u


T = Affine(0, 1)
U = Affine(0, 0, 1)
ZERO = Affine()
THETA = F(7, 32)
ETA = F(1, 100000)
HB = 2*ETA
EPS = F(1, 10**8)


def vertices(constraints):
    result = set()
    for (c, a, b), (f, d, e) in combinations(constraints, 2):
        det = a*e-b*d
        if det:
            t, u = (b*f-c*e)/det, (c*d-a*f)/det
            if all(g.at(t, u) >= 0 for g in constraints):
                result.add((t, u))
    return result


def sieve_cells(a, b, d, strategy):
    base = [T-a, b-T, U-HB, F(1, 3)+HB-U]
    if strategy == 'two':
        cases = [('two', [])]
    elif strategy == 'switch':
        cases = [('two', [d-T-U]), ('one', [U-d+T])]
    elif strategy == 'near':
        cut = T + 2*ETA
        cases = [('two', [cut-U]), ('one', [U-cut])]
    else:
        raise ValueError(strategy)
    for axis, extra in cases:
        if axis == 'two':
            low, high = U-ETA, d-T
            for A, condition in ((low, high-low), (high, low-high)):
                yield base + extra + [condition], (A, T, d-T-A)
        else:
            k = 2*U+2*(d-T)-1
            for B, condition in ((ETA+ZERO, -k), (ETA+k, k)):
                yield base + extra + [condition], (T, B, d-T-B)


# On the shared boundaries either representation is legal.
BANDS = [(".20", ".21", ".57", 'two'), (".21", ".22", ".559", 'two'),
         (".22", ".23", ".525", 'two'), (".23", ".234", ".51", 'two'),
         (".234", ".25", ".51", 'switch'), (".25", ".254", ".505", 'near'),
         (".254", ".2545", ".508", 'near'), (".2545", ".255", ".5062", 'near'),
         (".255", ".2555", ".50365", 'near'), (".2555", ".256", ".50115", 'near'),
         (".256", ".2562", ".50015", 'near')]


def check_band(a, b, d, strategy):
    bounds = [F(5)]*4
    for constraints, (A, B, C) in sieve_cells(a, b, d, strategy):
        for t, u in vertices(constraints):
            v, w, y = (q.at(t, u) for q in (A, B, C))
            assert min(v, w, y) >= 0 and v+w+y == d
            gaps = [u-v, 1-(2*u+w+2*y),
                    2-(THETA+u+v+5*w+2*y),
                    2-(2*THETA*(u+y-w)+u+v+5*w+2*y)]
            bounds = list(map(min, bounds, gaps))
    assert all(x >= m*EPS for x, m in zip(bounds, (2, 16, 30, 30)))
    return bounds


def log_bounds(x, n=36):
    assert x >= 1
    y = (x-1)/(x+1)
    s = 2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return s, s + 2*y**(2*n+1)/((2*n+1)*(1-y*y))


def fee(a, b, d):
    lo, hi = log_bounds(b*(d-a)/(a*(d-b)))
    return 2*lo/d, 2*hi/d


def credit(rows):
    lo = hi = F(0)
    for a, b, d, _ in rows:
        x, y = fee(a, b, F(1, 2))
        s, t = fee(a, b, d)
        lo += x-t
        hi += y-s
    return lo, hi


def lower_before_small_prime_removal(g, rows):
    return F(40, 11)*log_bounds(F(7, 4))[0] - fee(F(1, 5), g, F(1, 2))[1] + credit(rows)[0]


def show_interval(value, n=10):
    scale = 10**n
    k = int(value*scale // 1)
    return f'[{k}/{scale}, {k+1}/{scale}]'


if __name__ == '__main__':
    rows = [(F(a), F(b), F(d), s) for a, b, d, s in BANDS]
    for a, b, d, s in rows:
        gaps = check_band(a, b, d, s)
        print(a, b, d, s, 'min gaps', *(str(x) for x in gaps))
    simple = [(F('.20'), F('.22'), F('.55'), 'two')]
    check_band(*simple[0])
    assert lower_before_small_prime_removal(F('.26425'), simple) > F('.05327')
    assert lower_before_small_prime_removal(F('.268'), rows) > F('.00998')
    print('simple .26425', show_interval(lower_before_small_prime_removal(F('.26425'), simple)))
    print('full .268', show_interval(lower_before_small_prime_removal(F('.268'), rows)))
    extension = [row for row in rows if row[0] >= F('.254')]
    print('added credit after .254', show_interval(credit(extension)[0]))
    print('full credit over BV', show_interval(credit(rows)[0]))
    a, stop, gamma = F('.20'), F('.254'), F('.27')
    h = 1 - F('1.001')*THETA/2
    slope = F(5, 2)
    low_band_fee = 2/h*log_bounds(stop*(h-slope*a)/(a*(h-slope*stop)))[1]
    for gamma, claimed in [(F('.27'), F('.0333')), (F('.271'), F('.00109')),
                           (F('.27103'), F('.000125'))]:
        assert gamma+F('.22') < F('.5') and gamma/F('.02') >= 13
        low_branch_error = 2*gamma/(11*F('.02')**2*factorial(10)) + F(50, factorial(13))
        previous = (F(40, 11)*log_bounds(F(7, 4))[0] - low_band_fee
                    - fee(stop, gamma, F('.5'))[1] - low_branch_error)
        combined = previous + credit(extension)[0]
        assert combined > claimed
        print('combined middle-branch negative magnitude', gamma, show_interval(combined))

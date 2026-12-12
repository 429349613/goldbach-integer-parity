"""Independent integer certificate for the Buchstab credit from 25/224 to 1/7."""
from array import array
from fractions import Fraction as F
from math import factorial


SCALE = 10**15


def ceil_div(a, b):
    return -(-a//b)


def scaled_numerator(mesh):
    """Enclose exp(-Euler)*s*F(s) on the grid 3 <= s <= 4."""
    lower = array('Q', [2*SCALE])
    upper = array('Q', lower)
    previous_integrand_lo = 0
    for i in range(1, mesh+1):
        # log(s-2) = 2 atanh(a), with a=(s-3)/(s-1) in [0, 1/3].
        denom = 2*mesh+i
        power_lo = i*SCALE//denom
        power_hi = ceil_div(i*SCALE, denom)
        square_lo = power_lo*power_lo//SCALE
        square_hi = ceil_div(power_hi*power_hi, SCALE)
        log_lo = log_hi = 0
        for odd in range(1, 27, 2):
            log_lo += 2*power_lo//odd
            log_hi += ceil_div(2*power_hi, odd)
            power_lo = power_lo*square_lo//SCALE
            power_hi = ceil_div(power_hi*square_hi, SCALE)
        log_hi += ceil_div(2*power_hi*9, 27*8)
        # The kernel 2 log(s-2)/(s-1) increases from 3 to 4.
        # Its left or right endpoint times the grid width bounds the increment.
        lower.append(lower[-1]+previous_integrand_lo)
        upper.append(upper[-1]+ceil_div(2*log_hi, denom))
        previous_integrand_lo = 2*log_lo//denom
    return lower, upper


def gain_bounds(mesh=160_000, cells=64_000):
    lower, upper = scaled_numerator(mesh)

    def sieve_function(s, want_lower):
        assert 2 < s < 4
        if s <= 3:
            numerator = 2*SCALE
        else:
            j = (s-3)*mesh
            if want_lower:
                numerator = lower[j.numerator//j.denominator]
            else:
                numerator = upper[ceil_div(j.numerator, j.denominator)]
        if want_lower:
            return numerator*s.denominator//s.numerator
        return ceil_div(numerator*s.denominator, s.numerator)

    left, right, level = F(25, 224), F(1, 7), F(249, 448)
    width = (right-left)/cells
    gain_lo = gain_hi = 0
    for k in range(cells):
        a = left+k*width
        b = a+width
        # F decreases; the baseline and improved arguments both decrease in t.
        old_lo = sieve_function(level/a-1, True)
        new_hi = sieve_function((1+b)/(2*b)-1, False)
        old_hi = sieve_function(level/b-1, False)
        new_lo = sieve_function((1+a)/(2*a)-1, True)
        gain_lo += int(max(0, old_lo-new_hi)*width/b**2)
        cell_hi = max(0, old_hi-new_lo)*width/a**2
        gain_hi += ceil_div(cell_hi.numerator, cell_hi.denominator)
    return F(gain_lo, SCALE), F(gain_hi, SCALE)


if __name__ == '__main__':
    gain_lo, gain_hi = gain_bounds()
    assert gain_lo > F('.0144291') and gain_hi < F('.0144391')
    print('independent gain interval', gain_lo, gain_hi)
    # The older lower bound at the new cut, including the low-prime cost,
    # uses the exact formulas in the independently checked marked-prime rows.
    from marked_prime_sieve_certificate import BANDS, THETA, credit, fee, log_bounds
    a, stop, gamma = F(1, 5), F('.254'), F('.2764')
    h = 1-F('1.001')*THETA/2
    slope = F(5, 2)
    fee_before = 2/h*log_bounds(stop*(h-slope*a)/(a*(h-slope*stop)))[1]
    rows = [(F(l), F(r), F(d), s) for l, r, d, s in BANDS if F(l) >= stop]
    cost_low_primes = 2*gamma/(11*F('.02')**2*factorial(10)) + F(50, factorial(13))
    assert gamma+F('.22') < F('.5') and gamma < 2*a and gamma/F('.02') > 13
    margin = (F('2.1963356') + gain_lo - fee_before - fee(stop, gamma, F('.5'))[1]
              + credit(rows)[0] - cost_low_primes)
    margin_units = margin*SCALE
    lower = F(margin_units.numerator//margin_units.denominator, SCALE)
    print('signed magnitude lower bound at .2764', lower)
    assert lower > F('.00251')

"""Rational enclosures for the least-prime-factor row construction on [1/8, 3/20].

The input is an exponent interval, not a sample of integers or primes.
"""
from fractions import Fraction
from math import factorial


GRID = 1000
SCALE = 10**24
MARGIN = Fraction(1, 10**6)


def round_up(value):
    return -((-value.numerator) // value.denominator)


def dickman_grid():
    lower = [SCALE] * (GRID + 1)
    upper = lower.copy()
    for i in range(GRID + 1, 6 * GRID + 1):
        # u*rho(u)=integral from u-1 to u. The right-end sum includes rho(i/M).
        lower.append(sum(lower[i-GRID+1:i]) // (i-1))
        upper.append((sum(upper[i-GRID:i])+i-1) // i)
    return lower, upper


def partition(left, right, parts):
    return [(left + (right-left)*i/parts, left + (right-left)*(i+1)/parts)
            for i in range(parts)]


def certify():
    lower, upper = dickman_grid()
    band = partition(Fraction(1, 8), Fraction(3, 20), 25)
    auxiliary = partition(Fraction(3, 10), Fraction(69, 200), 10)
    row_bounds = [Fraction(0)] * len(band)

    def density(t, marked, *, high):
        rest = 1-t-marked
        index = GRID * (rest/t-1)
        assert 0 <= index <= 6*GRID
        if high:
            value = upper[index.numerator // index.denominator]
        else:
            value = lower[round_up(index)]
        return Fraction(value, SCALE) / rest

    differences = ((1, Fraction(55, 100)), (2, Fraction(37, 100)),
                   (3, Fraction(8, 100)))
    for i in reversed(range(len(band))):
        left, right = band[i]
        diagonal = sum((y-x)/y*density(left, x, high=False) for x, y in auxiliary)
        harmonic = sum((y-x)/x for x, y in band[i:])
        forcing = sum(coefficient * harmonic**j/factorial(j) *
                      density(right, j*band[-1][1], high=True)
                      for j, coefficient in differences)

        def interaction(prime_upper):
            return sum((y-x)/x * density(right, prime_upper+y, high=True)
                       for x, y in auxiliary)

        self_interaction = interaction(right) * (right-left)/left
        cross = sum(interaction(y)*(y-x)/x*row_bounds[j]
                    for j, (x, y) in enumerate(band) if j > i)
        assert diagonal > self_interaction
        needed = (forcing + cross + MARGIN) / (diagonal - self_interaction)
        row_bounds[i] = Fraction(round_up(needed*10**6), 10**6)
        assert (diagonal-self_interaction)*row_bounds[i] >= forcing+cross+MARGIN

    assert max(row_bounds) == Fraction(4539, 20000) < Fraction(1, 4)
    print(f'{len(band)} intervals; max coefficient = {max(row_bounds)}; margin = {MARGIN}')


if __name__ == '__main__':
    certify()

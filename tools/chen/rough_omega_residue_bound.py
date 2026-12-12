"""Upper cells for the Buchstab factor-count layers at u=180, modulo 5."""

from fractions import Fraction
from itertools import accumulate
from math import factorial


def residue_bounds(u=180, modulus=5, cells=400, scale=10**10):
    last = u*cells
    layer = [0]*cells + [(cells*scale+i-1)//i for i in range(cells, last+1)]
    totals = [0]*modulus
    for rank in range(1, u+1):
        totals[rank % modulus] += layer[last]
        if rank < u:
            prefix = list(accumulate(layer))
            layer = [0]*cells + [(prefix[i-cells]+i-1)//i for i in range(cells, last+1)]
    return [Fraction(total, scale) for total in totals]


def log_lower(r):
    t = Fraction(r-1, r+1)
    return 2*sum(t**(2*j+1)/(2*j+1) for j in range(14))


if __name__ == "__main__":
    gamma_upper = sum(Fraction(1, n) for n in range(1, 4097))-12*log_lower(2)
    x = Fraction(5775, 10000)
    assert gamma_upper < x
    exp_lower = sum((-x)**j/factorial(j) for j in range(8))
    assert exp_lower > Fraction(561, 1000)
    denominator = (85*exp_lower+2*log_lower(3))/89
    results = residue_bounds()
    for a, raw in enumerate(results):
        ratio = 4*raw/denominator
        assert ratio < Fraction(896, 1000)
        upper_ppm = -(-ratio.numerator*10**6//ratio.denominator)
        print(f"{a}: raw <= {raw}, conditional <= {upper_ppm}/1000000 + o(1)")

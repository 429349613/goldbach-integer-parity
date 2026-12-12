"""Bound the compensated cutoff sum for the zero-prime parity model, gamma=99/200."""
from fractions import Fraction
from math import factorial

from central_sixth_certificate import SCALE, ceil_div, log_bounds, print_interval
from rough_overlap_certificate import linear, triple_volumes


def cutoff_correction(cells):
    """The two nonnegative boundary corrections from triples and four-prime products."""
    a, gamma, half = Fraction(1, 5), Fraction(99, 200), Fraction(1, 2)
    h = (half - gamma) / cells
    lower = upper = 0
    for i in range(cells):
        left, right = gamma + i*h, gamma + (i+1)*h
        u_lo = log_bounds((left-a)/a)[0]
        u_hi = log_bounds((right-a)/a)[1]
        v_lo = log_bounds((1-right-a)/a)[0]
        v_hi = log_bounds((1-left-a)/a)[1]
        c_lo = log_bounds((1-right-a)/(right-a))[0]
        c_hi = log_bounds((1-left-a)/(left-a))[1]
        lo = (c_lo + u_lo*v_lo)*h/(right*(1-right))
        hi = (c_hi + u_hi*v_hi)*h/(left*(1-left))
        lower += (SCALE*lo)//1
        upper += ceil_div(SCALE*hi, 1)
    return Fraction(lower,SCALE), Fraction(upper,SCALE)


def largest_pair_band(mesh):
    """Two exponent coordinates in [2/5,99/200], unit main term includes the H weight 2."""
    den = 200 * mesh
    lower = upper = 0
    # On this square each coordinate is larger than 1-u-v, hence
    # 1/[u*v*(1-u-v)] increases in each coordinate.
    for i in range(80*mesh,99*mesh):
        for j in range(80*mesh,99*mesh):
            lower += SCALE*den // (i*j*(den-i-j))
            upper += ceil_div(SCALE*den, (i+1)*(j+1)*(den-i-j-2))
    return Fraction(lower,SCALE), Fraction(upper,SCALE)


if __name__ == "__main__":
    all_triples, large = triple_volumes(Fraction(1,5),480000)
    balanced = linear((1,all_triples),(-1,large))
    small_upper = Fraction(2)*Fraction(99,200)/(20*Fraction(9,20000)**2*factorial(19))
    net = linear((1,(1,1)),(-2,balanced),(-1,log_bounds(Fraction(101,99))),
                 (1,cutoff_correction(40)),(1,(-small_upper,small_upper)))
    print_interval("net Kmid/W, up to o(1)", *net)
    # Marker band Q=(x^.45,sqrt(x)*exp(-sqrt(log x))]. On the rough
    # triple shell, a single marked factor h in [.45,.495) contributes
    # at least 2*4*log(61/40) per unit dh beyond the pure parity model.
    marked_small = Fraction(2)*Fraction(99,200)/(11*Fraction(9,20000)**2*factorial(10))
    marked_lo = (net[0] + small_upper + log_bounds(Fraction(101,99))[0]
                 + 8*Fraction(9,200)*log_bounds(Fraction(61,40))[0] - marked_small)
    assert marked_lo > Fraction(39,100)
    print_interval("marked Kmid/W certified lower constant", marked_lo, marked_lo)
    band = largest_pair_band(40)
    print_interval("positive three-factor block/W", *band)
    pmin = (band[0]-Fraction(298,1000))/2
    print_interval("per-block required lower count at budget 0.298",pmin,pmin)
    assert net[0]>Fraction(342,1000)
    assert band[0]>Fraction(429,1000)

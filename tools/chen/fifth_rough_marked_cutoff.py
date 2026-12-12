"""Certify the extra Buchstab gain below 1/7 and the resulting signed cutoffs."""
from fractions import Fraction as F
from math import factorial

from balanced_semiprime_buchstab import LEVEL, START
from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds
from marked_prime_sieve_certificate import BANDS, THETA, credit, fee
from rough_cutoff_parity_profile import dickman_lower, dickman_upper


def small_mark_gain(mesh=120_000, segments=14_400):
    h_lo, h_hi = buchstab_grid(mesh, 4*mesh)
    rho_lo = dickman_lower(mesh, 3*mesh)
    rho_hi = dickman_upper(mesh, SCALE, 3)

    def scaled_F(s):
        i = int(s * mesh)
        assert mesh < i < 4*mesh
        lo = (h_lo[i] + rho_lo[i+1-mesh]) * mesh // (i+1)
        hi = ceil_div((h_hi[i+1] + rho_hi[i-mesh]) * mesh, i)
        return lo, hi

    total = F(0)
    step = (F(1, 7) - START) / segments
    for j in range(segments):
        a = START + j*step
        b = a + step
        # F decreases and both arguments decrease with t. The endpoint
        # choices below give a lower bound on the improvement on all [a,b].
        old_lo, _ = scaled_F(LEVEL / a - 1)
        _, new_hi = scaled_F((1+b)/(2*b) - 1)
        # Bound each cell separately by integer fixed-point rounding.
        total += int(max(0, old_lo-new_hi) * step / b**2)
    return total / SCALE


def main():
    gain = small_mark_gain()
    assert gain > F(144, 10_000)
    baseline = F(21963356, 10**7) + gain
    a, stop = F(1, 5), F(254, 1000)
    h = 1 - F(1001, 1000)*THETA/2
    slope = F(5, 2)
    first_fee = 2/h * log_bounds(stop*(h-slope*a)/(a*(h-slope*stop)))[1]
    extension = [(F(l), F(r), F(level), mode)
                 for l, r, level, mode in BANDS if F(l) >= stop]
    savings = credit(extension)[0]
    print(f"extra sift gain >= {gain:.10f}; rough mass >= {baseline:.10f}")
    for gamma, target in [
        (F(27,100), F(209,1000)),
        (F(11,40), F(477,10000)),
        (F(69,250), F(154,10000)),
        (F(2764,10000), F(24,10000)),
    ]:
        assert gamma + F(22,100) < F(1,2) and gamma / F(2,100) >= 13
        low_error = 2*gamma/(11*F(2,100)**2*factorial(10)) + F(50,factorial(13))
        margin = baseline - first_fee - fee(stop, gamma, F(1,2))[1] + savings - low_error
        assert margin > target
        print(f"gamma={gamma}, negative magnitude > {target}, lower={margin:.10f}")
    for small_factor_limit, target in [(F(9,20), F(727,10000)), (F(89,200), F(31,10000))]:
        tail = log_bounds((1-small_factor_limit) / small_factor_limit)[1]
        chen_mass = baseline - F(343915,100000) * (F(421,1000) + tail)
        assert chen_mass > target
        print(f"smaller-factor exponent={small_factor_limit}: prime-or-semiprime > {target}")


if __name__ == "__main__":
    main()

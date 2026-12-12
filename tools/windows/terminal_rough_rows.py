"""Upper costs for deleting complete rough-divisor rows near the 0.495 cutoff."""
from fractions import Fraction

from least_factor_sieve_gap import dickman_upper


def row_cost(kappa, width, rho, mesh, scale):
    gamma = Fraction(495, 1000)
    spare = Fraction(49, 10000)  # 0.4999 - gamma
    epsilon = Fraction(45, 100000)
    omega_bound = Fraction(57, 100)
    segments = 600
    step = width / segments
    low_cost = Fraction(0)
    for j in range(segments):
        left, right = j * step, (j + 1) * step
        s = min((spare + r) / max(epsilon, r) for r in (left, right))
        i = int((s - 1) * mesh)
        low_cost += step * 2 * Fraction(rho[i], scale) / (spare + left)
    low_cost *= omega_bound / kappa
    smallest_t = gamma - width
    smallest_u = smallest_t / kappa
    assert smallest_u > 2 and (1 - gamma) / kappa > 2 and width < kappa
    c_upper = Fraction(rho[int((smallest_u - 1) * mesh)], scale) / smallest_u
    high_cost = (2 * omega_bound + c_upper) * omega_bound * width / kappa**2
    # Keep the upper cofactor cutoff min(x^.2, least prime of d).
    # With an extracted least prime of logarithmic size r, the remaining
    # d-profile contributes 2*omega - c and the other side omega.
    fifth = Fraction(1, 5)
    u_fifth = smallest_t / fifth
    c_fifth = Fraction(rho[int((u_fifth - 1) * mesh)], scale) / u_fifth
    fifth_cost = (2 * omega_bound + c_fifth) * omega_bound * width / fifth**2
    other_cost = omega_bound**2 * width * (1/kappa**2 - 1/fifth**2)
    return low_cost + high_cost, low_cost + fifth_cost + other_cost


def main():
    scale, mesh = 10**30, 10_000
    rho = dickman_upper(mesh, scale, 15)
    for kappa, width, bound in [
        (Fraction(1, 5), Fraction(3, 2000), Fraction(3371, 100000)),
        (Fraction(1, 10), Fraction(3, 2000), Fraction(10557, 100000)),
        (Fraction(1, 20), Fraction(45, 100000), Fraction(11697, 100000)),
    ]:
        cost, refined = row_cost(kappa, width, rho, mesh, scale)
        assert cost < bound
        print(f"kappa={kappa}, width={width}, upper={cost:.12f}, "
              f"with the cofactor cutoff <= {refined:.12f}")


if __name__ == "__main__":
    main()

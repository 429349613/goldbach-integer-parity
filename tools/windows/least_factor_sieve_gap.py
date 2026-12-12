"""Certify the linear-sieve cost of removing a least-prime-factor range."""
from fractions import Fraction


def dickman_upper(mesh, scale, largest_argument):
    """Monotonicity and u*rho(u) = integral_(u-1)^u rho give upper Riemann sums."""
    bounds = [scale] * (mesh + 1)
    window_sum = mesh * scale
    for i in range(mesh + 1, largest_argument * mesh + 1):
        upper = (window_sum + i - 1) // i
        bounds.append(upper)
        window_sum += upper - bounds[i - mesh]
    return bounds


def main():
    mesh = 10_000
    scale = 10**32
    bounds = dickman_upper(mesh, scale, 19)
    cases = [
        (Fraction(4995, 10000), Fraction(1, 50000), Fraction(20), Fraction(3, 10**8)),
        (Fraction(46, 100), Fraction(3, 1000), Fraction(13), Fraction(45, 100000)),
        (Fraction(4501, 10000), Fraction(11, 2000), Fraction(9), Fraction(29, 10000)),
        (Fraction(4501, 10000), Fraction(1, 180), Fraction(891, 100), Fraction(4, 1000)),
    ]
    for gamma, epsilon, s, budget in cases:
        assert gamma + epsilon * s < Fraction(1, 2)
        index = (s - 1) * mesh
        assert index.denominator == 1
        rho = Fraction(bounds[int(index)], scale)
        cost = 54 * gamma * rho / (s * epsilon**2)
        assert cost < budget
        print(f"gamma={gamma} epsilon={epsilon} s={s} rho_upper={rho}")
        print(f"normalized cost <= {cost} < {budget}")


if __name__ == "__main__":
    main()

"""Rational lower bounds for the positive reflected-sieve sector."""

from fractions import Fraction as Q

from balanced_semiprime_buchstab import primitive_bounds
from central_sixth_certificate import log_bounds


def upper_row_cost(eta):
    t0 = Q(111, 500)
    cost = primitive_bounds(Q(1, 5), t0, Q(57, 64), Q(5, 2))[1]
    bands = (
        (t0, Q("0.230"), Q("0.525")),
        (Q("0.230"), Q("0.250"), Q("0.510")),
        (Q("0.250"), Q("0.254"), Q("0.505")),
        (Q("0.254"), Q("0.2545"), Q("0.508")),
        (Q("0.2545"), Q("0.255"), Q("0.5062")),
        (Q("0.255"), Q("0.2555"), Q("0.50365")),
        (Q("0.2555"), Q("0.256"), Q("0.50115")),
        (Q("0.256"), Q("0.2562"), Q("0.50015")),
        (Q("0.2562"), Q("0.26"), Q("0.500")),
    )
    assert t0 < eta <= bands[-1][1]
    for a, b, level in bands:
        if eta > a:
            cost += primitive_bounds(a, min(eta, b), level, 1)[1]
    return cost


if __name__ == "__main__":
    eta = Q("0.2562")
    cap = Q("3.43915") * log_bounds(Q(3, 2))[1]**2
    gross = Q("2.1963356") - upper_row_cost(eta)
    assert gross > Q("0.57210") and gross-cap > Q("0.006699")

    chen = Q("2.1963356") - Q("3.43915") * Q("0.421")
    base = Q(16, 25) * chen
    uniform_quadratic = base - cap*log_bounds(Q(3, 2))[1] / 25
    assert uniform_quadratic > Q("0.46984")
    delta_max = Q(1, 100)
    ratio = 4*cap / (1-4*delta_max**2)
    near_half = base - ratio*delta_max*(2*delta_max)**2
    assert 5*near_half-ratio > Q("0.13")

    print("positive mass, signed margin:", float(gross), float(gross-cap))
    print("quadratic margin, mixed margin/delta:",
          float(uniform_quadratic), float(5*near_half-ratio))

    chan = Q("3.3808684")
    for cutoff, target in ((Q("0.45"), Q("0.09454")), (Q("0.444"), Q("0.01248"))):
        tail = log_bounds((1-cutoff)/cutoff)[1]
        bound = Q("2.1963356") - chan*(Q("0.421") + tail)
        assert bound > target
        print("Chan upper coefficient, Chen window", cutoff, float(bound))
    eta = Q("0.2566")
    improved = Q("2.1963356") - upper_row_cost(eta) - chan*log_bounds(Q(3, 2))[1]**2
    assert improved > Q("0.00347")
    print("Chan upper coefficient, reflected presieve", eta, float(improved))

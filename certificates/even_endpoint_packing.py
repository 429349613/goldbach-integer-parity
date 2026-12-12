"""Replay rough-factor endpoint certificates with the Python standard library."""

from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json


def packing_mass(grid, cutoff, rows):
    """A row assigns units of 10^-6 to three equal-width uniform marginals."""
    if type(grid) is not int or grid <= 0 or not Q(1, 2) <= cutoff < 1:
        raise ValueError("invalid grid or divisor cutoff")
    used = defaultdict(int)
    total = 0
    for i, j, k, units in rows:
        if any(type(value) is not int for value in (i, j, k, units)):
            raise ValueError("nonintegral witness")
        if not 0 <= i <= j <= k or units <= 0:
            raise ValueError("invalid row")
        if 2 * (i + j + k) + 3 != grid:
            raise ValueError("the three bin centers do not sum to one")
        if Q(2 * i, grid) < 2 * cutoff - 1 or Q(2 * (k + 1), grid) > Q(3, 5):
            raise ValueError("a bin leaves the admissible exchange region")
        for index in (i, j, k):
            used[index] += units
        total += units
    for index, units in used.items():
        capacity = Q(4 * grid, grid**2 - 4 * index**2)
        if Q(units, 10**6) > capacity:
            raise ValueError(f"semiprime marginal capacity exceeded in bin {index}")
    return Q(total, 10**6)


def log_four_upper(terms=16):
    x = Q(1, 3)
    partial = 4 * sum(x**(2*j+1) / (2*j+1) for j in range(terms))
    return partial + 4*x**(2*terms+1) / ((2*terms+1) * (1-x*x))


def triple_volume_upper(degree=32):
    partial = Q(0)
    coefficients = Q(0)
    for d in range(1, degree + 1):
        if d % 2:
            coefficients += Q(1, d)
        partial += 2 * coefficients / ((d+1) * 2**(d+1))
    return partial + Q(1, 2**degree)


def verify():
    entries = json.loads(Path(__file__).with_name("even_endpoint_packing.json")
                         .read_text(encoding="utf-8"))
    expected = {Q(1, 2): (Q(427, 1000), Q(-59, 1000)),
                Q(13, 25): (Q(421561, 10**6), Q(-4, 1000))}
    if sorted(Q(entry["cutoff"]) for entry in entries) != sorted(expected):
        raise ValueError("unexpected or missing cutoff")
    four_volume_cap = Q(5, 288)
    for entry in entries:
        cutoff = Q(entry["cutoff"])
        mass = packing_mass(entry["grid"], cutoff, entry["rows"])
        required_mass, promised_upper = expected[cutoff]
        upper = 3*(log_four_upper() + four_volume_cap) - 10*mass
        if mass != required_mass or upper >= promised_upper:
            raise ValueError("insufficient certified mass or margin")
        print(f"cutoff={cutoff}, boxes={len(entry['rows'])}, mass={mass}, "
              f"even endpoint < {promised_upper}")
    odd = 3 - 7*triple_volume_upper()
    even = 12 - 7*log_four_upper() - 37*four_volume_cap
    if odd <= Q(15735, 100000) or even <= Q(1653, 1000):
        raise ValueError("quadratic endpoint bounds failed")
    print("quadratic: odd endpoint > 0.15735, even endpoint > 1.653")
    # Sorted triangle with every pair product greater than m^(13/20).
    cap = Q(7, 20)
    side = 3*cap - 1
    volume = side**2 / (2*6 * (cap-side) * cap**2)
    log_three_halves_lower = 2*(Q(1, 5) + Q(1, 375))
    proportion = volume / log_three_halves_lower
    if proportion != Q(625, 44688) or Q(20, 3)*proportion >= Q(933, 10000):
        raise ValueError("large-modulus corner bound failed")
    print("all three products above m^(13/20): cross cost < 0.0933 M eventually")


if __name__ == "__main__":
    verify()

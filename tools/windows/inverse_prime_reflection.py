"""Position/inverse cells for the fixed target 2*3**j. Standard library only."""

from collections import Counter
from math import isqrt


def spurious_bound(modulus, position_radius, inverse_radius, first_scale=3):
    """Full group, oriented x=1 (mod 3), y=-1 (mod 3); least signed residues."""
    if min(position_radius, inverse_radius) < 0 or 2 * max(position_radius, inverse_radius) >= modulus:
        raise ValueError("radii must be nonnegative and strictly below half the modulus")
    total = 0
    scale = first_scale
    while scale <= min(position_radius, inverse_radius):
        s = position_radius // scale - position_radius // (3 * scale)
        t = inverse_radius // scale - inverse_radius // (3 * scale)
        total += 2 * scale * s * t
        scale *= 3
    return total


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return flags


def root_in_branch(s, constant, target_modulus):
    """Lift the simple root x=1 mod 3 of x*x-s*x+constant."""
    root, current = 1, 3
    while current < target_modulus:
        current = min(current * current, target_modulus)
        derivative_inverse = pow(2 * root - s, -1, current)
        root = (root - (root * root - s * root + constant) * derivative_inverse) % current
    return root


def count_false_prime_pairs(modulus, radius, divisor, lower, upper, flags):
    """Enumerate only nonzero errors by Hensel lifting. Exact hits are never tested here."""
    count = 0
    same_cell = 0
    scale = divisor
    while scale <= radius:
        residual_modulus = modulus // scale
        bound = radius // scale
        units = [u for u in range(-bound, bound + 1) if u % 3]
        inverses = [(v, pow(v, -1, residual_modulus)) for v in units]
        for u in units:
            s = u * scale
            shifted_target = 2 * modulus + s
            if shifted_target % 2:
                continue
            lo = max(lower, shifted_target - upper)
            hi = min(upper, shifted_target - lower)
            for v, inverse in inverses:
                if (u + v) % 3:
                    continue
                root = root_in_branch(s, u * inverse % residual_modulus, residual_modulus)
                first = lo + (root - lo) % residual_modulus
                for p in range(first, hi + 1, residual_modulus):
                    if not (flags[p] and flags[shifted_target - p]):
                        continue
                    count += 1
                    x = p % modulus
                    inverse_x = pow(x, -1, modulus)
                    width = radius + 1
                    same_position = x // width == ((x - s) % modulus) // width
                    same_inverse = inverse_x // width == ((inverse_x - scale * v) % modulus) // width
                    if same_position and same_inverse:
                        same_cell += 1
        scale *= 3
    return count, same_cell


def audit(j, coarse=False):
    modulus = 3**j
    target = 2 * modulus
    divisor = 3**(j // 4) if coarse else 3
    if coarse:
        radius = isqrt(isqrt((divisor * modulus)**2 // modulus.bit_length()))
    else:
        radius = isqrt(modulus) // modulus.bit_length()
    lower = 2 * modulus // 3 + 1
    upper = 4 * modulus // 3 - 1
    flags = prime_flags(upper)
    plus, minus = Counter(), Counter()
    exact = 0
    for p in range(lower, upper + 1):
        if not flags[p]:
            continue
        if p % 3 == 1:
            x, bins = p % modulus, plus
            exact += int(flags[target - p])
        else:
            x, bins = -p % modulus, minus
        cell = (x % divisor, x // (radius + 1), pow(x, -1, modulus) // (radius + 1))
        bins[cell] += 1
    joint = sum(n * minus[cell] for cell, n in plus.items())
    geometric = spurious_bound(modulus, radius, radius, divisor)
    cell_error = None
    if coarse:
        error, cell_error = count_false_prime_pairs(modulus, radius, divisor, lower, upper, flags)
        assert joint - cell_error == exact
    else:
        error = geometric
    assert error <= geometric
    assert joint - error <= exact <= joint
    return target, divisor, radius, joint, geometric, error, max(0, joint - error), cell_error, exact


def verify_group_formula():
    for j in range(2, 6):
        modulus = 3**j
        points = [(x, pow(x, -1, modulus)) for x in range(1, modulus, 3)]
        checks = [(0, 3), (1, 2), (3, 3), (4, 8), (9, 15), (16, 20)]
        for s, t in checks:
            if 2 * max(s, t) >= modulus:
                continue
            count = 0
            for x, a in points:
                for y, b in points:
                    dx, da = abs(x-y), abs(a-b)
                    if x != y and min(dx, modulus-dx) <= s and min(da, modulus-da) <= t:
                        count += 1
            assert count == spurious_bound(modulus, s, t)


def integer_root(n, degree):
    lo, hi = 0, 1
    while hi**degree <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def audit_even_target(n):
    """Two unequal inverse cells. Left endpoint always less than the midpoint."""
    if n < 30 or n % 2:
        raise ValueError("expected an even target at least 30")
    modulus = 3
    while modulus < n:
        modulus *= 3
    s = integer_root(modulus**2, 5)
    t = integer_root(modulus**6 // modulus.bit_length()**5, 10)
    flags = prime_flags(n)
    left = [p for p in range(n // 3 + 1, n // 2) if flags[p]]
    right = [z for z in range(n // 3 + 1, n // 2) if z % 3 and flags[n - z]]

    def cell(x):
        return (x % 3, x // (s + 1), pow(x, -1, modulus) // (t + 1))

    counts = Counter(cell(z) for z in right)
    joint = sum(counts[cell(p)] for p in left)
    exact = sum(flags[n - p] for p in left)
    right_set = set(right)
    aliases = 0
    for p in left:
        label = cell(p)
        for shift in range(3, s + 1, 3):
            for z in (p - shift, p + shift):
                if z in right_set and cell(z) == label:
                    aliases += 1
    assert joint - aliases == exact
    return n, modulus, s, t, joint, aliases, exact


if __name__ == "__main__":
    verify_group_formula()
    print("mode N divisor radius joint integer_error error_used lower_bound cell_error actual_unordered")
    for j in (9, 11, 13, 14):
        for coarse in (False, True):
            print("lift" if coarse else "fine", *audit(j, coarse))
    print("general N modulus S T joint same_cell_nonzero actual_distinct_unordered")
    for n in (10000, 30030, 100042):
        print("general", *audit_even_target(n))

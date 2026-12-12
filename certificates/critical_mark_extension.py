"""Rational lower sums for the uncharged SV-44 least-factor interval."""

from fractions import Fraction as Q
from math import ceil, floor
import sys

from fixed_strip_joint import DENOM, LEFT, RIGHT, ROUGH, SCALE, SPECTRAL
from fixed_strip_joint import old_level, receipts, savings, weight
from semiprime_short_block import ratio_ceiling, short_block_credit


START = Q(19, 96)
STOP = Q(51, 256)
TO_RATIO = Q(8, 3) / DENOM
# Exact output of fixed_strip_joint.savings(36, 256, 8192). Recompute with
# --recheck-old; the default skips that previous three-dimensional grid.
OLD_SAVINGS = Q(530247533, 10**12), Q(363133684, 10**12)


def shape_density(a0, a1, cells):
    """Lower integrals over c of 1/(abc) and w(c)/(abc), b=1-c-a."""
    dc = (RIGHT - LEFT) / cells
    raw = weighted = 0
    for j in range(cells):
        c0 = LEFT + j * dc
        c1 = c0 + dc
        upper_denominator = a1 * c1 * (1 - a0 - c0)
        raw += floor(SCALE / upper_denominator)
        weighted += floor(SCALE * weight(c0) / upper_denominator)
    return raw * dc / SCALE, weighted * dc / SCALE


def least_factor_integral(a0, a1, cells):
    """Lower integral in t for the original source's smallest prime exponent."""
    dt = (STOP - START) / cells
    total = 0
    for j in range(cells):
        t1 = START + (j + 1) * dt
        level = min(1 - a1 - 2*t1, (2 - SPECTRAL + 3*a0 - 2*t1) / 5)
        if level <= a1 or 2*a1 + t1 - level >= Q(1, 2) or level <= 2*t1:
            continue
        # f0(s)=2 log(s-1)/s is increasing on [2,4].  For its certified
        # lower bound use the first two positive terms of atanh((s-2)/s).
        s = level / t1
        v = (s - 2) / s
        f_lower = 4 * (v + v**3 / 3) / s
        total += floor(SCALE * f_lower / (4*t1*t1))
    return total * dt / SCALE


def extension_credit(cells=96):
    # The old level d0(t) is decreasing, with d0(START)=2*START.
    # Hence the old lower-sieve credit vanishes throughout this interval.
    assert old_level(START) == 2*START and old_level(STOP) < 2*STOP
    # A positive improvement requires 4t-(2-theta)/3 < a < 1-4t.
    # These endpoints meet at STOP. The other small prime b >= (1-c)/2
    # is always outside the possible region. The whole (a,c) rectangle
    # below respects a <= b <= c; zero-credit cells are discarded.
    assert 4*STOP - (2-SPECTRAL)/3 == 1-4*STOP
    max_a = 1-4*START
    assert ROUGH < max_a < (1-RIGHT)/2 and 1-LEFT-ROUGH < LEFT
    assert (1-ROUGH-2*START) / START < 4
    da = (max_a - ROUGH) / cells
    raw = weighted = Q(0)
    for i in range(cells):
        a0 = ROUGH + i*da
        a1 = a0 + da
        kernel = least_factor_integral(a0, a1, cells)
        mass, tagged_mass = shape_density(a0, a1, cells)
        raw += da * kernel * mass
        weighted += da * kernel * tagged_mass
    assert 0 < weighted < raw
    return raw, weighted


def previous_ceilings(recheck=False):
    """Reproduce just the two exact bounds used in fixed_strip_joint.verify."""
    _, (_, band_integral_hi), _ = receipts()
    if recheck and savings() != OLD_SAVINGS:
        raise ValueError("the previous integral certificate has changed")
    old_raw, old_weighted = OLD_SAVINGS
    band = Q(6877, 3000) * band_integral_hi / DENOM - TO_RATIO * old_weighted
    whole = ratio_ceiling(short_block_credit()) - TO_RATIO * old_raw
    return band, whole


def outward(value, upper, digits=14):
    scale = 10**digits
    n = ceil(scale*value) if upper else floor(scale*value)
    return f"{n // scale}.{n % scale:0{digits}d}"


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--recheck-old"]):
        raise SystemExit("usage: critical_mark_extension.py [--recheck-old]")
    raw, weighted = extension_credit()
    prior_band, prior_whole = previous_ceilings(bool(sys.argv[1:]))
    for name, credit, prior in (
        ("weighted strip", weighted, prior_band),
        ("unweighted full domain", raw, prior_whole),
    ):
        gain = TO_RATIO * credit
        updated = prior - gain
        print(f"{name}: integral credit >= {outward(credit, False)}")
        print(f"  previous / M <= {outward(prior, True)}")
        print(f"  additional gain / M >= {outward(gain, False)}")
        print(f"  updated / M <= {outward(updated, True)}")
        print(f"  exact updated ceiling: {updated}")

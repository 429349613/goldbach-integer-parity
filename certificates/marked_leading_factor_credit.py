"""Directed lower sums for least-factor rows below the old 1/8 cutoff."""

from fractions import Fraction as Q
from functools import cache
from math import floor

from fixed_strip_joint import DENOM, LEFT, RIGHT, ROUGH, SPECTRAL, weight
from 二次反射分带有理核验 import SieveTable


def paired_mark_credit(grid=1000, stride=4):
    """Lower sum with two prime marks together in the first modulus slot."""
    total = 0
    # Only complete cells are used, with disjoint, ordered mark intervals.
    for ic in range(450, 500-stride+1, stride):
        c0, c1 = Q(ic, grid), Q(ic+stride, grid)
        for ia in range(200, 275, stride):
            a0, a1 = Q(ia, grid), Q(ia+stride, grid)
            b0, b1 = 1-c1-a1, 1-c0-a0
            if a1 > b0:
                continue
            source_mass = weight(c0)/(a1*b1*c1)
            for it in range(140, 176-stride+1, stride):
                t0, t1 = Q(it, grid), Q(it+stride, grid)
                # Upper-bound every one-mark level actually used in the
                # previous proof. The slot conditions can be dropped here.
                old = max((1-t0)/2, *(
                    min(1-lo-2*t0, (2-SPECTRAL+3*hi-2*t0)/5)
                    for lo, hi in ((a0, a1), (b0, b1))
                ))
                for iu in range(108, it-stride+1, stride):
                    u0, u1 = Q(iu, grid), Q(iu+stride, grid)
                    if b0 <= t1+u1:
                        continue
                    new = (5-SPECTRAL-7*b1-t1-u1)/8
                    capped = min(new, 3*u0)
                    benchmark = old-u0
                    if capped <= benchmark:
                        continue
                    assert benchmark > u1
                    gain = 2*u0*(1/benchmark - 1/capped)
                    total += floor(10**18*gain*source_mass/(4*t1*u1*u1))
    return Q(total, 10**18)*Q(stride, grid)**4


def verify(panels=24, steps=96, mesh=2048):
    table = SieveTable(mesh=mesh)
    scale = table.scale
    # The old two-mark refinement uses the middle interval only.
    cuts = (Q(1, 12), Q(1, 10), Q(23, 200), Q(1, 8))
    bands = list(zip(cuts, cuts[1:]))
    credit = [Q(0) for _ in bands]
    tag_only = Q(0)

    @cache
    def kernel(lo, hi, band):
        v, w = bands[band]
        width = (w - v) / steps
        values, tagged_values = [], []
        for i in range(steps):
            t0, t1 = v + i*width, v + (i+1)*width
            assert 1 - t0 <= 2 - SPECTRAL - 5*t0
            old_hi = table.bracket((1-t0)/(2*t0), True)[1]
            # Third-slot mark, with either of the smaller source primes short.
            d = min(1-hi-2*t1, (2-SPECTRAL+3*lo-2*t1)/5)
            good_slot = d > hi and 2*hi+t1-d < Q(1, 2)
            lower_s = d/t1 if good_slot else Q(0)
            # The identified prime and the residual sieve primes may instead
            # be allocated together using the full ordered support vector.
            tagged_s = (Q(1147, 2000)-t1)/t1 if band == 0 else Q(0)
            tagged = table.bracket(min(Q(6), tagged_s), True)[0] if tagged_s else Q(0)
            lower = table.bracket(min(Q(6), lower_s), True)[0] if lower_s > 2 else Q(0)
            factor = scale/(4*t1*t1)
            tagged_values.append(floor(factor * max(Q(0), tagged-old_hi)))
            values.append(floor(factor * max(Q(0), max(lower, tagged)-old_hi)))
        return values, tagged_values

    for i in range(panels):
        dc = (RIGHT-LEFT)/panels
        c0, c1 = LEFT+i*dc, LEFT+(i+1)*dc
        u0, u1 = (1-c1)/2-ROUGH, (1-c0)/2-ROUGH
        for j in range(panels):
            x0, x1 = Q(j, panels), Q(j+1, panels)
            a0, a1 = ROUGH+u0*x0, ROUGH+u1*x1
            b0, b1 = 1-c1-ROUGH-u0*x1, 1-c0-ROUGH-u1*x0
            # b=1-c-ROUGH-((1-c)/2-ROUGH)*x decreases in c and x.
            cell_mass = dc*u0*weight(c0)/(panels*a1*b1*c1)
            for band, (start, end) in enumerate(bands):
                av, tagged = kernel(a0, a1, band)
                bv, _ = kernel(b0, b1, band)
                cell_weight = cell_mass*(end-start)/(steps*scale)
                credit[band] += Q(floor(scale*cell_weight*sum(map(max, av, bv))), scale)
                if band == 0:
                    tag_only += Q(floor(scale*cell_weight*sum(tagged)), scale)

    old_ratio = Q(10238084877, 10**11)
    strip_hi = Q(665386, 10**7)
    # To replace the old two-mark rectangle, give back its certified saving.
    rectangle_charge = Q(607, 10**6)*strip_hi
    gain = credit[0]+credit[2]+max(Q(0), credit[1]-rectangle_charge)
    paired = paired_mark_credit()
    ratio = old_ratio-Q(8, 3)*(gain+paired)/DENOM
    print("weighted lower sums", [floor(x*10**10) for x in credit], "/ 10^10")
    print("uniform marked-vector lower sum", floor(tag_only*10**10), "/ 10^10")
    print("paired marks in first slot", floor(paired*10**10), "/ 10^10")
    print("B/M upper numerator", -floor(-ratio*10**10), "/ 10^10")
    print("improvement lower numerator", floor((old_ratio-ratio)*10**10), "/ 10^10")
    return ratio


if __name__ == "__main__":
    verify()

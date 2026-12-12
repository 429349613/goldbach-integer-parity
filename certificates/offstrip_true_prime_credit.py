"""Lower sums on source shapes disjoint from the near-square divisor strip."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, floor

from fixed_strip_joint import DENOM, SPECTRAL, old_level
from 二次反射分带有理核验 import SieveTable


def merged_level(t0, t1):
    """Lower bound from the two ordered-support alternatives in Proposition 6.1."""
    alpha = Q(1001, 1000)
    theta = SPECTRAL
    h = (1-alpha*theta+3*t0)/7
    tail = h-t0
    mu = min((1-theta)/(4-3*theta), (1-alpha*theta)/4)
    if t1 >= mu or h < t1:
        return Q(0)
    long_pair = min((1+h)/2, (1-(Q(3, 2)-2*theta)*2*t1)/(1+theta),
                    1-(alpha*theta+6*t1)/2)
    short_pair = min((5-4*theta-(3-4*theta)*tail)/(8-6*theta),
                     (5-alpha*theta-3*tail)/8, 1-2*tail)
    if short_pair <= (1+t1)/2:
        return Q(0)
    return min(long_pair, short_pair)


def certificate(grid=4000, t_steps=192, mesh=8192):
    table = SieveTable(mesh=mesh)
    scale = table.scale
    bands = (Q(1, 13), Q(1, 10), Q(23, 200), Q(1, 8), Q(19, 96))

    @cache
    def band_levels(band):
        step = (bands[band+1]-bands[band])/t_steps
        rows = []
        for j in range(t_steps):
            t0 = bands[band]+j*step
            t1 = t0+step
            previous = table.bracket(old_level(t0)/t0, True)[1]
            merged = merged_level(t0, t1)-t1 if t1 <= Q(1, 8) else Q(0)
            rows.append((t0, t1, previous, merged))
        return rows

    @cache
    def kernels(n0, n1, band):
        values = []
        for t0, t1, old, merged in band_levels(band):
            level = min(1-n1-2*t1, (2-SPECTRAL+3*n0-2*t1)/5)
            valid = level > n1 and 2*n1+t1-level < Q(1, 2)
            s = max(level if valid else Q(0), merged)/t1
            new = table.bracket(min(Q(6), s), True)[0] if s > 2 else Q(0)
            values.append(floor(scale*max(Q(0), new-old)/(4*t1*t1)))
        return values

    def old_rotation(bounds):
        gain = Q(0)
        for low, high in bounds:
            if low >= Q(1, 2):
                continue
            upper = min(1-low, (2-SPECTRAL+3*high)/5)
            gain = max(gain, 1-Q(1404395, 10**7)-1/(2*upper))
        return gain

    # Cover only closed cells entirely inside the ordered triangle.
    dc = Q(2, grid)
    regions = ((Q(1, 3), Q(9, 20)), (Q(1, 2), Q(29, 50)))
    sums = []
    for left, right in regions:
        total = used = 0
        for i in range(ceil(left/dc), floor(right/dc)):
            c = (i*dc, (i+1)*dc)
            for j in range(ceil(Q(1, 5)/dc), floor(Q(1, 3)/dc)+1):
                a = (j*dc, (j+1)*dc)
                b = (1-c[1]-a[1], 1-c[0]-a[0])
                if a[1] > b[0] or b[1] > c[0]:
                    continue
                bounds = (a, b, c)
                gain = Q(0)
                for band in range(len(bands)-1):
                    best = map(max, zip(*(kernels(*n, band) for n in bounds)))
                    amount = sum(best)*(bands[band+1]-bands[band])/(scale*t_steps)
                    if band == 1:
                        amount = max(Q(0), amount-Q(607, 10**6))
                    gain += amount
                gain = max(Q(0), gain-old_rotation(bounds))
                if gain:
                    total += floor(scale*gain*dc*dc/(a[1]*b[1]*c[1]))
                    used += 1
        sums.append((used, Q(total, scale)))
    old = Q(62530677260, 10**11)
    result = old - Q(8, 3)*sum(x for _, x in sums)/DENOM
    print("positive cells and integral bounds", sums)
    print("T3/M upper numerator", ceil(result*10**10), "/ 10^10")
    return result


if __name__ == "__main__":
    assert certificate() < Q(6224708486, 10**10)

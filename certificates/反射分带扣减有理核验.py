"""证明分带积分相对八倍包络的净扣减率超过 0.134。"""

from fractions import Fraction as Q

from marked_sieve_bounds import log_bounds


def sieve_density(s):
    if s <= 2:
        return Q(0), Q(0)
    assert s <= 4
    lo, hi = log_bounds(s - 1, terms=16)
    return 2 * lo / s, 2 * hi / s


def level(t):
    return min((1 - t) / 2, (2 - Q(7, 32) - 5 * t) / 2)


def relative_gain(cells=4096):
    edges = [Q(1, 9), Q(1, 6), Q(25, 128), Q(19, 96)]
    scale = 10 ** 9
    total = Q(0)
    for left, right in zip(edges, edges[1:]):
        width = (right - left) / cells
        integer_sum = 0
        for i in range(cells):
            a = left + i * width
            b = a + width
            new_low, _ = sieve_density(level(b) / b)
            _, old_high = sieve_density((Q(1, 2) - a) / a)
            y = scale * max(0, new_low - old_high) / (4 * b * b)
            integer_sum += y.numerator // y.denominator
        total += width * integer_sum / scale
    return total


def triple_integral_upper(cells=4096):
    width = (Q(1, 3) - Q(1, 5)) / cells
    scale = 10 ** 9
    total = 0
    for i in range(cells):
        a = Q(1, 5) + i * width
        _, hi = log_bounds((1 - 2 * a) / a, terms=16)
        y = scale * hi / (a * (1 - a))
        total += -(-y.numerator // y.denominator)
    return width * total / scale


if __name__ == '__main__':
    gain = relative_gain()
    assert gain > Q(134, 1000)
    print(f'分格下界 {float(gain):.10f}，严格大于 134/1000')
    log_32, _ = log_bounds(Q(3, 2), terms=16)
    ratio3 = (1 - gain) * triple_integral_upper() / log_32
    ratio4 = Q(83, 5472) / log_32
    assert ratio3 < Q(868, 1000)
    assert ratio4 < Q(375, 10000)
    assert ratio3 + ratio4 < Q(905, 1000)
    print(f'T3/M上极限 <= {float(ratio3):.10f}；T4/M上极限 <= {float(ratio4):.10f}')

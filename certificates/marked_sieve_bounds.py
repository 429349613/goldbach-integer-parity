"""以有理数上、下界核验大素因子标记的换筛积分。"""

from fractions import Fraction


def log_bounds(x, terms=10):
    v = (x - 1) / (x + 1)
    assert 0 <= v < 1
    low = sum(2 * v ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * v ** (2 * terms + 1) / ((2 * terms + 1) * (1 - v * v))
    return low, low + tail


def composite_upper(b, cells=2048):
    width = (Fraction(1, 2) - b) / cells
    scale = 10 ** 10
    upper_integer_sum = 0
    for j in range(cells):
        t = b + j * width
        _, log_high = log_bounds(4 - 5 * t)
        y = scale * (1 + log_high) / (t * (1 - t))
        upper_integer_sum += -(-y.numerator // y.denominator)
    log_low, _ = log_bounds(Fraction(3, 2))
    return width * upper_integer_sum / (scale * log_low)


if __name__ == '__main__':
    for numerator, denominator, ceiling in [(9, 20, 7348), (479, 1000, 2985), (12, 25, 2840), (49, 100, 1404)]:
        b = Fraction(numerator, denominator)
        upper = composite_upper(b)
        assert upper < Fraction(ceiling, 10000)
        print(f'b={b}: upper = {float(upper):.9f} < {ceiling}/10000')
    contamination = Fraction(400, 9 * 46) * Fraction(56, 81) ** 2
    assert contamination > Fraction(46, 100)
    print(f'contamination lower = {contamination} > 46/100')

"""Exact fourth-order loss on the long-prime sector [0.52, 0.54].

All exponents are relative to log(n). For two distinct short primes
with exponents above 1/5 the input charge 3 is the excess of a
four-times-natural upper bound over the natural comparison mass. For
the wider cutoff 0.049 the second calculation assumes a two-times-natural
upper bound and a zero semiprime lower bound.
"""

from fractions import Fraction as Q
from math import ceil, comb, floor


SMALL = Q(1, 5)
LONG_LO, LONG_HI = Q(52, 100), Q(54, 100)
SHORT_LO, SHORT_HI = 1 - LONG_HI, 1 - LONG_LO
EVEN_ORDER = 16


def log_one_plus_bounds(t):
    """Consecutive even and odd Taylor partial sums for 0 <= t < 1."""
    assert 0 <= t < 1
    lower = sum((-1) ** (k + 1) * t**k / k for k in range(1, EVEN_ORDER + 1))
    return lower, lower + t ** (EVEN_ORDER + 1) / (EVEN_ORDER + 1)


def semiprime_loss():
    """Integral of 140*x^3*(1-x)^3 - 1/(1-x) over the short exponent."""
    poly = 140 * sum(
        (-1) ** k * comb(3, k) * (SHORT_HI ** (k + 4) - SHORT_LO ** (k + 4)) / (k + 4)
        for k in range(4)
    )
    t = (SHORT_HI - SHORT_LO) / (1 - SHORT_HI)
    log_lo, log_hi = log_one_plus_bounds(t)
    return poly - log_hi, poly - log_lo


def triple_cumulative(c, a=SMALL, even_order=EVEN_ORDER):
    """J_a(c) for triples with both short exponents >= a and long exponent >= c."""
    # Set b=1-a-c and t=(b-x)/c in 140 int_a^b x^3(1-x)^3 log((1-a-x)/c) dx.
    b = 1 - a - c
    tmax = (b - a) / c
    assert even_order > 0 and even_order % 2 == 0
    assert 0 < tmax < 1
    # Coefficients of (b-c*t)^3*(1-b+c*t)^3, a nonnegative weight on [0,tmax].
    coeffs = [Q(0)] * 7
    for i in range(4):
        left = comb(3, i) * b ** (3 - i) * (-c) ** i
        for j in range(4):
            right = comb(3, j) * (1 - b) ** (3 - j) * c**j
            coeffs[i + j] += left * right

    def moment(k):
        return 140 * c * sum(
            coef * tmax ** (k + j + 1) / (k + j + 1)
            for j, coef in enumerate(coeffs)
        )

    lower = sum((-1) ** (k + 1) * moment(k) / k for k in range(1, even_order + 1))
    return lower, lower + moment(even_order + 1) / (even_order + 1)


def check_signs():
    # Semiprime high coefficient H2=140[x(1-x)]^4-x, omitting (log n/L)^8.
    # x(1-x) increases on this interval below 1/2.
    assert 0 < SHORT_LO < SHORT_HI < Q(1, 2)
    h2_lower = 140 * (SHORT_LO * (1 - SHORT_LO)) ** 4 - SHORT_HI
    assert h2_lower > Q(53, 1000)
    # For three distinct primes H3=-x*g(y)-y*g(x), g(x)=140*x^4*(1-x)^3.
    # SMALL <= x,y <= SHORT_HI-SMALL < 4/7; g' has sign 4-7*x there.
    assert SMALL < SHORT_HI - SMALL < Q(4, 7)
    h3_upper = -2 * SMALL * 140 * SMALL**4 * (1 - SMALL) ** 3
    assert h3_upper == -Q(3584, 78125)
    return h2_lower, h3_upper


def outward(bound, upper=False, digits=12):
    """Decimal rendering by outward integer rounding."""
    scaled = bound * 10**digits
    value = ceil(scaled) if upper else floor(scaled)
    integer, places = divmod(abs(value), 10**digits)
    return f"{'-' if value < 0 else ''}{integer}.{places:0{digits}d}"


def certify():
    h2, h3 = check_signs()
    s_lo, s_hi = semiprime_loss()
    j52_lo, j52_hi = triple_cumulative(LONG_LO)
    j54_lo, j54_hi = triple_cumulative(LONG_HI)
    # By symmetry, integrating -H3 over unordered short exponents once is
    # the full ordered triangle integral of 140*x^3*(1-x)^3/(1-x-y).
    # Integrating y first gives J(.52)-J(.54), with no extra factor of two.
    triple_lo, triple_hi = j52_lo - j54_hi, j52_hi - j54_lo
    total_lo, total_hi = s_lo + 3 * triple_lo, s_hi + 3 * triple_hi
    room = Q(7, 512) - total_hi
    assert 0 < s_lo <= s_hi and 0 < triple_lo <= triple_hi
    assert Q("0.0120148") < total_lo <= total_hi < Q("0.0120151")
    assert room > Q("0.00165")
    print(f"H2 >= {h2}; H3 <= {h3}")
    for label, lower, upper in (
        ("S", s_lo, s_hi),
        ("J(.52)-J(.54)", triple_lo, triple_hi),
        ("S+3*(J(.52)-J(.54))", total_lo, total_hi),
    ):
        print(f"{label} in [{outward(lower)}, {outward(upper, upper=True)}]")
    print(f"7/512 - total >= {outward(room)}")

    # A two-times-natural triple cap has excess T over the comparison column.
    # Even with this cap, a zero semiprime lower bound still charges the full S.
    a = Q("0.049")
    wide52_lo, wide52_hi = triple_cumulative(LONG_LO, a, 120)
    wide54_lo, wide54_hi = triple_cumulative(LONG_HI, a, 120)
    t_lo, t_hi = wide52_lo - wide54_hi, wide52_hi - wide54_lo
    gap_lo, gap_hi = s_lo + t_lo - Q(7, 512), s_hi + t_hi - Q(7, 512)
    share_lo, share_hi = gap_lo / s_hi, gap_hi / s_lo
    assert Q("0.01250909144") < t_lo <= t_hi < Q("0.01250909146")
    assert Q("0.0043589") < gap_lo <= gap_hi < Q("0.0043591")
    assert Q("0.789") < share_lo <= share_hi < Q("0.791")
    for label, lower, upper in (
        ("T (a=.049)", t_lo, t_hi),
        ("S+T-7/512 (two-times cap)", gap_lo, gap_hi),
        ("(S+T-7/512)/S", share_lo, share_hi),
    ):
        print(f"{label} in [{outward(lower)}, {outward(upper, upper=True)}]")


if __name__ == "__main__":
    certify()

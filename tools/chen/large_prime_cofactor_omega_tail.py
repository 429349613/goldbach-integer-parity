"""Enclose the natural large-prime row density with Omega(cofactor) >= 9.

Coordinates are measured in units of log(N^.005). The full cofactor
has coordinate T in [107.9,108], and the unique prime has exponent >52.2.
Only integer and rational operations are used.
"""

from array import array
from fractions import Fraction as Q

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div


MESH = 2000
TEN_T_MIN, TEN_T_MAX, TEN_B = 1079, 1080, 522


def next_tail(low, high, factors):
    """Bounds on F_j(v)=v*H_j(v), from those for F_(j-1)."""
    lo = array("Q", [0]) * len(low)
    hi = array("Q", [0]) * len(high)
    for i in range(factors * MESH, len(low) - 1):
        # F_j'=F_(j-1)(v-1)/(v-1), with nondecreasing numerator.
        j = i - MESH
        lo[i + 1] = lo[i] + low[j] // (j + 1)
        hi[i + 1] = hi[i] + ceil_div(high[j + 1], j)
    return lo, hi


def enclose(factors, low, high, c_lo, c_hi):
    """Integrate H_j(v)/(T-v), allowing every T in the given interval."""
    lower = upper = 0
    for i in range(factors * MESH, (TEN_T_MIN - TEN_B) * MESH // 10):
        lower += 10 * MESH * low[i] // ((i + 1) * (TEN_T_MAX * MESH - 10 * i))
    for i in range(factors * MESH, ceil_div((TEN_T_MAX - TEN_B) * MESH, 10)):
        upper += ceil_div(10 * MESH * high[i + 1], i * (TEN_T_MIN * MESH - 10 * (i + 1)))
    return Q(lower, c_hi), Q(upper, c_lo)


def main():
    # H_1=omega. An invariant interval for omega on [7,8] traps e^(-gamma).
    low, high = buchstab_grid(MESH, 56 * MESH)
    c_lo = min(low[i] * MESH // (i + 1) for i in range(7 * MESH, 8 * MESH))
    c_hi = max(ceil_div(high[i + 1] * MESH, i) for i in range(7 * MESH, 8 * MESH))
    assert 0 < c_lo <= c_hi < SCALE
    for j in range(2, 10):
        low, high = next_tail(low, high, j)
        if j >= 8:
            left, right = enclose(j, low, high, c_lo, c_hi)
            digits = 10**12
            print(f"Omega(s) >= {j}: [{left * digits // 1}, {ceil_div(right * digits, 1)}] / {digits}")
            if j == 8:
                assert left > Q("0.00508")
            else:
                assert right < Q("0.001162662")
                base = Q(1) - Q(4, 5040)
                base -= Q(2) / Q(".547") * Q(".268")
                base -= (4 - Q(2) / Q(".547")) * Q(".016")
                base -= 4 * Q(".00188")
                balance = base - 4 * right
                assert balance > Q(".001646")
                print(f"remaining lower coefficient >= {balance * digits // 1} / {digits}")


if __name__ == "__main__":
    main()

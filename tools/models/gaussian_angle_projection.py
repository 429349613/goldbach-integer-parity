"""Exact constants of the fourth- and fifth-degree Gaussian angular projections."""

from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations_with_replacement, product


def zero_modes(frequencies):
    return sum(sum(a*b for a, b in zip(signs, frequencies)) == 0
               for signs in product((-1, 1), repeat=len(frequencies)))


def moments(polynomial):
    return [sum(c*zero_modes(freqs)**r for c, freqs in polynomial) for r in range(1, 5)]


def buchstab_layers(u=5, cells=2000, scale=10**12):
    end = u*cells
    lo = [0]*cells + [cells*scale//(i+1) for i in range(cells, end+1)]
    hi = [0]*cells + [(cells*scale+i-1)//i for i in range(cells, end+1)]
    answer = []
    for _ in range(4):
        answer.append((F(lo[end], scale), F(hi[end], scale)))
        left, right = list(accumulate(lo)), list(accumulate(hi))
        lo = [0]*cells + [(left[i-cells-1] if i > cells else 0)//(i+1)
                          for i in range(cells, end+1)]
        hi = [0]*cells + [(right[i-cells]+i-1)//i for i in range(cells, end+1)]
    return answer


def main():
    h2, h4, h6, h8 = (1, 1), (1, 1, 2, 2), (1, 1, 1, 1), (1, 1, 1, 1, 2)
    assert list(map(zero_modes, (h2, h4, h6, h8))) == [2, 4, 6, 8]
    # I = (lambda_1 E_1 - E_2)/2 with E_j = lambda_j - elementary_symmetric_3.
    coeffs = Counter({(1, 1): F(1, 2), (1, 3): -F(1, 6), (1, 1, 1, 1): -F(1, 12),
                      (1, 1, 2): F(1, 4), (2,): -F(1, 2), (6,): F(1, 6),
                      (2, 2, 2): F(1, 12), (2, 4): -F(1, 4)})
    original = [(c, f) for f, c in coeffs.items()]
    quartic = [(F(5, 4), h2), (-F(1, 2), h4), (F(1, 12), h6)]
    quintic = [(F(2), h2), (-F(3, 2), h4), (F(2, 3), h6), (-F(1, 8), h8)]
    assert moments(original) == [1, 0, -12, -96]
    assert moments(quartic) == [1, 0, -4, 0]
    assert moments(quintic) == [1, 0, 0, 0]
    assert {zero_modes(a) for d in range(1, 5)
            for a in combinations_with_replacement(range(1, 7), d)} == {0, 2, 4, 6}
    _, _, (lo3, hi3), (lo4, hi4) = buchstab_layers()
    bounds = {"quartic": (F(1, 2)-F(5, 2)*hi3, F(1, 2)-F(5, 2)*lo3),
              "original": (F(1, 2)-F(15, 2)*hi3-30*hi4, F(1, 2)-F(15, 2)*lo3-30*lo4)}
    for name, (lo, hi) in bounds.items():
        print(f"{name}: [{lo}, {hi}]")


if __name__ == "__main__":
    main()

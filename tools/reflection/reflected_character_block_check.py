"""Check the original divisor block and the new character column on the same weights."""
from fractions import Fraction
from math import isqrt

import numpy as np

from reflected_divisor_block_check import distinct_factors, least_factors


def verify(n, q):
    least = least_factors(q)
    assert n < q < 2*n and least[q] == q
    order = q - 1
    factors = list(distinct_factors(order, least))
    generator = next(a for a in range(2, q)
                     if all(pow(a, order // r, q) != 1 for r in factors))
    logarithm = {}
    value = 1
    for j in range(order):
        logarithm[value] = j
        value = value * generator % q
    assert len(logarithm) == order

    middle = [p for p in range(n//3+1, (2*n-1)//3+1) if least[p] == p]
    pairs = {p for p in middle if least[n-p] == n-p}
    rows = [r for r in range(2, isqrt(n)+1) if least[r] == r and n % r]
    left = {r for r in rows if n**10 < r**50 <= n**11}
    right = {s for s in rows if n**11 < s**50 <= n**12}
    reserve = {p for p in middle if p not in pairs and
               all((n-p) % r for r in left | right)}
    assert pairs and reserve
    size, lost = len(middle), len(pairs)
    top_up = 1 + Fraction(lost, len(reserve))
    weights = {p: (0 if p in pairs else top_up if p in reserve else 1) for p in middle}
    assert sum(weights.values()) == size
    paths = 0
    for r in left:
        for s in right:
            hits = [p for p in middle if (n-p) % (r*s) == 0]
            assert sum(weights[p] for p in hits) == len(hits)
            paths += len(hits)
    assert paths > 0

    positions = [logarithm[p * pow(n-p, -1, q) % q] for p in middle]
    assert len(set(positions)) == size
    def column(masses):
        vector = np.zeros(order)
        vector[positions] = masses
        return np.fft.fft(vector) / np.sqrt(order*size)
    true = column(1)
    model = column([float(weights[p]) for p in middle])
    quadratic_signs = [1 if index % 2 == 0 else -1 for index in positions]
    quadratic_true = Fraction(sum(quadratic_signs), size)
    quadratic_model = sum(weights[p]*sign for p, sign in zip(middle, quadratic_signs)) / size
    scale = np.sqrt(size/order)
    assert abs(true[order//2] - scale*float(quadratic_true)) < 1e-10
    assert abs(model[order//2] - scale*float(quadratic_model)) < 1e-10
    delta_sq = sum((w-1)**2 for w in weights.values()) / size
    assert delta_sq >= Fraction(lost, size-lost)
    assert abs(float(delta_sq) - np.vdot(model-true, model-true).real) < 1e-10
    assert abs(np.vdot(true, true) - 1) < 1e-10
    assert abs(np.vdot(model, model) - (1 + float(delta_sq))) < 1e-10
    assert abs(np.dot(true, true) - lost/size) < 1e-10
    assert abs(np.dot(model, model)) < 1e-10
    print(f"N={n}, q={q}, P={size}, removed={lost}, reserve={len(reserve)}, "
          f"old paths={paths}, squared distance={delta_sq} ({float(delta_sq):.8f})")
    print(f"  quadratic character mean: {quadratic_true} -> {quadratic_model}")


if __name__ == "__main__":
    verify(60000, 65537)
    verify(1000000, 1000003)

"""Recover forced and possible primes from non-singleton progression occupancy bits."""

from dataclasses import dataclass
from random import Random

import numpy as np

from prime_partner_degrees import primes_to


@dataclass
class View:
    height: int
    stride: int
    occupied: np.ndarray


def cells(values, height, stride):
    padded = np.pad(values, (0, (-len(values)) % (height*stride)))
    return padded.reshape(-1, height, stride)


def make_view(primes, height, stride):
    occupied = cells(primes, height, stride).any(axis=1)
    return View(height, stride, occupied)


def expand(per_cell, height, size):
    return np.repeat(per_cell[:, None, :], height, axis=1).ravel()[:size]


def reconstruct(size, views):
    # Reconstruction sees only presence bits. Positions outside the domain are absent.
    possible = np.ones(size, dtype=bool)
    for view in views:
        possible &= expand(view.occupied, view.height, size)
    forced = np.zeros(size, dtype=bool)
    for view in views:
        counts = cells(possible, view.height, view.stride).sum(axis=1)
        single = view.occupied & (counts == 1)
        forced |= possible & expand(single, view.height, size)
    return forced, possible


def central_pairs(n, flags):
    low, high = n//3 + 1, (2*n-1)//3
    return np.count_nonzero(flags[low:high+1] & flags[n-high:n-low+1][::-1])


def audit(x, even_numbers, height, strides):
    assert height > 0 and strides and min(strides) > 0
    # Each central cell and each cell of a neighboring candidate fit in this guard region.
    assert 2*height*max(strides) < x//5
    primes = np.frombuffer(primes_to(2*x), dtype=np.bool_)
    views = [make_view(primes, height, d) for d in strides]
    forced, possible = reconstruct(len(primes), views)
    assert not np.any(forced & ~primes) and not np.any(primes & ~possible)
    central = slice(x//3, 4*x//3+1)
    print("X, H, strides, false positives, primes not forced:",
          x, height, strides, np.count_nonzero((possible & ~primes)[central]),
          np.count_nonzero((primes & ~forced)[central]))
    for n in even_numbers:
        assert x <= n <= 2*x and not n % 2
        lower, exact, upper = [central_pairs(n, flags) for flags in (forced, primes, possible)]
        assert lower <= exact <= upper
        print("N, lower, true ordered central count, upper:", n, lower, exact, upper)
    return np.array_equal(forced[central], possible[central])


if __name__ == "__main__":
    audit(100_000, (100_000, 159_842, 200_000), 4, (9, 25, 49))
    audit(1_000_000, (1_000_000, 1_048_576, 2_000_000), 8, (9, 25, 49, 121))

    # Illustrative finite sizes. The asymptotic theorem uses much smaller H/log D.
    rng = Random(7952)
    strides = tuple(rng.randrange(100, 201) for _ in range(64))
    assert audit(100_000, (100_000, 159_842, 200_000), 4, strides)

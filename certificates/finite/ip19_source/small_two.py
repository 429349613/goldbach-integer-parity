"""Finite obstruction below 3**8 for cap two, full ordinary rows and rough changes."""
from math import isqrt
from pathlib import Path
import runpy

# Doubled prices, read on the nonempty movable rows in increasing d order.
PRICES = {
    992: [2, 2, 2, 1, -1, -3, 0, 1, -3, 1, 1],
    1832: [2, 2, 2, 2, 2, -2, -2, 0, -2, 2, 0, 0, -2, 0, 2, -2, 0],
    2218: [2, 2, 2, 2, 2, -2, 1, -1, -2, 1, 1, 1, -3, 1, 1, -3, 1, 1, 0],
    2804: [2, 2, 2, 0, 2, -2, 2, 1, -2, 1, -1, 1, 0, -1, 0, -3, 1, 1, 1, -3],
    4058: [2, 2, 2, 2, 2, -2, 2, 2, -2, 0, 0, 0, -2, 0, 2, -2, 0, 0, 2, -2, 0, 0, -2, 0, 0],
    4208: [2, 2, 2, 2, 2, -2, 2, 2, -2, 0, 2, 0, -2, -2, 0, -2, 0, 2, 0, -2, 0, -2, -2, 0, 0],
    4478: [2, 2, 2, 0, 2, -2, 2, 2, -2, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, -2, 0, 0, -2, 2, 0, 0],
    5942: [2, 2, 2, 2, 0, -2, 0, 2, -2, 2, 2, 0, -2, -2, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, -2, 0, 0, 0],
    6152: [2, 2, 2, 2, 2, -2, 2, 2, -2, 2, 2, -2, -2, -2, 2, -2, 2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0, -2, 0, 2, -4],
    6172: [2, 2, 2, 2, 2, -2, 0, 2, -2, 2, 0, 2, -2, -2, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 2, -2, 0, 0, -2],
    6368: [2, 2, 2, 2, 2, -2, 2, 2, -2, 0, 0, 0, -2, -2, 0, -2, 0, 0, 0, -2, 0, -2, -2, 0, 0, -2, 0, 0, 2, 2, -2, 0],
}
# Class masses for N=2804, in lexicographic order of signatures.
HALF = [70, 4, 4, 2, 16, 0, 4, 0, 0, 4, 4, 0, 0, 0, 1, 4, 1, 0, 0, 0, 38, 0, 2, 0, 0, 0, 0, 0, 0, 26, 0, 16, 18, 12, 12, 4, 12, 2, 3, 4, 4, 4, 0, 4, 4]
INTEGER = [35, 2, 2, 1, 8, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 19, 0, 1, 0, 0, 0, 0, 0, 0, 13, 0, 8, 9, 6, 6, 2, 6, 2, 1, 2, 2, 2, 0, 2, 1]


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    base = runpy.run_path(str(Path(__file__).with_name("eighth.py")))
    factor = base["table"](3**8)
    seen = set()
    simple = 0
    for n in range(64, 3**8, 2):
        _, P, counts, _ = base["window"](n, factor)
        assert P > 0
        labels = sorted(set().union(*counts))
        D = isqrt(n)
        for z in (3*n//(4*D), 2*D//3, D, D//2):
            prices = {d: int(d <= z) if not factor[d] else -int(not factor[d//factor[d]])
                      for d in labels}
            if base["bound"](counts, prices, 1, 2)[0] < P:
                simple += 1
                break
        else:
            seen.add(n)
            prices = dict(zip(labels, PRICES[n], strict=True))
            upper, _ = base["bound"](counts, prices, 2, 2)
            assert upper < P
            if n == 2804:
                assert P == 22 and upper*2 == 43
                for values, den in ((HALF, 2), (INTEGER, 1)):
                    mass = dict(zip(sorted(counts), values, strict=True))
                    assert base["primal"](counts, P, mass, den, 2) == (upper if den == 2 else 21)
    assert simple == 3238 and seen == set(PRICES) and len(seen) == 11
    print("3249 finite centers, no zero for cap 2. N=2804 minima 1/2 real and 1 integer.")


if __name__ == "__main__":
    check()

"""Two bounded height readings on the IP-19 interval examples. Integers only."""
from fractions import Fraction
import json
from math import prod
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
INTERVALS = HERE.parent / "ip19_intervals"
base = runpy.run_path(str(INTERVALS / "check.py"))


def height(n, m, k):
    """Floor of k*log2(n/m) without any real arithmetic."""
    r = ((n**k)//(m**k)).bit_length() - 1
    assert 0 <= r < 2*k
    return r


def readings(points, n, D, primes):
    totals = [0, 0]
    resolutions = (2, (n-1).bit_length())
    for m in points:
        fs = base["factor"](m, primes)
        if len(fs) != 3:
            continue
        a, b, c = fs
        # No prime term. The only possible short pair divisor is a*b.
        assert a*c > D and b <= D
        t = 2 + (c <= D) - 2*(a*b <= D)
        assert t == (0 if c > D else 1 if a*b <= D else 3)
        for i, k in enumerate(resolutions):
            totals[i] += t*height(n, m, k)
    return tuple(totals)


def odd_divisors(rows, primes):
    """Split the old odd rows into single primes and pairs."""
    C, H = rows[:2]
    O = [(x-y)//2 for x, y in zip(C, H)]
    single = {p: O[p] for p in primes if O[p]}
    pairs = {d: O[d] for d in range(2, len(C)) if O[d] and d not in single}
    assert all(len(base["factor"](d, primes)) == 2 for d in pairs)
    S, V = sum(single.values()), sum(pairs.values())
    return single, pairs, O[1], S, V


def dual_floor(n, rows, primes, reading):
    singles, pairs, M, S, V = odd_divisors(rows, primes)
    j = M-S+V
    num = n**max(j, 0) * prod(p**(2*w) for p, w in singles.items())
    den = n**max(-j, 0) * prod(d**(2*w) for d, w in pairs.items())
    # num/den = 2^(2H). Compare powers exactly, including a negative exponent.
    a, b = num**64, den**64
    t = a.bit_length() - b.bit_length()
    if (a << max(0, -t)) < (b << max(t, 0)):
        t -= 1
    assert (b << max(t, 0)) <= (a << max(-t, 0))
    assert (a << max(-t-1, 0)) < (b << max(t+1, 0))
    I = S + V - 3*M
    lower = Fraction(t, 128) + Fraction(reading, 6) - Fraction(2*I, 3)
    assert lower > 0
    return lower / (Fraction((n-1).bit_length(), 2) + 2)


def extend(case):
    n = case["N"]
    ref, zero = case["reference"].copy(), case["zero"].copy()
    lines = (HERE / f"switches_{n}.txt").read_text(encoding="ascii").splitlines()
    for line in lines:
        x, y, *products = map(int, line.split())
        assert 0 < x < y and products and len(products) % 2 == 0
        for u, v in zip(products[::2], products[1::2], strict=True):
            assert u > 0 and v > 0 and u != v
            ref.extend((x*v, y*u))
            zero.extend((x*u, y*v))
    return ref, zero


def check(case, expected):
    n, D = case["N"], case["D"]
    assert n >= 1024 and D*D <= n < (D+1)**2
    primes = base["primes_to"](D)
    original, alternative, bound, size, enlarged = expected
    for big, (ref, zero) in enumerate(((case["reference"], case["zero"]), extend(case))):
        assert set(ref).isdisjoint(zero) and len(ref) == len(zero)
        # Recompute all six entries per divisor from the expanded integers.
        R, a, _, invariants = base["measure"](n, D, primes, ref)
        Z, b, _, other = base["measure"](n, D, primes, zero)
        assert R == Z and a[1] == 2*len(case["cycle"]) and b[1] == 0
        qr = readings(ref, n, D, primes)
        qz = readings(zero, n, D, primes)
        if big:
            assert qr == qz == enlarged and len(ref) == size
            I, E, G = invariants
            assert other == invariants == ((4, 18, 22) if size == 4768 else (2, 24, 26))
            assert 3*a[1] == G-I == E
            print(f"N={n} size={size} rows={6*D+2} heights={qr} P={a[1]} vs 0")
        else:
            assert (qr, qz) == (original, alternative)
            assert dual_floor(n, R, primes, qr[0]) == bound
            print(f"N={n} original Y2={qr[0]} dual lower={bound}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    inputs = json.loads((INTERVALS / "witnesses.json").read_text(encoding="utf-8"))
    expected = {
        223092870: ((785, 13990), (402, 7422), Fraction(977, 384), 4768, (23484, 423719)),
        455206966: ((1133, 20787), (606, 11367), Fraction(10741, 3168), 6819, (34643, 642181)),
    }
    assert [c["N"] for c in inputs] == list(expected)
    for item in inputs:
        check(item, expected[item["N"]])
    print("PASS: exact finite lower certificates and reoptimized Boolean witnesses.")

"""Boolean second moments on two fixed true-prime supports. No solver or floats."""
from math import gcd, isqrt
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
height = runpy.run_path(str(ROOT / "ip19_height/check.py"))
base = height["base"]


def read_blocks(n, D, primes):
    """Each line is one sign choice, on one or two ordered equal-sum quartets."""
    blocks = [{}, {}]
    for line in (HERE / f"second_{n}.txt").read_text(encoding="ascii").splitlines():
        layer, group, *values = line.split()
        assert layer in ("0", "1") and group in ("A", "B", "X")
        u, *ts = map(int, values)
        assert 1 < u <= D and len(ts) in (4, 8)
        fs = base["factor"](u, primes)
        assert len(fs) == 1+int(layer) and len(set(fs)) == len(fs) and fs[0]**5 > n
        left, right = [], []
        for i in range(0, len(ts), 4):
            a, b, c, d = ts[i:i+4]
            assert a+b == c+d and min(a, b, c, d) > D
            assert all(t < n and base["is_prime"](t, primes) for t in (a, b, c, d))
            left.extend((u*a, u*b))
            right.extend((u*c, u*d))
        blocks[int(layer)].setdefault(group, []).append((u, left, right))
    return blocks


def symmetric_sum(steps, target):
    """Return signs for an integer of the required parity in the covered interval."""
    radius = 0
    for w in steps:
        assert 0 < w <= radius+1
        radius += w
    assert abs(target) <= radius and (radius-target) % 2 == 0
    signs = []
    for w in reversed(steps):
        s = 1 if target >= 0 else -1
        signs.append(s)
        target -= s*w
        radius -= w
        assert abs(target) <= radius and (radius-target) % 2 == 0
    assert target == 0
    return signs[::-1]


def cover(groups, g, target):
    """Use two coprime short labels, then extra independent blocks."""
    assert set(groups) == {"A", "B", "X"}
    steps = {}
    for name, blocks in groups.items():
        steps[name] = []
        for u, left, right in blocks:
            assert sum(left) == sum(right)
            diff = sum(m*m for m in left)-sum(m*m for m in right)
            scale = g if name == "X" else g*u*u
            assert diff > 0 and diff % scale == 0
            steps[name].append(diff//scale)
    for name in ("A", "B"):
        assert len({b[0] for b in groups[name]}) == 1
        symmetric_sum(steps[name], sum(steps[name]))
    U, V = (groups[name][0][0]**2 for name in ("A", "B"))
    R, S = sum(steps["A"]), sum(steps["B"])
    assert gcd(U, V) == 1 and R >= V and S >= U
    total = U*R + V*S
    radius = total - 2*U*V
    for w in steps["X"]:
        assert 0 < w <= radius+1
        radius += w

    def realize(t):
        assert abs(t) <= radius and (t-radius) % 2 == 0
        extra = []
        for w in reversed(steps["X"]):
            s = 1 if t >= 0 else -1
            t -= s*w
            extra.append(s)
        assert abs(t) <= total-2*U*V and (t+total) % 2 == 0
        z = (t+total)//2
        lo = max(0, -((V*S-z)//U))
        hi = min(R, z//U)
        assert hi-lo+1 >= V
        x = lo + ((z-U*lo)*pow(U, -1, V) % V)
        y = (z-U*x)//V
        assert 0 <= x <= R and 0 <= y <= S and U*x+V*y == z
        signs = {"A": symmetric_sum(steps["A"], 2*x-R),
                 "B": symmetric_sum(steps["B"], 2*y-S), "X": extra[::-1]}
        got = sum((u*u if name != "X" else 1)*s*w
                  for name in groups for (u, _, _), s, w in
                  zip(groups[name], signs[name], steps[name], strict=True))
        return signs, got

    for t in (-radius, -radius+2, -(radius % 2), radius % 2, radius-2, radius, target):
        signs, got = realize(t)
        assert t == got
    print(f"  labels {isqrt(U)},{isqrt(V)} R={R} S={S} radius={radius} target={target}")
    return signs, radius


def moments(n, primes, ref, zero):
    """Recompute from the reflected primes and separate the two signs of mu."""
    gaps = [[0]*4 for _ in range(2)]
    for points, sign in ((ref, 1), (zero, -1)):
        for m in points:
            row = gaps[len(base["factor"](m, primes)) % 2]
            for j in range(4):
                row[j] += sign*(n-m)**j
    return gaps


def check(case):
    n, D = case["N"], case["D"]
    assert D == isqrt(n) and n >= 1024
    primes = base["primes_to"](D)
    g = 24 if n % 3 == 0 else 72
    ref, zero = height["extend"](case)
    for line in (ROOT / "ip19_moments" / f"first_{n}.txt").read_text().splitlines():
        u, a, b = map(int, line.split())
        ref.append(u*a)
        zero.append(u*b)
    old = moments(n, primes, ref, zero)
    print(f"N={n} g={g} original size={len(ref)}")
    targets = {
        223092870: ((-42905784033047376, 14), (219276225220092624, 71)),
        455206966: ((-213694769514609000, 17), (902162833038016344, 70)),
    }
    radii = []
    for layer, groups in enumerate(read_blocks(n, D, primes)):
        assert old[layer][:2] == [0, 0] and old[layer][2] % g == 0
        minimum = 1 + 16*abs(old[layer][2])//(n*n)
        assert (old[layer][2], minimum) == targets[n][layer]
        before = len(ref)
        signs, radius = cover(groups, g, -old[layer][2]//g)
        radii.append(radius)
        for name in groups:
            for (_, left, right), s in zip(groups[name], signs[name], strict=True):
                ref.extend(left if s == 1 else right)
                zero.extend(right if s == 1 else left)
        assert len(ref)-before == (148, 220)[layer] >= minimum
        print(f"  minimum per side={minimum} added={len(ref)-before}")

    expected = {
        223092870: (5205, [2109158766794868, 9461406848637330]),
        455206966: (7297, [3342199858357839, 12804427541204361]),
    }
    assert len(ref) == len(zero) and (len(ref), radii) == expected[n]
    assert set(ref).isdisjoint(zero)
    a, p, _, inv = base["measure"](n, D, primes, ref)
    b, q, _, alt = base["measure"](n, D, primes, zero)
    assert a == b and inv == alt
    assert height["readings"](ref, n, D, primes) == height["readings"](zero, n, D, primes)
    assert p[1] == 2*len(case["cycle"]) and q[1] == 0
    I, E, G = inv
    assert G - I == E == 3*p[1]
    new = moments(n, primes, ref, zero)
    assert all(row[:3] == [0, 0, 0] for row in new)
    assert all(row[3] != 0 for row in new)
    print(f"  final size={len(ref)} vs {len(zero)} P={p[1]} vs {q[1]} gaps={new}")
    return ref, zero


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    cases = json.loads((ROOT / "ip19_intervals/witnesses.json").read_text(encoding="utf-8"))
    assert [case["N"] for case in cases] == [223092870, 455206966]
    for case in cases:
        check(case)
    print("PASS: Boolean layers agree through degree two on these subsets.")

"""Full-window optima without a prescribed point cap. All arithmetic is exact."""
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import json
from math import ceil, isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
N1, N2 = 9699690, 9699722


def cut(triples, omit):
    """Compute A + B*(U-1) with no reverse K edge or incident G point."""
    K = [(a*b, c) for t, a, b, c in triples.values() if t == "K"]
    H = [a*b for t, a, b, c in triples.values() if t == "H"]
    G = {p for t, *fs in triples.values() if t == "G" for p in fs}
    F = set(H)-omit
    T = {c for u, c in K}-G-{c for u, c in K if u not in F}
    forward = [u for u, c in K if u in F and c not in T]
    outside = [u for u in H if u not in F]
    assert not any(c in T and u not in F for u, c in K)
    print(f"  |F|={len(F)}, |T|={len(T)}, A={len(forward)}, B={len(outside)}")
    return forward, outside


def bounds(n, triples):
    """For each optimum give the loss and a lower bound on the cap of w'."""
    all_edges, empty = cut(triples, set())
    active, pay = cut(triples, {2263, 2279, 2291} if n == N1 else {2291})
    M, A, B = len(all_edges), len(active), len(pay)
    assert not empty and (M, A, B) == ((2500, 2326, 9) if n == N1 else (460, 435, 1))
    if n == N2:
        assert n % 3 == 2
        for kind, a, b, c in triples.values():
            assert a*b*c % 3 == 1 and a*b % 3 == c % 3
            assert sum(p % 3 == 2 for p in (a, b, c)) % 2 == 0
        assert Counter(u % 3 for u in active) == {1: 203, 2: 232}
        assert Counter(u % 3 for u in pay) == {2: 1}
    out = {"real": (Fraction(M, 3), 1+Fraction(M-A, B))}
    for label, loss in (("integer", M//3), ("paired", 2*(M//6))):
        alpha = ceil(Fraction(3*loss-A, B))
        if n == N2:
            # K_1 <= 203, K_2 <= 232 + alpha, and the G rows force K_2 even.
            alpha = max(alpha, 2*ceil(Fraction(3*loss-203, 2))-232)
        out[label] = loss, 1+alpha
    return out


def decode(case, positions):
    """One-based ranks in the sorted full list of reflected triples."""
    def changes(key):
        pairs = case[key]
        assert [i for i, z in pairs] == sorted({i for i, z in pairs})
        assert all(type(i) is int and 1 <= i <= len(positions) and type(z) is int and z
                   for i, z in pairs)
        return {positions[i-1]: z for i, z in pairs}

    # Alternating lengths to skip and to take, omitting the unused suffix.
    runs = case["positive_runs"]
    assert all(type(x) is int and x >= 0 for x in runs)
    ends = list(accumulate(runs))
    assert ends[-1] <= len(positions) and all(x > 0 for x in runs[1:])
    base = {m: 1 for a, b in zip(ends[::2], ends[1::2], strict=True) for m in positions[a:b]}
    neg = changes("negative")
    assert all(z < 0 for z in neg.values()) and base.keys().isdisjoint(neg)
    base.update(neg)
    yield "integer", 1, base.copy()
    for label, scale in (("paired", 1), ("real", case["denominator"])):
        assert type(scale) is int and scale > 0
        weights = Counter({m: scale*z for m, z in base.items()})
        weights.update(changes(label+"_delta"))
        yield label, scale, {m: z for m, z in weights.items() if z}


def add_primes(n, prime, signs, budget, scale, label):
    """Use full reflection pairs first, with a midpoint only for odd loss at N2."""
    assert type(budget) is int and 0 < budget
    if label == "integer" and prime[n//2] and budget % 2:
        signs[n//2] = 1
        budget -= 1
    for m in range(n//4+1, n//2):
        if not budget:
            break
        if prime[m] and prime[n-m]:
            if budget == 1:
                assert label == "integer" and n == N1
                signs[m] = 1
                budget = 0
            else:
                z = min(scale, budget//2)
                signs[m] = signs[n-m] = z
                budget -= 2*z
    assert not budget


def check(prime, odd_layer):
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    cases = json.loads((HERE / "unbounded.json").read_text(encoding="utf-8"))
    assert [c["n"] for c in cases] == [N1, N2]
    for case in cases:
        n = case["n"]
        D = isqrt(n)
        total, triples = odd_layer(n, prime)
        assert (total, len(triples)) == ((118980, 31815) if n == N1 else (27081, 7277))
        print(f"N={n}, prime positions={total}")
        targets = bounds(n, triples)
        rows = {}
        for label, scale, signs in decode(case, sorted(triples)):
            loss, cap = targets[label]
            add_primes(n, prime, signs, -sum(signs.values()), scale, label)
            # h = signs/scale, w' = 1-h on every point, unlisted h = 0.
            assert max(signs.values()) <= scale and 1-Fraction(min(signs.values()), scale) == cap
            C, H = [0]*(D+1), [0]*(D+1)
            mass = Counter()
            for m, z in signs.items():
                assert n < 4*m < 3*n and prime[n-m]
                if prime[m]:
                    assert z > 0 and m**5 > n
                    if label != "integer":
                        assert m != n//2 and signs.get(n-m) == z
                    kind, mu = "P", -1
                else:
                    kind, a, b, c = triples[m]
                    assert a*b*c == m and a**5 > n and a < b < c
                    assert prime[a] and prime[b] and prime[c]
                    mu = (-1)**3
                mass[kind] += z
                if m not in rows:
                    rows[m] = [d for d in range(1, D+1) if m % d == 0]
                for d in rows[m]:
                    C[d] += z
                    H[d] += mu*z
            assert not any(C) and not any(H)
            assert [mass[k] for k in "PKHG"] == [scale*loss*j for j in (1, 3, -3, -1)]
            if label == "integer":
                assert (signs.get(n//2) == 1) == (n == N2)
                assert sum(prime[m] and n-m not in signs for m in signs) == (n == N1)
            print(f"  {label}: loss={loss}, minimum={total-loss}, least cap={cap}")
    print("PASS: two finite windows, real and integer optima with their least caps.")


if __name__ == "__main__":
    base = runpy.run_path(str(HERE / "check.py"))
    check(base["sieve"](N2), base["odd_layer"])

"""Finite Boolean replacements of the prime source with all original PP sites removed."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
import json
from math import ceil, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 16622


def sieve(n):
    prime = bytearray([1])*(n+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes(1+(n-p*p)//p)
    return prime


def factors(m):
    fs = []
    for p in range(2, isqrt(m)+1):
        while m % p == 0:
            fs.append(p)
            m //= p
    if m > 1:
        fs.append(m)
    return fs


def candidates(n, mode, cut, prime, fs, divisors):
    # Keys are sources s. Their short labels are the divisors of m=n-s.
    assert 64 <= n <= LIMIT and n % 2 == 0 and prime[n//2]
    assert mode in ("any", "low", "sf", "two")
    pp, old, new = set(), {}, {}
    for s in range(n//4+1, (3*n-1)//4+1):
        m = n-s
        if prime[m]:
            if prime[s]:
                pp.add(s)
            continue
        sig = divisors[m][:bisect_right(divisors[m], isqrt(n))]
        assert sig
        if prime[s]:
            old[s] = sig
            continue
        a = fs[s]
        if (a[0] < cut if cut else a[0]**5 <= n):
            continue
        if mode != "any" and len(a) > 3:
            continue
        if mode in ("sf", "two") and len(set(a)) != len(a):
            continue
        if mode == "two" and len(a) != 2:
            continue
        assert s != m  # n/2 is prime in this family.
        new[s] = sig
    labels = sorted(set().union(*old.values()))
    allowed = set(labels)
    # A label absent on all original sites has prescribed count zero.
    new = {s: k for s, k in new.items() if all(d in allowed for d in k)}
    assert n//2 in pp and {n-s for s in pp} == pp
    return pp, old, new, labels


def dual(n, pool, certificate, lower=False, conflict=True):
    """Upper bound on net gain, or lower bound on cost conditional on full removal."""
    pp, old, new, labels = pool
    den, coeffs = certificate
    assert type(den) is int and den > 0 and all(type(v) is int for v in coeffs)
    lam = coeffs[0] if lower else 0
    prices = dict(zip(labels, coeffs[1:] if lower else coeffs, strict=True))
    fees = {sig: sum(prices[d] for d in sig) for sig in set(old.values()) | set(new.values())}
    reward = Counter()
    for s, sig in new.items():
        orbit = min(s, n-s) if conflict else s
        v = lam+fees[sig]-den if lower else den-fees[sig]
        reward[orbit] = max(reward[orbit], v)
    if lower:
        cost = lam*len(pp)-sum(reward.values())
        return Q(cost-sum(max(0, -lam-fees[k]) for k in old.values()), den)
    return Q(sum(reward.values())+sum(max(0, fees[k]-den) for k in old.values()), den)


def replay(case, pool, fs):
    pp, old, new, _ = pool
    n, conflict = case["n"], case["conflict"]
    removed, added = case["removed"], case["added"]
    assert removed == sorted(set(removed)) and set(removed) <= old.keys()
    assert added == sorted(set(added)) and set(added) <= new.keys()
    original = pp | set(old)
    changed = (set(old)-set(removed)) | set(added)
    assert len(original) == len(changed) and changed.isdisjoint(pp)
    assert len(original-changed) == len(added) == len(pp)+len(removed)
    # Independent reading of every raw ordinary row, including d=1.
    for d in range(1, isqrt(n)+1):
        assert sum((n-s) % d == 0 for s in original) == sum((n-s) % d == 0 for s in changed)
    pairs = sum(s < n-s and n-s in changed for s in changed)
    assert n//2 not in changed and (not pairs) == conflict
    bound = dual(n, pool, case["lower"], lower=True, conflict=conflict)
    assert ceil(bound) == len(added)
    kinds = dict(sorted(Counter(len(fs[s]) for s in added).items()))
    least = min(fs[s][0] for s in added)
    print(f"N={n} PP={len(pp)} mode={case['mode']} min factor={least} "
          f"conflicts={pairs} cost>={bound} optimum={len(added)} factors={kinds}")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    data = json.loads((HERE / "source.json").read_text(encoding="utf-8"))
    prime = sieve(9699690)
    fs = [()] + [factors(s) for s in range(1, LIMIT+1)]
    assert all(prod(fs[s]) == s and (len(fs[s]) == 1) == bool(prime[s])
               for s in range(1, LIMIT+1))
    divisors = [tuple(d for d in range(2, isqrt(LIMIT)+1) if m % d == 0)
                for m in range(LIMIT+1)]
    def build(n, mode="any", cut=0):
        return candidates(n, mode, cut, prime, fs, divisors)

    # For 64 <= 2q < 3**8, allow every rough composite with no layer cap.
    blocked = {n: (den, values) for n, den, values in data["family"]}
    assert len(blocked) == len(data["family"]) == 444
    simple, unresolved = 0, []
    for q in range(32, (3**8+1)//2):
        if not prime[q]:
            continue
        n = 2*q
        pool = build(n)
        pp, _, new, _ = pool
        if len({min(s, n-s) for s in new}) < len(pp):
            simple += 1
        elif n in blocked:
            assert dual(n, pool, blocked.pop(n)) < len(pp)
        else:
            unresolved.append(n)
    assert simple == 5 and not blocked and unresolved == [194, 2978]
    proved = set()
    for case in data["cases"]:
        n, mode, cut = case["n"], case["mode"], case["cut"]
        replay(case, build(n, mode, cut), fs)
        if case["conflict"] and not cut and mode == "low":
            proved.add(n)
    assert set(unresolved) <= proved
    print("451 centers 2q tested. Full removal with rough composite additions iff N=194 or 2978.")
    for case in data["excluded"]:
        n, mode, cut = case["n"], case["mode"], case["cut"]
        pool = build(n, mode, cut)
        top = dual(n, pool, case["upper"])
        assert top < len(pool[0])
        print(f"N={n} mode={mode} cut={cut} gain<={top} PP={len(pool[0])}")

    # Every composite addition consumes at least one prime label.
    # Sum all short prime rows without any restriction on new factor sizes.
    base = [p for p in range(2, 20) if prime[p]]
    for i in range(4, len(base)+1):
        n = prod(base[:i])
        lo, hi = n//4+1, (3*n-1)//4
        P = sum(prime[s] and prime[n-s] for s in range(lo, hi+1))
        old = sum(prime[lo:hi+1])-P
        hits = sum(sum(prime[lo+(n-lo)%p:hi+1:p]) for p in range(2, isqrt(n)+1) if prime[p])
        assert hits-old < P
        print(f"N={n} PP={P} any composite gain<={hits-old}")
    print("PASS: finite source replacements and bounds only.")


if __name__ == "__main__":
    check()

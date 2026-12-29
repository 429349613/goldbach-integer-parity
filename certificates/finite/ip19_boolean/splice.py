"""Three finite nested stages, using the previous central Boolean witnesses.
This does not verify asymptotic sparsity, rough additions or a diagonal limit.
"""
from collections import Counter
from math import isqrt, lcm
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
STAGES = ((194, 14), (4058, 67), (390394, 683))
QMAX = 6


def central_edits(n, D):
    if n == 194:
        data = json.loads((HERE / "source.json").read_text(encoding="utf-8"))
        case, = (c for c in data["cases"] if c["n"] == n and c["conflict"])
        return set(case["removed"]), set(case["added"])
    data = json.loads((HERE / "odd.json").read_text(encoding="utf-8"))
    case, = (c for c in data if (c["n"], c["D"]) == (n, D))
    decode = runpy.run_path(str(HERE / "odd.py"))["unpack"]
    return decode(case["removed"]), decode(case["added"])


def pairs(bits, n):
    return sum(bits[s] and bits[n-s] for s in range(1, n))


def divisors(m, D):
    for u in range(1, min(D, isqrt(m))+1):
        v, r = divmod(m, u)
        if not r:
            yield u
            if u < v <= D:
                yield v


def prefix(events, D):
    """Sum all maxima over q,c,d. Input sorted by increasing positive coordinate."""
    sums, peak = Counter(), Counter()
    for m, x in events:
        for d in divisors(m, D):
            for q in range(1, QMAX+1):
                key = q, m % q, d
                sums[key] += x
                peak[key] = max(peak[key], abs(sums[key]))
    return sum(peak.values())


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime = runpy.run_path(str(HERE / "source.py"))["sieve"](STAGES[-1][0])
    bits = bytearray([0])
    saved = []
    W = 1
    for j, (n, D) in enumerate(STAGES, 1):
        assert prime[n//2] and D**1000 <= n**507 < (D+1)**1000
        W = lcm(W, j)
        previous, H = len(bits)-1, n//n.bit_length()
        assert previous < H and 4*H < n
        bits.extend(prime[previous+1:n+1])
        center = range(n//4+1, (3*n-1)//4+1)
        pp = {s for s in center if prime[s] and prime[n-s]}
        remove, add = central_edits(n, D)
        assert all(s in center and prime[s] and not prime[n-s] for s in remove)
        assert all(s in center and not prime[s] and not prime[n-s] for s in add)
        assert len(add) == len(remove)+len(pp)
        for s in pp | remove:
            bits[s] = 0
        for s in add:
            bits[s] = 1
        assert not any(bits[s] for s in pp)

        # Both wings are handled together. Freeze the entire lower interval.
        wings = {s for s in range(H+1, n-H) if s not in center and prime[s] and prime[n-s]}
        assert wings and {n-s for s in wings} == wings
        # Counterfactuals: retain the original wings and/or the high tail.
        conflicts = [s for s in range(1, H+1) if bits[s] and prime[n-s]]
        old_added = [s for s in conflicts if not prime[s]]
        assert pairs(bits, n) == 2*len(conflicts)+len(wings)
        for s in wings:
            bits[s] = 0
        assert pairs(bits, n) == 2*len(conflicts)
        assert len(old_added) == (0, 2, 12)[j-1]
        bits[n-H:n+1] = bytes(H+1)
        assert not any(bits[n-H:]) and bits[previous+1:H+1] == prime[previous+1:H+1]
        assert all(bits[:k+1] == snapshot for k, snapshot in saved)
        assert len(bits) == n+1 and pairs(bits, n) == 0
        saved.append((n, bytes(bits)))

        # Re-read the actual signed difference, including every earlier edit.
        events = [(s, bits[s]-prime[s]) for s in range(1, n) if bits[s] != prime[s]]
        reflected = [(n-s, x) for s, x in reversed(events)]
        middle = [(m, x) for m, x in reflected if H < m < n-H]
        exact = Counter()
        for m, x in middle:
            if m in center:
                for d in range(1, D+1):
                    if m % d == 0:
                        exact[m % W, d] += x
        assert not any(exact.values())
        assert len(middle) == 2*len(add)+len(wings)
        assert len(events) == len(middle)+sum(prime[n-H:n])+sum(s <= previous for s, _ in events)
        E, I, F = prefix(reflected, D), prefix(middle, D), prefix(events, 1)
        tail = sum(H//d for d in range(1, H+1))
        assert E <= I+QMAX*(tail+previous*D)
        assert F <= 2*I+QMAX*(H+previous)
        assert (pairs(prime, n), len(pp), len(wings), len(events), len(conflicts), E, I, F) == (
            (13, 3, 6, 23, 2, 178, 114, 88),
            (87, 31, 38, 214, 5, 1805, 858, 698),
            (3623, 1707, 1438, 9452, 246, 67792, 21564, 20490))[j-1]
        print(f"N={n} H={H} W={W} D={D} true={pairs(prime,n)} central={len(pp)} "
              f"wing={len(wings)} edits={len(events)} retained-tail conflicts={len(conflicts)} "
              f"from old additions={len(old_added)} E={E} middle={I} source={F}")
    # Future choices above the final cutoff cannot affect any of these sums.
    for n, _ in saved:
        assert pairs(bits, n) == 0
    print("PASS: three finite splices, all positive endpoints, prefix tests through q=6.")


if __name__ == "__main__":
    check()

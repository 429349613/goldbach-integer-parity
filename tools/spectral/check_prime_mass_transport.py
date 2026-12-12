"""Exact finite transport checks for central primes and a single outer shell.

The central bin width is a toy value. Outer primes have unit mass. All
identities below are finite and do not estimate an infinite spectral norm.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd

from check_reflected_prime_shifts import primes_up_to


def couple(left, right):
    """Match ordered masses after scaling each side to the smaller total."""
    total_left = sum(mass for _, mass in left)
    total_right = sum(mass for _, mass in right)
    target = min(total_left, total_right)
    left_mass = [F(mass * target, total_left) for _, mass in left]
    right_mass = [F(mass * target, total_right) for _, mass in right]
    i = j = 0
    edges = []
    while i < len(left) and j < len(right):
        amount = min(left_mass[i], right_mass[j])
        assert amount > 0
        edges.append((left[i][0], right[j][0], amount))
        left_mass[i] -= amount
        right_mass[j] -= amount
        if not left_mass[i]:
            i += 1
        if not right_mass[j]:
            j += 1
    assert i == len(left) and j == len(right)
    assert len(edges) <= len(left) + len(right) - 1
    return edges


def central_transport(n, h, primes):
    lo, hi = (3*n + 7)//8, 5*n//8
    center = n + 3*h
    central = sorted(p for p in primes if lo <= p <= hi and gcd(n, p) == 1)
    by_left, by_right = defaultdict(list), defaultdict(list)
    for p in central:
        by_left[p//h].append((p, p.bit_length()))
    for q in reversed(central):
        by_right[(center-q)//h].append((q, q.bit_length()))

    # Use full integer bins [ih,(i+1)h) lying in both central windows.
    first = (max(lo, center-hi) + h-1)//h
    stop = (min(hi, center-lo) + 1)//h
    left_used, right_used = Counter(), Counter()
    left_degree, right_degree = Counter(), Counter()
    full_mass = [0, 0]
    selected_mass = [0, 0]
    edges = []
    good = 0
    for i in range(first, stop):
        left, right = by_left[i], by_right[i]
        totals = [sum(m for _, m in side) for side in (left, right)]
        for side, mass in enumerate(totals):
            full_mass[side] += mass
        if not all(h <= 3*m and m <= 4*h for m in totals):
            continue
        good += 1
        for side, mass in enumerate(totals):
            selected_mass[side] += mass
        local = couple(left, right)
        target = min(totals)
        for p, q, c in local:
            assert 2*h < p+q-n < 4*h and (p+q-n) % 2 == 0
            left_used[p] += c
            right_used[q] += c
            left_degree[p] += 1
            right_degree[q] += 1
        for side, total, used in zip((left, right), totals, (left_used, right_used)):
            for p, mass in side:
                assert used[p] == F(target*mass, total)
        edges.extend(local)

    ordinary = sum(p.bit_length() for p in central)
    matched = sum(c for _, _, c in edges)
    shifts = [p+q-n for p,q,_ in edges]
    print(f"N={n}, h={h}, central primes={len(central)}, mass per copy={ordinary}")
    print(f"  full bins={stop-first}, good bins={good}, transported={matched}")
    for i, (side, used) in enumerate((("left", left_used), ("right", right_used))):
        remainder = sum(p.bit_length()-used[p] for p in central)
        assert all(0 <= used[p] <= p.bit_length() for p in central)
        assert sum(used.values()) == matched and ordinary-matched == remainder
        print(f"  {side} unused={remainder} (boundary={ordinary-full_mass[i]}, "
              f"rejected={full_mass[i]-selected_mass[i]}, scaling={selected_mass[i]-matched})")
    print(f"  edges={len(edges)}, max degrees L/R={max(left_degree.values())}/"
          f"{max(right_degree.values())}, combined incidence degree="
          f"{max(left_degree[p]+right_degree[p] for p in central)}, "
          f"s min/max={min(shifts)}/{max(shifts)}")
    return edges, left_used, right_used


def shell_check(n, edges, left_used, right_used, primes, shell=32, width=4):
    """Pair each positive ray with its specified negative ray in common shells."""
    def ray(r, block):
        return [j*n+r for j in range(block, min(block+width,2*shell))
                if j*n+r in primes]

    # K and f are specific rational test data; bit_length is already in c.
    def row(p):
        return sum((j*n+p in primes) - (j*n+n-p in primes)
                   for j in range(shell,2*shell))

    labels = set(left_used) | set(right_used)
    K = {p: row(p) for p in labels}
    f = {p: F((2*p-n)**2, n*n) for p in labels}
    D = S = correction = F(0)
    pos = neg = paired = free_pos = free_neg = 0
    for p, q, c in edges:
        signed = reconstructed = 0
        for a,b in ((p,n-q), (q,n-p)):
            for block in range(shell,2*shell,width):
                plus, minus = ray(a,block), ray(b,block)
                size = min(len(plus),len(minus))
                # Unit masses: greedy edges match equal ranks in this bin.
                unmatched_plus, unmatched_minus = plus[size:], minus[size:]
                assert not unmatched_plus or not unmatched_minus
                for cutoff in set(plus + minus):
                    pos_prefix = bisect_right(plus, cutoff)
                    neg_prefix = bisect_right(minus, cutoff)
                    matched_prefix = sum((x <= cutoff) - (y <= cutoff)
                                         for x, y in zip(plus, minus))
                    assert matched_prefix == min(pos_prefix, size) - min(neg_prefix, size)
                    assert abs(matched_prefix) <= abs(pos_prefix - neg_prefix)
                signed += len(plus)-len(minus)
                reconstructed += len(unmatched_plus)-len(unmatched_minus)
                assert sum(plus)-sum(minus) == (
                    sum(x-y for x,y in zip(plus,minus))
                    + sum(unmatched_plus)-sum(unmatched_minus))
                pos += len(plus)
                neg += len(minus)
                paired += size
                free_pos += len(unmatched_plus)
                free_neg += len(unmatched_minus)
        assert signed == reconstructed == K[p]+K[q]
        D += c*(K[p]*f[p]+K[q]*f[q])/2
        S += c*(K[p]+K[q])*(f[p]+f[q])/4
        correction -= c*(K[p]-K[q])*(f[p]-f[q])/4
    assert D == sum((left_used[p]+right_used[p])*K[p]*f[p] for p in labels)/2
    assert S-D == correction
    assert pos == paired+free_pos and neg == paired+free_neg
    print(f"  shell=[{shell},{2*shell}), U={width}, prime occurrences by edge and ray: "
          f"+{pos} -{neg}, pairs={paired}, unmatched +{free_pos} -{free_neg}")
    print(f"  D={D}\n  S={S}\n  S-D=negative mixed difference={correction}")


if __name__ == "__main__":
    shell = 32
    for n in (30026, 30030):
        primes = set(primes_up_to(2*shell*n))
        transport = central_transport(n, 48, primes)
        shell_check(n, *transport, primes, shell=shell)

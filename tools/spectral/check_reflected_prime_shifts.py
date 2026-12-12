"""Cross-check ordered central prime pairs in auxiliary prime residue classes."""

from collections import Counter
from math import gcd, isqrt


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [n for n, flag in enumerate(sieve) if flag]


def check(n):
    primes = primes_up_to(5 * n // 8)
    central = [p for p in primes if 8 * p >= 3 * n and gcd(p, n) == 1]
    moduli = [d for d in primes if n < d * d <= 4 * n and n % d]
    pairs_by_shift = Counter(p + q - n for p in central for q in central)
    exact = pairs_by_shift[0]
    total_weight = 0
    nonzero_edges = 0
    used_shifts = set()
    for d in moduli:
        residues = Counter(p % d for p in central)
        via_residues = sum(count * residues[(n - b) % d] for b, count in residues.items())
        shifts = {h for h in pairs_by_shift if h and h % d == 0}
        assert shifts.isdisjoint(used_shifts)
        assert all((h // d) % 2 == 0 for h in shifts)
        used_shifts.update(shifts)
        via_shifts = sum(pairs_by_shift[h] for h in shifts)
        assert via_residues == exact + via_shifts
        total_weight += d * via_shifts
        nonzero_edges += via_shifts
    print(f"N={n} P={len(central)} moduli={len(moduli)} exact={exact} "
          f"shifted={nonzero_edges} weighted={total_weight} reference={len(moduli) * len(central)**2}")


if __name__ == "__main__":
    for n in (30026, 30030):
        check(n)

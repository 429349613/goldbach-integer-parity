"""Check finite unit-weight F(t)=sum_p (-t)^Omega(N-p), using exact fractions.

Here p is prime and N/3 <= p <= 2N/3. The control deletes precisely those
records for which N-p is also prime, without rescaling the remaining counts.
"""

from collections import Counter
from fractions import Fraction
from math import isqrt

from check_reflected_prime_shifts import primes_up_to


def factor_profile(m):
    """Return the least prime factor and the number of factors with multiplicity."""
    rest, least, omega = m, m, 0
    divisor = 2
    while divisor <= isqrt(rest):
        while rest % divisor == 0:
            least = min(least, divisor)
            omega += 1
            rest //= divisor
        divisor = 3 if divisor == 2 else divisor+2
    if rest > 1:
        least = min(least, rest)
        omega += 1
    return least, omega


def check_window(n):
    primes = set(primes_up_to(2*n//3))
    records = []
    for p in sorted(primes):
        if 3*p >= n:
            m = n-p
            least, omega = factor_profile(m)
            assert (omega == 1) == (m in primes)
            records.append((omega, least**5 > n, m in primes))

    t = Fraction(1,12)
    coarse_t = Fraction(3,5)
    results = []
    for remove_prime in (False, True):
        all_layers = [k for k,_,prime in records if not (remove_prime and prime)]
        rough = [k for k,keep,prime in records if keep and not (remove_prime and prime)]
        c, a = Counter(rough), Counter(all_layers)
        assert all(1 <= k <= 4 for k in rough)
        f_rough = sum((-coarse_t)**k for k in rough)
        parity = sum((-1)**k for k in rough)
        lhs = 625*f_rough-135*parity
        rhs = 90*c[2]-240*c[1]-54*c[4]
        assert lhs == rhs

        f_all = sum((-t)**k for k in all_layers)
        second = -t*a[1]+t**2*a[2]
        third = second-t**3*a[3]
        tail3, tail4 = f_all-second, f_all-third
        assert tail3 == sum(count*(-t)**k for k,count in a.items() if k >= 3)
        assert tail4 == sum(count*(-t)**k for k,count in a.items() if k >= 4)
        assert abs(tail3) <= t**3*sum(count for k,count in a.items() if k >= 3)
        assert abs(tail4) <= t**4*sum(count for k,count in a.items() if k >= 4)
        result = (c, a, lhs, f_rough, parity, f_all, tail3, tail4)
        results.append(result)
        label = "prime partners deleted" if remove_prime else "actual"
        print(f"  {label}: rough C1..C4={tuple(c[k] for k in range(1,5))}, "
              f"625F(3/5)-135F(1)={lhs}")
        print(f"    all records={len(all_layers)}, F(1/12)={f_all}, "
              f"Omega>=3 signed tail={tail3}, Omega>=4 signed tail={tail4}")

    actual, control = results
    c, a, lhs, f_rough, parity, f_all, tail3, tail4 = actual
    pc, pa, plhs, pf_rough, pparity, pf_all, ptail3, ptail4 = control
    pairs = sum(prime for _,_,prime in records)
    assert pairs == c[1] == a[1] and pc[1] == pa[1] == 0
    assert c-pc == a-pa == Counter({1:pairs})
    assert pc-c == pa-a == Counter()
    assert f_rough-pf_rough == -coarse_t*pairs and parity-pparity == -pairs
    assert lhs-plhs == -240*pairs and f_all-pf_all == -t*pairs
    assert (tail3,tail4) == (ptail3,ptail4)
    print(f"  removed ordered prime partners={pairs}; verified changes "
          f"actual-control: rough combination={lhs-plhs}, F(1/12)={f_all-pf_all}")


if __name__ == "__main__":
    for n in (30026, 30030, 262144):
        print(f"N={n}")
        check_window(n)

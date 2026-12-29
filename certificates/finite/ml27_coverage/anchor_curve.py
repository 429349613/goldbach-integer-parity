"""All budgets for the layer n = p * 3**j * t, not for the full miss density."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod

N, B = 274, 3
MAX = 41
BASE = Q(3, 2)


def sieve(limit):
    prime = bytearray(b"\x01")*(limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d] = bytes((limit-d*d)//d+1)
    return prime


def local(c, free):
    # Normalized residual coefficients for 0, 1, 2 or >=3 dedicated generators.
    # c counts common generators with at least two factors of 3, capped at 2.
    s = len(free)
    F = prod(Q(r-1, r) for r in free)
    if c == 0:
        one = Q(1, 2)*prod(Q(3*(r-1), 3*r-1) for r in free)
        two = {0: Q(1, 6), 1: Q(1, 30)}.get(s, Q(0))
    else:
        one = (Q(3, 8) if c == 1 else Q(1, 3))*F
        two = Q(0)
    return BASE, one, two, Q(0)


def optimize(P, free):
    # Enumerate common counts and solve an independent integer allocation
    # for each label, without assuming any initial ordering of purchases.
    rows = [[] for _ in range(MAX+1)]
    product = prod(P)
    for c in range(3):
        for s in range(MAX+1-c):
            bounds = local(c, free[:s])
            den = lcm(*(w.denominator for w in bounds))
            weights = [int(w*den) for w in bounds]
            cap = MAX-c-s
            dp = [(0, ())]*(cap+1)
            for p in P:
                vals = [w*(product//p) for w in weights]
                dp = [min((dp[k-m][0]+vals[m], dp[k-m][1]+(m,))
                          for m in range(min(k, 3)+1)) for k in range(cap+1)]
            for k, (loss, plan) in enumerate(dp):
                rows[k+c+s].append((Q(loss, den*product), c, s, plan))
    return [min(row) for row in rows]


def replay(prime, P, free, sample, K, row):
    loss, c, s, plan = row
    assert c in (0, 1) and s <= 2 and max(plan) <= 2
    common = ({9} if c else set()) | {B*r for r in free[:s]}
    added = common.copy()
    for p, m in zip(P, plan):
        if m:
            added.add(2*p)
        if m == 2:
            if not c and s:
                # The odd 3p is essential here. 6p would consume the extra 2.
                assert (s, p) == (1, 5) and not prime[N-3*p]
            added.add(3*p if 3*p >= N or not prime[N-3*p] else 6*p)
    assert len(added) == K
    assert all(not prime[g] and (g >= N or (not prime[N-g] and N-g not in added)) for g in added)
    assert sum(local(c, free[:s])[m]/p for p, m in zip(P, plan)) == loss
    # Direct multiplicative closure with all free primes. Each member may repeat.
    limit = len(prime)-1
    ok = bytearray(limit+1)
    ok[1] = 1
    for g in [*free, *added]:
        for t in range(1, limit//g+1):
            if ok[t]:
                ok[g*t] = 1
    for i, n, j, t in sample:
        m = plan[i]
        if m == 0:
            expected = False
        elif c:
            expected = (m == 2 or j % 2 == 0 or any(t % r == 0 for r in free[:s]))
        elif not s:
            expected = (j < m)
        else:
            assert s == 1
            x = (t & -t).bit_length()-1
            expected = (j <= x+2*(m-1))
        assert bool(ok[2*n]) == expected
    return added


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    limit = 20000
    prime = sieve(limit)
    D = {p for p in range(2, N) if prime[p] and prime[N-p]}
    P = sorted(D-{B})
    assert B in D and len(P) == 20 and N//2 % 2 == 1
    assert P[:4] == [5, 11, 17, 23] and P[-1] == 271
    free = [p for p in range(2, limit+1) if prime[p] and p not in D]
    assert free[:2] == [2, 7] and len(free) >= MAX
    assert not prime[N-9] and not prime[N-27]
    assert prime[N-33] and prime[N-51] and not prime[N-15]
    wheel = prod(D)
    scale = prod(Q(p-1, p) for p in D)
    H = sum(Q(1, p) for p in P)
    sample = []
    for i, p in enumerate(P):
        for u in range(1, limit//(2*p)+1):
            j, t = 0, u
            while t % B == 0:
                j += 1
                t //= B
            if gcd(t, wheel) == 1:
                sample.append((i, p*u, j, t))
    rows = optimize(P, free)
    for K, row in enumerate(rows):
        added = replay(prime, P, free, sample, K, row)
        loss, c, s, plan = row
        if 16 <= K <= 26:
            assert (c, s) == (1, 1)
            assert plan == (2,)*4+(1,)*(K-10)+(0,)*(26-K)
            assert loss == Q(3, 16)*sum(Q(1, p) for p in P[4:K-6])+BASE*sum(Q(1, p) for p in P[K-6:])
        if K == 20:
            assert added == {6, 9, 15, 66, 102, 69} | {2*p for p in P[:14]}
        if K in range(17, 24):
            print("K", K, "floor of density * 1e12", int(scale*loss*10**12))
    assert all(rows[k][0] > rows[k+1][0] for k in range(MAX)) and rows[MAX][0] == 0
    # Start from all 20 direct doublings, replace 2*271 by 3*5.
    change = Q(1, 15)-Q(1, 271)
    assert change == Q(256, 4065) and rows[20][0] < H/2-change < H/2
    direct = replay(prime, P, free, sample, 20, (H/2, 0, 0, (1,)*20))
    swapped = replay(prime, P, free, sample, 20, (H/2-change, 0, 0, (2,)+(1,)*18+(0,)))
    assert direct-swapped == {542} and swapped-direct == {15}
    assert rows[20][0] == Q(37526509140958778094115428452069529, 683813068710783773598328410959274328)
    assert len(sample) == 2970
    print("H", H, "scale C_D", scale, "scale C_D'", BASE*scale)
    print("K=20 coefficients for zero, one, two dedicated purchases:", local(1, [2])[:3])
    print("K=20 normalized loss", rows[20][0], "density", rows[20][0]*scale)
    print("All budgets 0..41, single-layer inputs per budget", len(sample))


if __name__ == "__main__":
    check()

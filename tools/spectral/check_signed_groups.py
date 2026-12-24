"""Exact finite checks on ordered open central windows. No asymptotic test."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

SAMPLES = (12014, 16646, 30030, 131078, 42926, 99998)
HOLDOUT = {42926: 15015, 99998: 45045}


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def factor_table(limit):
    factors = [[] for _ in range(limit + 1)]
    mu = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if not factors[p]:
            for n in range(p, limit + 1, p):
                factors[n].append(p)
                mu[n] = -mu[n] if n % (p*p) else 0
    return factors, mu


def difference(m, q, mu):
    # Trial division includes non-squarefree divisors before applying mu.
    ds = [d for i in range(1, isqrt(m)+1) if m % i == 0
          for d in ((i,) if i*i == m else (i, m//i))]
    ref = sum(mu[d]*d for d in ds)
    terms = [sum(mu[d]*mu[a]*a*d for d in ds if gcd(d, q) == 1)
             for a in range(1, q+1) if q % a == 0]
    assert sum(terms) == ref and m % q == 0 and mu[q]
    return ref, sum(terms), sum(terms[1:]), sum(terms)-2*terms[-1]


def inversion(atoms):
    # Superset sums, then invert by the alternating formula on each atom.
    rows, restored = Counter(), Counter()
    for E, value in atoms.items():
        for D in subsets(E):
            rows[D] += value
    for D, value in rows.items():
        for A in subsets(D):
            restored[A] += (-1)**(len(D)-len(A))*value
    assert all(restored[E] == atoms[E] for E in rows)
    h = {E: (int(v > 0)-int(v < 0) if E else 0) for E, v in atoms.items()}
    coeff = {D: sum((-1)**(len(D)-len(A))*h.get(A, 0)
                    for A in subsets(D)) for D in rows}
    assert sum(coeff[D]*r for D, r in rows.items()) == sum(
        abs(v) for E, v in atoms.items() if E)
    for E in atoms:
        for K in range(1, 5):
            error = h[E]-sum(coeff[D] for D in subsets(E) if len(D) < K)
            assert abs(error) <= (1+3**K)*comb(len(E), K)
    return len(atoms), len(rows), max(map(len, atoms)), rows[()] - atoms[()]


def check_labels(N, I, factors, mu):
    full, reduced = Counter(), Counter()
    for m in I:
        n = N-m
        labels = tuple(t*p for t, x in ((1, m), (-1, n))
                       for p in factors[x] if p <= 13)
        keep = tuple(p for p in labels if abs(p) > 2 and N % abs(p))
        assert len(set(map(abs, keep))) == len(keep)
        val = prod(prod(1-p for p in factors[x])-int(factors[x] == [x])
                   for x in (m, n))
        full[labels] += val
        reduced[keep] += val
    print("  atoms,subsets,max_size,signed_nonempty full", inversion(full),
          "filtered", inversion(reduced))
    if N in HOLDOUT:
        m = HOLDOUT[N]
        assert m in I and (m % 9 == 0) == (N == 99998)
        result = difference(m, 15, mu)
        assert result == (-5760, -5760, -5040, 15840)
        print("  holdout", m, "direct,paired,no_empty,flipped", result)


def bad_moduli(N, I, z, Q, factors, mu):
    bad = good = trials = 0
    for d in range(2, z+1):
        if not mu[d]:
            continue
        phi = prod(p-1 for p in factors[d])
        # CRT product for squarefree r, with c_p(N) = p-1 or -1.
        response = sum(mu[prod(t)]*prod((p-1 if N % p == 0 else -1)
                       for p in t)*prod(p-1 for p in factors[d] if p not in t)
                       for t in subsets(factors[d]))
        hits = range((-I.start) % d, len(I), d)
        if gcd(d, N) > 1:
            bad += 1
            trials += len(hits)
            assert response == 0 and not any(Q[-1-i] for i in hits)
        else:
            good += 1
            assert response == d and phi > 0
    print("  coprime,bad,bad_points,bad_Q", good, bad, trials, 0)


def weight_system(N, y, z, split, primes):
    bands = tuple(tuple(p for p in primes if lo <= p < hi and N % p)
                  for lo, hi in ((y+1, split), (split, z+1)))
    assert min(map(len, bands)) >= 2
    rho = sum(F(1, p) for p in primes if y < p <= z)
    markers = tuple(a*b for a, b in product(*bands))
    lam = sum(F(1, q) for q in markers)
    denom = {p: sum(F(1, q) for q in markers if q % p)
             for p in set().union(*bands)}

    @cache
    def evaluate(U, D, mid):
        pairs = tuple(prod(s) for s in product(*(set(b).intersection(mid)
                                                 for b in bands)))
        k = len(pairs)
        if not k:
            return pairs, 0, 0
        X = (1+rho)*U+D  # cV = 2U in this finite model
        extra = sum(F(sum(q % p != 0 for q in pairs), denom.get(p, lam))
                    for p in mid)
        # W-T from the original d-dependent compensator in the attack.
        return pairs, X*k/lam, (U+D)*k/lam + U*extra
    return lam, evaluate


def bracket(a, b):
    return sum(x*y for x, y in zip(a, reversed(b), strict=True) if x and y)


def tag_cost(tags, F1, O1, G2):
    before, after = Counter(), Counter()
    for qs, f, o, g in zip(tags, F1, O1, reversed(G2), strict=True):
        if qs and g:
            for q in qs:
                before[q] += F(f*g, len(qs))
                after[q] += F((f-o)*g, len(qs))
    assert sum(before.values()) == bracket(F1, G2)
    assert sum(after.values()) == bracket(F1, G2)-bracket(O1, G2)
    return sum(abs(before[q]-after[q]) for q in before)


def window(N, I, z, y, Q, factors, primes):
    systems = [weight_system(N, y, z, t, primes) for t in (23, 29)]
    J, T = [], []
    tags, Fs, Os, Ws = [[[], []] for _ in range(4)]
    for x, C in zip(I, Q, strict=True):
        s = sum(p <= y for p in factors[x])
        mid = tuple(p for p in factors[x] if y < p <= z)
        U, D = 1-s+comb(s, 2), comb(s, 3)
        t = U-D-len(mid)*U
        j = C-t
        assert U >= int(s == 0) >= U-D and j >= 0
        J.append(j)
        T.append(t)
        for a, (lam, evaluate) in enumerate(systems):
            qs, f, w = evaluate(U, D, mid)
            o = min(j, f)
            assert not qs or not C
            assert 0 <= o <= len(primes)*lam*f
            if factors[x] == [x] or factors[x][0]*factors[x][-1] == x:
                assert not (j or f or w)
            tags[a].append(qs)
            Fs[a].append(f)
            Os[a].append(o)
            Ws[a].append(t+w)

    diff = lambda a, b: [x-y for x, y in zip(a, b, strict=True)]
    add = lambda a, b: [x+y for x, y in zip(a, b, strict=True)]
    G = [diff(J, f) for f in Fs]
    split = [[list(map(lambda x: max(sign*x, 0), g)) for sign in (1, -1)] for g in G]
    for i in (0, 1):
        assert split[i] == [diff(J, Os[i]), diff(Fs[i], Os[i])]
    cells = [bracket(a, b) for a, b in product(*split)]
    raw = [bracket(a, b) for a, b in product((J, Fs[0]), (J, Fs[1]))]
    net = cells[0]-cells[1]-cells[2]+cells[3]
    assert net == bracket(*G) == raw[0]-raw[1]-raw[2]+raw[3]
    assert raw[0] == bracket(Q,Q)-2*bracket(T,Q)+bracket(T,T)
    costs = []
    for i in (0, 1):
        j = 1-i
        budget = bracket(Os[i], add(J, Fs[j]))
        assert tag_cost(tags[i], Fs[i], Os[i], G[j]) <= budget
        costs.append(budget)
    loss = sum(raw)-sum(cells)
    assert all(r >= c for r,c in zip(raw, cells))
    assert loss == 2*sum(costs)-4*bracket(*Os) >= 0

    # An independent hit count on each band, with no multiplicity.
    K = []
    for side, split_at in enumerate((23, 29)):
        ks = []
        for x, qs in zip(I, tags[side], strict=True):
            eligible = [p for p in factors[x] if y < p <= z and N % p]
            a = sum(p < split_at for p in eligible)
            k = a*(len(eligible)-a)
            assert k == len(qs) == len(set(qs)) and all(x % q == 0 for q in qs)
            ks.append(k)
        K.append(ks)
    H = [diff(Q, w) for w in Ws]
    KW = [[k*w if k else 0 for k, w in zip(ks, ws)] for ks, ws in zip(K, Ws)]
    KH = [[k*h if k else 0 for k,h in zip(ks, hs)] for ks, hs in zip(K, H)]
    resid = [diff(h, kh) for h, kh in zip(H, KH)]
    cross = bracket(*KW)
    left, right = bracket(KH[0], H[1]), bracket(H[0], KH[1])
    assert left == bracket(KW[0], Ws[1])-bracket(KW[0], Q)
    assert right == bracket(Ws[0], KW[1])-bracket(Q, KW[1])
    assert cross == bracket(*KH)
    original = bracket(*H)
    base = bracket(*resid)+left+right
    assert original == base-cross
    # Including the constant divisor gives a missing [Q,H2] term.
    empty_error = original - (bracket(Ws[0], Ws[1])-bracket(Ws[0], Q))
    assert empty_error == bracket(Q, H[1])
    if y == 2:
        assert loss > 0 and cross > 0 and base+cross != original and all(cells)
    print("  y", y, "multi", *(sum(k>1 for k in ks) for ks in K),
          "cells_scaled", *(round(v*1000) for v in cells),
          "loss_scaled", round(loss*1000), "intersection_scaled", round(cross*1000),
          "wrong_sign_error_scaled", round((base+cross-original)*1000),
          "empty_error_scaled", round(empty_error*1000))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    factors, mu = factor_table(max(SAMPLES))
    assert difference(15, 15, mu) == (8, 8, 7, -22)
    print("Exact finite identities. Scaled fields rounded to 1/1000 (integers).")
    for N in SAMPLES:
        I = range(N//3+1, N-N//3)
        assert I.start + I[-1] == N and N//2 in I and 3*I.start > N
        z = isqrt(N//4)
        assert z*z < I.start and z**3 > N
        primes = [p for p in range(2, z+1) if factors[p] == [p]]
        Q = [int(factors[x][0] > z) for x in I]
        assert all(not q or factors[x] == [x] or
                   factors[x][0]*factors[x][-1] == x for x,q in zip(I,Q))
        print("N", N, "size", len(I), "z", z, "rough_squares",
              sum(q and isqrt(x)**2 == x for x,q in zip(I,Q)))
        check_labels(N, I, factors, mu)
        bad_moduli(N, I, z, Q, factors, mu)
        for y in (2, 5):
            window(N, I, z, y, Q, factors, primes)
    print("PASS finite identities only")


if __name__ == "__main__":
    main()

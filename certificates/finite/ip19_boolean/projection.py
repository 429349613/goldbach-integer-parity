"""Finite rational test of short-modulus projection and cubic overlap correction.
The two measures are empirical. The compensation uses an ideal uniform pool.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

Q = 10
N = 2*10000019
M = lcm(*range(1, Q+1))
REPEATS = 320
Y = REPEATS*M
MASS = F(Y, 14**2)
CP, CC, T = F(1), F(3, 4), F(1, 10000)


def measures(omega):
    # The empirical normalization Y/14^2 is rational. Both forbidden
    # sets are measured relative to the uniform probability on Omega.
    prime = bytearray([1])*(N+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(N)+1):
        if prime[p]:
            prime[p*p::p] = bytes(1+N//p-p)
    assert prime[N//2] and 2*Y < N//2
    small = [u for u in range(2, isqrt(Y)+1) if prime[u] and u**4 > Y and u**10 <= Y**3]
    assert small == [31, 37, 41, 43, 47, 53, 59]
    P, C = [], []
    for r in omega:
        a = b = 0
        for s in range(Y+r, 2*Y, M):
            if prime[N-s]:
                a += prime[s]
                b += any(s % u == 0 and prime[s//u] for u in small)
        assert a > 0 and b > 0 and a+b < REPEATS
        P.append(a*len(omega)/MASS)
        C.append(b*len(omega)/MASS)
    assert MASS*mean(P) == 4473 and MASS*mean(C) == 1027
    assert max(P+C) < 3
    return P, C


def fibers(omega):
    # All residue classes, including empty ones.
    cells = {q: [[i for i, r in enumerate(omega) if r % q == a] for a in range(q)]
             for q in range(1, Q+1)}
    for q in cells:
        for u in cells:
            # Conditional independence given the gcd implies E_q E_u = E_gcd.
            d = gcd(q, u)
            hit = Counter((r % q, r % u) for r in omega)
            for a, A in enumerate(cells[q]):
                for b, B in enumerate(cells[u]):
                    if (a-b) % d:
                        assert not hit[a, b]
                    else:
                        assert hit[a, b]*len(cells[d][a % d]) == len(A)*len(B)
    return cells


def mean(values):
    return sum(values)/len(values)


def second(values):
    return sum(v*v for v in values)/len(values)


def transform(cells, primes):
    # For q=prod p^i use the tensor product of E_(p^i) - E_(p^(i-1)),
    # averaging out unused coordinates. Trace(E_q) counts nonempty fibers.
    terms = {}
    for q in cells:
        weights = {q: 1}
        for p in primes:
            if q % p == 0:
                weights.update({d//p: -v for d, v in weights.items()})
        terms[q] = weights
    rank = [sum(v*sum(bool(A) for A in cells[d]) for d, v in terms[q].items()) for q in cells]
    assert rank == [1, 0, 0, 1, 2, 0, 4, 2, 2, 0] and sum(rank) == 12

    def project(values):
        E = {}
        for q, groups in cells.items():
            E[q] = [F(0)]*len(values)
            for A in groups:
                if A:
                    v = sum(values[i] for i in A)/len(A)
                    for i in A:
                        E[q][i] = v
        parts = {}
        for q, weights in terms.items():
            parts[q] = [sum(v*E[d][i] for d, v in weights.items()) for i in range(len(values))]
        out = [sum(t) for t in zip(*parts.values(), strict=True)]
        assert second(out) == sum(second(v) for v in parts.values())
        for groups in cells.values():
            for A in groups:
                assert not sum(values[i]-out[i] for i in A)
        return out

    return project


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    primes = (2, 3, 5, 7)
    powers = (8, 9, 5, 7)
    assert M == prod(powers) == 2520 and Y == 806400
    omega = [r for r in range(M) if gcd(r*(N-r), M) == 1]
    assert len(omega) == 180
    assert len({tuple(r % u for u in powers) for r in omega}) == len(omega)
    assert prod(len({r % u for r in omega}) for u in powers) == len(omega)
    P, C = measures(omega)
    cells = fibers(omega)
    assert sum(map(len, cells.values())) == 55
    assert sum(bool(A) for groups in cells.values() for A in groups) == 24
    project = transform(cells, primes)
    h = [project(P)]
    assert h[0] != P and project(h[0]) == h[0]
    assert second(h[0]) < second(P)
    square = [x*x for x in h[0]]
    assert project(square) != square  # V_Q is not closed under multiplication.
    zero = [F(0)]*len(omega)
    rhs = [P]
    # Coefficients through degree 7, the exact degree bound for cubic h.
    for r in range(7):
        conv = [sum(h[j][i]*h[r-j][i] for j in range(4) if j <= r and r-j < 4)
                for i in range(len(omega))]
        v = h[r] if r <= 3 else zero
        values = [(CC*c*(b+u)-CP*p*(b-u))/2
                  for p, c, b, u in zip(P, C, [s+int(r == 0) for s in conv], v, strict=True)]
        rhs.append(values)
        if r < 3:
            h.append(project(values))
    H = [sum(T**j*u for j, u in enumerate(v)) for v in zip(*h, strict=True)]
    assert project(H) == H
    plus = [T*CC*(1+u*u+u)/2 for u in H]
    minus = [T*CP*(1+u*u-u)/2 for u in H]
    residual = []
    for i, (u, a, b) in enumerate(zip(H, plus, minus, strict=True)):
        assert 0 < a and 0 < b and a+b < 1
        assert a/CC+b/CP == T*(1+u*u)
        actual = P[i]+a*C[i]-b*P[i]
        assert actual == sum(T**k*v[i] for k, v in enumerate(rhs))
        residual.append(u-actual)
    cost = (mean(plus)+mean(minus))/T
    assert cost <= 1+second(H) < 3

    # Nonzero first-order bias for the uncorrected h0. All sums use the
    # uniform probability on Omega, not conditional means in the fibers.
    bias = -mean(rhs[1])
    bias8 = -sum(rhs[1][i] for i in cells[8][1])/len(omega)
    assert bias and bias8 and bias8 != bias/4
    worst = F(0)
    for groups in cells.values():
        for A in groups:
            for k in range(4):
                assert sum(h[k][i]-rhs[k][i] for i in A) == 0
            bound = sum(abs(sum(v[i] for i in A)) for v in rhs[4:])/F(len(omega))
            worst = max(worst, bound)
            assert abs(sum(residual[i] for i in A))/F(len(omega)) <= T**4*bound
    assert 0 < worst < F(97, 1000)
    assert second(h[0]) == F(490777777, 414720000)
    # The degree-4 through degree-7 tail also accounts for the entire
    # pointwise residual after projection. Raw discrepancies need not vanish.
    tail = [project(v) for v in rhs[4:]]
    projected = project(residual)
    for i, value in enumerate(projected):
        assert value == -sum(T**j*r[i] for j, r in enumerate(tail, 4))
    assert any(residual[i] != projected[i] for i in range(len(omega)))
    print(f"N={N} Y={Y} Q={Q} atoms={len(omega)} rank=12, hits=4473,1027")
    print("E h0^2 =", second(h[0]))
    print("E h^2 and normalized total cost in millionths, rounded down:",
          second(H)*10**6//1, cost*10**6//1)
    print("Uncorrected first-order bias at q=1 and q=8,a=1:", bias, bias8)
    print("Uniform residue mass error / T^4, millionths rounded up:", -((-worst*10**6)//1))
    print("PASS: finite projection and an ideal compensation pool only.")


if __name__ == "__main__":
    check()

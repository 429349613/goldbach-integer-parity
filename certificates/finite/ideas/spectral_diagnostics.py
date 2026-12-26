"""Finite audit of g-hashimoto-bethe-hessian-mp.

Run from the repository root with py -3.14 -I -B <path>/spectral_diagnostics.py.
No writes.  NumPy proposes eigenbases only. Every reported interval and sign is
certified over integers; assertions are mandatory. No random seed is used.
"""
from __future__ import annotations

import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
from hashlib import sha256
import json
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Do not use -O; assertions are the certificates.")

SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
N0 = prod(SMALL)
RANGES = (
    (200002, 343, 459, 197, 287, 54, 42, 553, 210),
    (500002, 551, 705, 305, 461, 75, 77, 1271, 2310),
    (1000002, 803, 997, 419, 665, 66, 83, 1371, 2310),
)


def record(tag, **data):
    print(tag, json.dumps(data, ensure_ascii=True, sort_keys=True,
                          default=lambda a: int(a) if isinstance(a, np.integer) else str(a)),
          flush=True)


def liouville(n):
    v = 1
    d = 2
    while d*d <= n:
        while n % d == 0:
            v = -v
            n //= d
        d += 1
    return v if n == 1 else -v


def coprime_interval(n, lo, hi):
    return [m for m in range(lo, hi+1) if gcd(n, m) == 1]


def prime_sieve(n):
    a = bytearray([1])*(n+1)
    a[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if a[p]:
            a[p*p::p] = bytes(1+(n-p*p)//p)
    return a


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def rows(x):
    return ["".join(str(int(a)) for a in r) for r in x]


def matrix(words):
    return np.array([[int(ch) for ch in r] for r in words.split()], dtype=np.int64)


def strict_central(n, m, k):
    assert min(m) > 1 and min(k) > 1
    assert n < 3*min(m)*min(k) <= 3*max(m)*max(k) < 2*n
    assert all(gcd(x, n) == 1 for x in m+k)


def make_box(n, m, k):
    # Use a genuine rectangular subinterval on each coprime axis. Signs
    # permute the rows and columns only after the box has been selected.
    strict_central(n, m, k)
    assert prod(SMALL) == n
    assert gcd(prod(m), prod(k)) == 1
    assert len({i*j for i in m for j in k}) == len(m)*len(k)
    assert all(gcd(n-i*j, prod(SMALL)) == 1 for i in m for j in k)
    s = np.array([liouville(i) for i in m])
    t = np.array([liouville(j) for j in k])
    assert s.sum() == t.sum() == 0
    a = np.array([[int(is_prime(n-i*j)) for j in k] for i in m])
    record("exact-box", N=n, M=m, K=k, left_sign=s.tolist(),
           right_sign=t.tolist(), actual_P=rows(a), E=a.sum(), D0=29)
    return s, t, a


def leading_minors(z):
    """Bareiss symmetric elimination, terminating on the first nonpositive minor."""
    b = [list(map(int, row)) for row in z]
    prev = 1
    out = []
    for j in range(len(b)):
        pivot = b[j][j]
        out.append(pivot)
        if pivot <= 0:
            break
        for i in range(j+1, len(b)):
            for k in range(j+1, len(b)):
                a = b[i][k]*pivot-b[i][j]*b[j][k]
                b[i][k], r = divmod(a, prev)
                assert r == 0
        prev = pivot
    return out


def upper_gram(b, q, d=1):
    """Return the exact certificate for lambda_max(b b^T) < q/d."""
    return leading_minors(q*np.eye(len(b), dtype=np.int64)-d*(b @ b.T))


def strict_upper(b, q, d=1):
    return upper_gram(b, q, d)[-1] > 0


def largest_gram_floor(b, digits=6):
    """floor(lambda_max(bb^T)*10^digits), using only Sylvester's criterion."""
    scale = 10**digits
    lo, hi = 0, int((b*b).sum())*scale+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if strict_upper(b, mid, scale):
            hi = mid
        else:
            lo = mid
    return lo


def neighbors(a):
    u, v = a.shape
    return ([list(map(int, u+np.flatnonzero(a[i]))) for i in range(u)] +
            [list(map(int, np.flatnonzero(a[:, j]))) for j in range(v)])


def hashimoto(a):
    g = neighbors(a)
    arcs = [(i, j) for i, r in enumerate(g) for j in r]
    index = {e: k for k, e in enumerate(arcs)}
    return [[index[j, k] for k in g[j] if k != i] for i, j in arcs]


def nb_char_and_traces(a):
    """Exact charpoly of the actual directed-edge matrix via Newton's identities."""
    b = hashimoto(a)
    m = len(b)
    powers = [[int(i == j) for j in range(m)] for i in range(m)]
    tr = [m]
    c = [1]  # high degree first
    for k in range(1, m+1):
        powers = [[sum(powers[r][j] for r in b[i]) for j in range(m)] for i in range(m)]
        tr.append(sum(powers[i][i] for i in range(m)))
        z = -sum(c[k-j]*tr[j] for j in range(1, k+1))
        x, rem = divmod(z, k)
        assert rem == 0
        c.append(x)
    return c, tr


def variations(c):
    signs = [x > 0 for x in c if x != 0]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def above_one(c):
    """Descartes' upper bound on positive real roots strictly larger than 1."""
    n = len(c)-1
    return variations([sum(c[j]*comb(n-j, k) for j in range(n-k+1))
                       for k in range(n+1)])


def poly_sign(c, num, den):
    out, d = c[0], 1
    for x in c[1:]:
        d *= den
        out = out*num+x*d
    return (out > 0)-(out < 0)


def unique_perron(c):
    # A sign change and one variation certify one simple root above 1.
    # Perron-Frobenius identifies it with the spectral radius, including
    # disconnected supports. No assumption of aperiodicity is required.
    assert above_one(c) == 1
    den = 10**9
    low, high = den+1, 9*den
    assert poly_sign(c, low, den) == -1 and poly_sign(c, high, den) == 1
    while high-low > 1:
        mid = (low+high)//2
        if poly_sign(c, mid, den) < 0:
            low = mid
        else:
            high = mid
    return F(low, den), F(high, den)


def simple_oriented_cycles(a, length):
    """Count starting vertex and direction as distinguished, as in tr(B^k)."""
    g = neighbors(a)

    def walk(start, last, used, left):
        if not left:
            return int(start in g[last])
        return sum(walk(start, y, used | (1 << y), left-1)
                   for y in g[last] if not (used >> y) & 1)
    return sum(walk(i, i, 1 << i, length-1) for i in range(len(g)))


def all_blocks():
    """All 512 labelled 3x3 binary matrices, quotiented exactly by S3 x S3."""
    perms = list(permutations(range(3)))
    counts = Counter()
    for bits in product((0, 1), repeat=9):
        # Lexicographical row sorting optimizes over all six row permutations.
        key = min(tuple(sorted(tuple(bits[3*i+j] for j in p)
                               for i in range(3))) for p in perms)
        counts[key] += 1
    assert sum(counts.values()) == 512
    blocks = []
    for key, count in sorted(counts.items()):
        a = np.array(key, dtype=np.int64)
        c, _ = nb_char_and_traces(a)
        v = above_one(c)
        assert v in (0, 1)
        if v == 1:
            unique_perron(c)
        blocks.append((a, count, v))
    return blocks


def full_optimization():
    # eta=1 means X_ij=0 whenever s_i*t_j=-1. Products are distinct and
    # locally allowed. Thus the remaining 18 bits are all the free variables.
    blocks = all_blocks()
    census = Counter()
    best = {}
    for (u, cu, vu), (v, cv, vv) in product(blocks, repeat=2):
        if u.sum()+v.sum() != 12:
            continue
        w = cu*cv
        census["mass12"] += w
        if vu+vv == 0:
            continue
        census["rho_gt1"] += w
        z = np.zeros_like(u)
        x = np.block([[u, z], [z, v]])
        b = 3*x-1
        if not strict_upper(b, 48):
            continue
        census["nonjump"] += w
        if vu+vv != 1:
            continue
        census["also_one_positive_outlier"] += w
        f = largest_gram_floor(b)
        for kind in ("all", "without_isolates"):
            if kind == "without_isolates" and not all(neighbors(x)):
                continue
            if kind not in best or f < best[kind][0]:
                best[kind] = f, x
    assert census["mass12"] == comb(18, 12)
    assert len(best) == 2
    record("full-search", raw=2**18, block_orbits=len(blocks), counts=dict(census),
           lower_grid={k: i for k, (i, x) in best.items()},
           units="floor(10^6 * ||3X-J||^2); exact global grid minimum")
    return best


def checked_adversary(name, a, p, s, t, eta):
    n = len(s)
    e = int(p.sum())
    assert a.shape == (n, n) and np.all((a == 0) | (a == 1))
    assert int(a.sum()) == e and F(int(s @ a @ t), e) == eta
    density = F(e, n*n)
    assert 0 <= density*(1-eta) < density*(1+eta) < 1
    if eta == 1:
        assert not np.any(a[np.outer(s, t) == -1])
    d = density.denominator
    b = a*d-density.numerator
    mp2 = 4*n*density*(1-density)
    target = mp2*d*d
    assert target.denominator == 1
    minors = upper_gram(b, int(target))
    assert len(minors) == n and min(minors) > 0
    c, traces = nb_char_and_traces(a)
    low, high = unique_perron(c)
    assert low*eta*eta > 1  # strict KS crossing
    # det(H(r)) has exactly one simple zero for r>1. H(r) is positive
    # definite for large r. At sqrt(rho), strictly between 1 and rho,
    # the inertia must be exactly 1 by continuity and simplicity.
    simple = [simple_oriented_cycles(a, i) for i in (4, 6, 8)]
    obs = [traces[i] for i in (4, 6, 8)]
    assert obs[:2] == simple[:2] and obs[2] >= simple[2]+obs[0]
    record(name, binary_matrix=rows(a), eta=eta,
           M3b_probabilities=[density*(1-eta), density*(1+eta)],
           E=e, cross=(e-int(s @ a @ t))//2,
           rho_bounds=[low, high], KS_product_strict_lower=low*eta*eta,
           MP_squared=mp2, gram_floor=largest_gram_floor(b),
           gram_scale=d*d*10**6, positive_leading_minors=minors,
           desc_sign_changes_B_shift=above_one(c), charpoly_B=c,
           negative_H=1, tr_B_4_6_8=obs, simple_4_6_8=simple)


def audit_tiny():
    m = coprime_interval(N0, 47261, 47287)
    k = coprime_interval(N0, 47371, 47401)
    s, t, p = make_box(N0, m, k)
    assert len(s) == len(t) == 6 and p.sum() == 12
    for kind, (f, x) in full_optimization().items():
        # Both sign groups are consecutive in x and interlaced in the box.
        a = np.empty_like(x)
        a[np.ix_(np.argsort(-s, kind="stable"), np.argsort(-t, kind="stable"))] = x
        assert largest_gram_floor(3*a-1) == f
        checked_adversary("full-"+kind, a, p, s, t, F(1))

    m = coprime_interval(N0, 64213, 64247)
    k = coprime_interval(N0, 64529, 64579)
    s, t, p = make_box(N0, m, k)
    assert len(s) == len(t) == 8 and p.sum() == 32
    # Every one of the 64 product bits may move. If c is the number of
    # occupied off-sign cells, the spectral bound gives |32-2c| <= 8*sqrt(8).
    # With margins fixed c also has the parity of E_(+.) + E_(.+).
    cases = []
    q = matrix("00100100 11011011 11000100 11110100 11101100 00011111 00011001 00011010")
    x = np.empty_like(q)
    ss = [1, -1, 1, 1, 1, -1, -1, -1]
    assert t.tolist() == [1, 1, 1, -1, -1, 1, -1, -1]
    x[np.argsort(-s, kind="stable")] = q[np.argsort(-np.array(ss), kind="stable")]
    cases.append(("free", x))
    y = np.ones((4, 4), dtype=np.int64)
    z = np.diag([1, 1, 1, 0])
    reg = np.empty_like(x)
    reg[np.ix_(np.argsort(-s, kind="stable"), np.argsort(-t, kind="stable"))] = np.block(
        [[y-z, z], [z, y-z]])
    cases.append(("regular", reg))
    matched = matrix("11010100 00011000 11010100 00011011 00011011 00011111 10100111 01100101")
    cases.append(("true-margins", matched))
    for kind, a in cases:
        if kind == "regular":
            assert np.all(a.sum(axis=0) == 4) and np.all(a.sum(axis=1) == 4)
        if kind == "true-margins":
            assert all(np.array_equal(a.sum(axis=i), p.sum(axis=i)) for i in (0, 1))
        parity = int(a[s == 1, :].sum()+a[:, t == 1].sum()) % 2
        if kind != "free":
            assert parity == 0
        allowable = [c for c in range(33) if (32-2*c)**2 <= 64*8 and
                     (kind == "free" or c % 2 == parity)]
        best = F(32-2*min(allowable), 32)
        assert best == (F(11, 16) if kind == "free" else F(5, 8))
        checked_adversary("partial-"+kind, a, p, s, t, best)
        record("global-optimum", constraints=kind, max_eta=best,
               proof="spectral sign inequality + integrality + optional margin parity, attained")

    square = np.ones((2, 2), dtype=np.int64)
    _, tr = nb_char_and_traces(square)
    assert tr[8] == 8 and simple_oriented_cycles(square, 8) == 0
    record("C4", tr_B8=tr[8], simple_8=0)


def positive_radius(a):
    """Pin r=sqrt(rho(B)) by integer Collatz-Wielandt bounds for B^2."""
    b = hashimoto(a)
    assert all(b)
    x = [1]*len(b)
    scale = 10**8
    for k in range(1, 101):
        y = [sum(x[j] for j in r) for r in b]
        z = [sum(y[j] for j in r) for r in b]
        if k % 5 == 0:
            g = [v*scale**4//u for v, u in zip(z, x)]
            low = isqrt(isqrt(min(g)))
            high = isqrt(isqrt(max(g)))+1
            if high-low <= 2:
                return F(low, scale), F(high, scale), k
        x = z
    raise AssertionError("Collatz bounds failed to separate")


def dominance_signs(s):
    """Strictly diagonally dominant symmetric congruence certifies inertia.

    Along the homotopy shrinking all off-diagonal entries to zero, every
    intermediate matrix is invertible. Non-singular congruence also certifies
    the independence of the integer columns.
    """
    assert s.dtype == np.dtype(object) and np.array_equal(s, s.T)
    signs = []
    for i, row in enumerate(s):
        assert 2*abs(row[i]) > sum(abs(x) for x in row)
        signs.append(row[i] < 0)
    return sum(signs)


def mp_certificate(a, c, proposed):
    """Bound ||a-p*c||/MP by rational endpoints and an integer eigenspace check."""
    l, h = a.shape
    e, v = int(a.sum()), int(c.sum())
    b = (v*a-e*c).astype(object)
    if l > h:
        b = b.T
    gram = b @ b.T
    _, u = np.linalg.eigh(gram.astype(float))
    q = np.rint(u*10**12).astype(np.int64).astype(object)
    t, g = q.T @ gram @ q, q.T @ q
    scale = 10**8
    root = isqrt(l*h*scale**2)
    left, right = F(proposed, 10**6), F(proposed+1, 10**6)
    for ratio, r, upper in [(left, root+1, False), (right, root, True)]:
        # v^2 sigma_MP^2 = e(v-e)v(l+h+2 sqrt(lh))/(lh).
        bound = F(e*(v-e)*v, l*h)*(l+h+F(2*r, scale))*ratio**2
        neg = dominance_signs(bound.numerator*g-bound.denominator*t)
        assert neg == (0 if upper else 1)
    return left, right


def h_certificate(a, m, k, r, projection, cuts):
    """Check inertia of H(r)-cut*I in the exact subspace for rational r and cuts."""
    l, h = a.shape
    v = l+h
    g = np.zeros((v, v), dtype=np.int64)
    g[:l, l:] = a
    g[l:, :l] = a.T
    deg = g.sum(axis=1)
    hf = (float(r)**2-1)*np.eye(v)+np.diag(deg)-float(r)*g
    if projection:
        # Project out the single mod-3 contrast, not the Perron mode.
        w = np.array([(3-2*(i % 3)) if i % 3 else 0 for i in m] +
                     [-(3-2*(i % 3)) if i % 3 else 0 for i in k])
        base = np.linalg.qr(w[:, None], mode="complete")[0][:, 1:]
        _, u = np.linalg.eigh(base.T @ hf @ base)
        u = base @ u
    else:
        _, u = np.linalg.eigh(hf)
    q = np.rint(u*10**12).astype(np.int64).astype(object)
    if projection:
        w = w.astype(object)
        q = (w @ w)*q-np.outer(w, w @ q)
        assert not np.any(w @ q) and q.shape[1] == v-1
    num, den = r.numerator, r.denominator
    qh = (num*num+(deg.astype(object)[:, None]-1)*den*den)*q - (num*den)*(g.astype(object) @ q)
    t, s = q.T @ qh, q.T @ q
    counts = []
    for cut in cuts:
        cnt = dominance_signs(cut.denominator*t-(cut.numerator*den*den)*s)
        counts.append(int(cnt))
    return counts, int(max(deg))


def prime_match(n, m, k, p, a, q):
    """Solve min prime mass in a larger binary model. Local box values,
    all mod-q counts and Type I divisibility sums up to 13 are held fixed.
    A feasible zero gives the optimum by the coefficientwise dual bound 0.
    """
    used = {i*j for i in m for j in k}
    window = [x for x in range(n//3+1, (2*n+2)//3) if gcd(n, x) == 1]
    true = {x for x in window if p[n-x]}
    erased = {x for x in true if p[x]}
    reserve = defaultdict(list)
    for x in window:
        if x not in used and not p[x] and not p[n-x] and gcd(x*(n-x), 30030) == 1:
            reserve[x % q].append(x)
    need = Counter(x % q for x in erased)
    assert all(len(reserve[r]) >= qty for r, qty in need.items())
    added = {x for r, qty in need.items() for x in reserve[r][:qty]}
    f = (true-erased) | added
    assert len(added) == len(erased) > 0 and len(f) == len(true)
    assert all(not p[x] and gcd(n-x, 30030) == 1 for x in f)
    assert not (erased | added) & used
    assert all(int(i*j in f) == a[l, h] for l, i in enumerate(m) for h, j in enumerate(k))
    assert Counter(x % q for x in f) == Counter(x % q for x in true)
    sums = []
    for d in range(1, 14):
        assert sum(x % d == 0 for x in f) == sum(x % d == 0 for x in true)
        sums.append(sum(x % d == 0 for x in f))
    # The witness is unique given the stated greedy order. Digest is only
    # for file-independent replication of this explicit finite set.
    digest = sha256(",".join(map(str, sorted(f))).encode("ascii")).hexdigest()
    record("zero-mass-optimum", N=n, window_gcd_one=len(window),
           product_support=len(used), true_mass=len(true), erased=len(erased),
           reserve=sum(map(len, reserve.values())), added=len(added), all_classes_mod=q,
           type_I_1_13=sums, prime_mass_optimum=0, binary_set_sha256=digest)


def audit_reconstruction():
    # Proposed rational intervals are precomputed only for efficiency. Every
    # endpoint is checked using integer inequalities from the raw prime graph.
    for spec, mp_floor, second_floor in zip(RANGES, [975723, 1015469, 970913],
                                             [39538, 47811, 48594]):
        n, x0, x1, y0, y1, l, h, e, q = spec
        m, k = coprime_interval(n, x0, x1), coprime_interval(n, y0, y1)
        strict_central(n, m, k)
        p = prime_sieve(n)
        a = np.array([[p[n-i*j] for j in k] for i in m], dtype=np.int64)
        assert len(m) == l and len(k) == h and a.sum() == e
        c = np.array([[int(gcd(n-i*j, 30030) == 1) for j in k] for i in m], dtype=np.int64)
        assert not np.any(a > c)
        mp = mp_certificate(a, c, mp_floor)
        rl, rh, steps = positive_radius(a)
        # Weyl error in H over the r-bracket is bounded by
        # (r_hi-r_lo)(2 r_hi + maxdegree) < 10^-6 on these examples.
        err = F(1, 10**6)
        left, right = F(second_floor, 10**4), F(second_floor+1, 10**4)
        signs, degree = h_certificate(a, m, k, rl, bool(n % 3),
                                      [-err, err, left+err, right-err])
        assert (rh-rl)*(2*rh+degree) < err
        assert signs == [1, 1, 1, 2]
        record("reconstructed-P", N=n, M=[x0, x1], K=[y0, y1], shape=[l, h], E=e,
               D0=13, local_positions=c.sum(), MP_bracket=mp, r_bracket=[rl, rh],
               collatz_steps_B2=steps, mod3_contrasts=int(bool(n % 3)),
               negative_H_perp=1, second_H_perp=[left, right], certified_counts=signs)
        if n == 500002:
            raw, _ = h_certificate(a, m, k, rl, False, [-err, err])
            assert raw == [2, 2]
            roots = [F(56906, 10000), F(56907, 10000)]
            counts = [h_certificate(a, m, k, r, False, [F(0)])[0][0] for r in roots]
            assert counts == [2, 1] and roots[0]**2 > degree-1 and roots[1] < rl**2
            # For t >= roots[0], H(t)/t is strictly increasing in Loewner
            # order. Inertia detects both positive roots in this range.
            record("second-positive-B", N=n, raw_negative=raw, raw_second_B=roots,
                   max_degree=degree, threshold_counts=counts)
        prime_match(n, m, k, p, a, q)


if __name__ == "__main__":
    record("environment", python=sys.version.split()[0], numpy=np.__version__,
           source_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    audit_tiny()
    audit_reconstruction()
    print("PASS idea_9: finite deterministic claims only; no asymptotic or Goldbach conclusion.")

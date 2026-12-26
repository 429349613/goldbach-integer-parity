"""Exact finite audit of the unsigned SA tower. No solver or network needed.

Run from any directory: py -3.14 -I -B <path>/stars.py
SA_r means degree <= r cylinder probabilities and equality multipliers up
to degree r - 1.  We use the note's Las_1 convention (SA_2 equalities,
Boolean diagonal and a PSD first moment matrix).  All checks are exact.
"""
from __future__ import annotations

import itertools
import json
import math
from array import array
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("This checker needs Python assertions enabled.")

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / ".agents" / "skills" / "integer-goldbach-parity" / "examples"

# (N, D, selected stars, W size, individually clean candidates, surviving P2)
CASES = (
    (846, 29, (385,), 8, 1, 3),  # strict (9/20,1/2), only here
    (2010, 45, (1001,), 136, 3, 36),
    (2012, 45, (715,), 61, 3, 16),
    (20136, 142, (5083, 14839), 669, 31, 157),
    (40014, 199, (23171, 24893), 1231, 41, 210),
    (60666, 246, (43993, 42029), 1787, 113, 230),
    (60668, 246, (41287, 43741, 37999), 882, 50, 203),
    (200002, 447, (102131, 112493, 120683), 2666, 167, 386),
    (200004, 447, (140671, 149147, 128011), 5763, 395, 843),
)
EXTRA = (
    (1000022, 1000, (729889, 692551, 503311, 688603, 450631), 9674, 1363),
    (2000012, 1414, (1357339, 1366633, 1270081, 908461, 1394233), 20760, 2364),
)


def sieve(top):
    """Smallest prime factors. No numerical primality threshold."""
    f = array("I", range(top + 1))
    for p in range(2, math.isqrt(top) + 1):
        if f[p] == p:
            for a in range(p * p, top + 1, p):
                if f[a] == a:
                    f[a] = p
    return f


def window(n, narrow=False, pointwise=False):
    lo, hi = (9*n//20, (n-1)//2) if narrow else (n//4, (3*n-1)//4)
    out = {}
    for m in range(lo + 1, hi + 1):
        if SPF[n-m] != n-m or SPF[m]**5 <= (m if pointwise else n):
            continue
        a = m
        fs = []
        while a > 1:
            p = SPF[a]
            a //= p
            if a % p == 0:
                break
            fs.append(p)
        else:
            assert math.prod(fs) == m
            out[m] = tuple(fs)
    return out


def signature(fs, d):
    """All divisors 2..d of a squarefree number, including composite rows."""
    ds = [1]
    for p in fs:
        ds += [q * p for q in ds if q * p <= d]
    return frozenset(ds[1:])


def incidence(w, d):
    """Columns with exactly one visible prime and all others with >=2."""
    single = defaultdict(list)
    multi = {}
    for m, fs in w.items():
        if len(fs) == 1:
            assert m > d
            continue
        vis = tuple(p for p in fs if p <= d)
        assert vis, ("blind composite", m)
        if len(vis) == 1:
            assert len(fs) == 2
            single[vis[0]].append(m)
        else:
            multi[m] = vis
    eligible = {m: f for m, f in multi.items()
                if len(f) == 3 and f == w[m] and f[0]*f[1] > d
                and all(p in single for p in f)}
    # Each candidate covers a forbidden smaller signature iff one of
    # its own subtuples is the visible set of an extra non-singleton.
    multiplicity = Counter(multi.values())
    clean = {m: f for m, f in eligible.items()
             if multiplicity[f] == 1 and
             all(multiplicity[pair] == 0 for pair in itertools.combinations(f, 2))}
    return single, multi, clean


def star_search(w, d, goal):
    """Exact backtracking. Success finds a witness. Failure is exhaustive.

    In a prefix of disjoint stars, a bit identifies each possible intruder.
    The first three masks record how many of its factors have been covered
    (at least 1/2/3); adding the last one is forbidden except for the new
    star itself.  No heuristic cutoff is used.
    """
    single, multi, clean = incidence(w, d)
    touched = defaultdict(int)
    sizes = defaultdict(int)
    ids = {}
    index = {p: 1 << j for j, p in enumerate(sorted(single))}
    for j, (m, fs) in enumerate(multi.items()):
        assert 2 <= len(fs) <= 4
        if all(p in single for p in fs):
            ids[m] = bit = 1 << j
            sizes[len(fs)] |= bit
            for p in fs:
                touched[p] |= bit

    def order(m):
        return (sum(15 * (touched[p] & sizes[2]).bit_count() + touched[p].bit_count()
                    for p in clean[m]), m)

    cand = [(m, sum(index[p] for p in clean[m]), tuple(touched[p] for p in clean[m]))
            for m in sorted(clean, key=order)]
    nodes = 0
    best = ()

    def dfs(start, once, twice, thrice, selected, prefix):
        nonlocal nodes, best
        if len(prefix) > len(best):
            best = prefix
        if len(prefix) >= goal:
            return True
        for j in range(start, len(cand)):
            m, mask, rows = cand[j]
            if mask & selected:
                continue
            nodes += 1
            a, b, c = once, twice, thrice
            for hit in rows:
                if ((c & hit & sizes[4]) or (b & hit & sizes[3] & ~ids[m])
                        or (a & hit & sizes[2])):
                    break
                a, b, c = a | hit, b | (a & hit), c | (b & hit)
            else:
                if dfs(j+1, a, b, c, selected | mask, prefix+(m,)):
                    return True
        return False

    success = dfs(0, 0, 0, 0, 0, ())
    return best, nodes, success


def row_totals(w, d, weights, signed=False):
    """Direct divisor test via independent trial m % r, including C1."""
    return tuple(sum(((-1)**len(w[m]) if signed else 1)*v
                     for m, v in weights.items() if m % r == 0)
                 for r in range(1, d+1))


def solve_columns(cols, rhs):
    """Rational Gaussian elimination of an independent column subfamily."""
    a = [list(map(Q, z)) for z in zip(*cols, rhs)]
    for j in range(len(cols)):
        h = next((i for i in range(j, len(a)) if a[i][j]), None)
        if h is None:
            return None
        a[j], a[h] = a[h], a[j]
        a[j] = [r/a[j][j] for r in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j]*t for x, t in zip(a[i], a[j])]
    if any(r[-1] for r in a[len(cols):]):
        return None
    return tuple(row[-1] for row in a[:len(cols)])


def pair_audit(n, d, w):
    """All size-two references. No sampling and no variable preselection."""
    sig = {m: signature(fs, d) for m, fs in w.items()}
    assert all((not sig[m]) == (len(w[m]) == 1) for m in w)
    primes = [m for m in w if not sig[m]]
    classes = defaultdict(list)
    for m, s in sig.items():
        if s:
            classes[s].append(m)
    results = Counter()
    gap_centers = []
    for m, need in sig.items():
        if not need:
            continue
        # Only zero target rows eliminate variables. Identical nonempty
        # columns have total mass <=1 since each target row is 0 or 1.
        live = [s for s in classes if s <= need]
        partners = [s for s in live if need-s in classes]
        if partners:
            pair = (classes[partners[0]][0], classes[need-partners[0]][0])
            assert pair[0] != pair[1]
            assert row_totals(w, d, dict.fromkeys(pair, 1)) == row_totals(
                w, d, {m: 1, primes[0]: 1})
            results["integral0"] += len(primes)
            continue
        # SA2: multiply C1 by x_j for every live column j. The off-
        # diagonal row has mass x_j; intersections vanish, and all
        # partners must contain every factor missing from j. This needs
        # the exact complementary column, which was ruled out above.
        for j in live:
            assert not any(not (j & h) and (need-j) <= h for h in live)
        rhs = [2] + [1] * len(need)
        witness = None
        for length in range(1, min(len(rhs), len(live))+1):
            for basis in itertools.combinations(live, length):
                mat = [[1]+[int(x in s) for x in sorted(need)] for s in basis]
                z = solve_columns(mat, rhs)
                if z is not None and all(0 <= x <= 1 for x in z):
                    witness = {classes[s][0]: x for s, x in zip(basis, z)}
                    break
            if witness is not None:
                break
        if witness is None:
            results["no_box0"] += len(primes)
        else:
            assert row_totals(w, d, witness) == row_totals(w, d, {m: 1, primes[0]: 1})
            assert set(witness.values()) == {Q(1, 2)}
            gap_centers.append(m)
            results["gap_SA2"] += len(primes)
    # All-composite references are their own witness. Two primes are
    # impossible to impersonate as every composite hits a forbidden row.
    results["integral0"] += math.comb(len(w)-len(primes), 2)
    results["no_box0"] += math.comb(len(primes), 2)
    assert sum(results.values()) == math.comb(len(w), 2)
    assert results["gap_SA2"] == {846: 3, 2010: 216, 2012: 72}[n]
    print(f"PAIR N={n} D={d} all={sum(results.values())} P={len(primes)} "
          f"centers={gap_centers} {dict(sorted(results.items()))}")
    return results["gap_SA2"]


def moments(k):
    """Core feasibility, PSD and a symmetric dual obstruction (no symmetry
    assumption on a competing primal solution)."""
    assert k % 2 == 1
    r = (k+1)//2
    a = Q(k, 2)
    mu = [Q(1)]
    for j in range(r):
        mu.append(mu[-1]*(a-j)/(k-j))
    # All signed square-free cylinder probabilities; zeros and repeated
    # literals collapse. Each multiplier containing complements expands
    # into positive monomials. Verify also the signed lifted equalities.
    checks = 0
    for size in range(r+1):
        for ones in range(size+1):
            zeros = size-ones
            val = sum((-1)**h*math.comb(zeros, h)*mu[ones+h] for h in range(zeros+1))
            assert val >= 0
            if size < r:
                plus = sum((-1)**h*math.comb(zeros, h)*mu[ones+1+h] for h in range(zeros+1))
                assert (ones-a)*val + (k-size)*plus == 0
            checks += math.comb(k, size)*math.comb(size, ones)
    # e_j sums all degree-j moments, not a symmetric ansatz. Summing
    # the lifted equations gives (j+1)e_{j+1}=(k/2-j)e_j. At k=1
    # e2 is identically 0 and already contradicts the forced value.
    e = Q(1)
    for j in range(r+1):
        assert e == math.comb(k, j)*mu[j]
        e *= (a-j)/(j+1)
    assert e < 0
    if k == 1:
        assert e == -Q(1, 8)
        return mu, checks, e, None, None
    neg = e / math.comb(k, r+1)
    assert neg == mu[-1]*(a-r)/(k-r)
    eig = Q(k, 4*(k-1))
    # Exact rank k-1 PSD factor: eig * (I - J/k)^2. The Schur
    # complement identity handles the constant coordinate as well.
    proj = [[Q(int(i == j)) - Q(1, k) for j in range(k)] for i in range(k)]
    for i in range(k):
        for j in range(k):
            cov = (mu[1] if i == j else mu[2])-mu[1]**2
            assert cov == eig*sum(x*y for x, y in zip(proj[i], proj[j]))
    return mu, checks, e, neg, eig


def certify(w, n, d, stars, label, p2_expected=None):
    """Project all feasible variables and lift the whole window back."""
    k = len(stars)
    assert d >= math.isqrt(3*n//4)
    assert len(set(stars)) == k
    single, multi, clean = incidence(w, d)
    assert all(m in clean for m in stars)
    owners = {p: i for i, m in enumerate(stars) for p in w[m]}
    S = set(owners)
    assert len(S) == 3*k
    primes = [m for m, fs in w.items() if len(fs) == 1]
    assert len(primes) >= k
    ref = dict.fromkeys(list(stars)+primes[:k], 1)
    b = row_totals(w, d, ref)
    assert b == tuple(2*k if i == 1 else int(i in S) for i in range(1, d+1))
    # Inspect every full-window column, including mu=+1 four-factor
    # composites. No untested deletions. Outside columns are killed
    # by C_q=0 or x|P=0, hence also in all squarefree lifted equalities.
    leaves = defaultdict(list)
    outside = prime_count = 0
    for m, fs in w.items():
        col = signature(fs, d)
        if len(fs) == 1:
            assert not col
            prime_count += 1
            continue
        if any(p <= d and p not in S for p in fs):
            assert any(b[q-1] == 0 for q in col)
            outside += 1
            continue
        assert col <= S
        # Coefficients after summing C_p (p in S) and subtracting C1.
        assert len(col)-1 == 2 * int(m in stars)
        if m in stars:
            assert col == set(fs)
        else:
            assert len(fs) == 2 and len(col) == 1
            leaves[next(iter(col))].append(m)
    assert set(leaves) == S
    assert all(leaves[p] == single[p] for p in S)
    assert {m for m, v in multi.items() if set(v) <= S} == set(stars)
    size = sum(len(a) for a in leaves.values())
    assert prime_count + outside + size + k == len(w)
    if p2_expected is not None:
        assert size == p2_expected
    # Expand *every* prime-free lifted row as an affine function of
    # z_s (center) and 1-z_s (one chosen leaf for each p).  Different
    # choices give identical rows.  The uniform average over choices
    # realizes strictly positive mass on every surviving column.
    reps = {p: leaves[p][0] for p in sorted(S)}
    trial = dict.fromkeys(stars, Q(1, 2))
    for p in S:
        trial.update(dict.fromkeys(leaves[p], Q(1, 2*len(leaves[p]))))
    assert all(0 < v <= 1 for v in trial.values())
    sums = [Q(0)] * (d+1)
    for m, v in trial.items():
        for h in [1, *signature(w[m], d)]:
            sums[h] += v
    assert tuple(sums[1:]) == b
    for h in range(1, d+1):
        coeff = [int(t % h == 0) for t in stars]
        const = -b[h-1]
        for p, m in reps.items():
            if m % h == 0:
                const += 1
                coeff[owners[p]] -= 1
        assert (const, coeff) == ((k, [-2]*k) if h == 1 else (0, [0]*k))
    # All 2^k binary center choices. At every uncovered leaf row one
    # of its full list must be chosen. Prime identities vary freely.
    counts = Counter()
    for z in itertools.product((0, 1), repeat=k):
        q = 2*sum(z)-k
        if q < 0:
            continue
        assignments = math.comb(prime_count, q)
        sol = {m: 1 for i, m in enumerate(stars) if z[i]}
        for p, i in owners.items():
            if not z[i]:
                assignments *= len(leaves[p])
                sol[reps[p]] = 1
        sol.update(dict.fromkeys(primes[:q], 1))
        assert row_totals(w, d, sol) == b
        counts[q] += assignments
    assert min(counts) == k % 2
    # C1-H1 counts twice the odd Omega mass. At most k nonprime odd
    # atoms survive; the reference has 2k. Hence prime mass >= k,
    # attained by the reference. This uses only H1 in addition to C.
    assert (b[0] - row_totals(w, 1, ref, True)[0]) == 4*k
    assert sum((len(w[m]) % 2) for m in trial) == k
    tower = ""
    if k % 2:
        mu, num, bad, neg, eig = moments(k)
        tower = (f" r*={(k+3)//2} SA_survive={(k+1)//2} signed_cylinders={num} "
                 f"forced_e={bad} Las1={'FAIL' if k==1 else 'PASS'} eig={eig}")
    print(f"CERT {label} N={n} D={d} W={len(w)} prime={prime_count} "
          f"excluded_Cq={outside} P2={size} centers={stars} extra_multi=0 "
          f"ILP={min(counts)} ILP_optima={counts[min(counts)]} H1_min={k}{tower}")
    if k >= 5:
        print(f"  ref_primes={primes[:k]} factors={[w[m] for m in stars]}")
        print(f"  (factor, count, representative)={[(p,len(leaves[p]),reps[p]) for p in sorted(S)]}")
    return len(clean)


def overlap_control():
    """Three genuine pairwise overlaps, one different prime per pair."""
    n, d, stars = 20136, 141, (5083, 7163, 13889)
    w = window(n)
    single, multi, clean = incidence(w, d)
    prim = [m for m, f in w.items() if len(f) == 1]
    ps = [set(w[t]) for t in stars]
    assert all(t in clean for t in stars)
    assert not set.intersection(*ps)
    assert all(len(u & v) == 1 for u, v in itertools.combinations(ps, 2))
    active = set.union(*ps)
    assert {m for m, f in multi.items() if set(f) <= active} == set(stars)
    # One distinct leaf per incidence, even when the factor is shared.
    bystar = [[] for _ in stars]
    for p in sorted(active):
        hits = [i for i, f in enumerate(ps) if p in f]
        assert len(single[p]) >= len(hits)
        for j, i in enumerate(hits):
            bystar[i].append(single[p][j])
    assert len(set(itertools.chain(*bystar))) == 9
    target = row_totals(w, d, dict.fromkeys(stars + tuple(prim[:3]), 1))
    for h in range(1, d+1):
        ns = [sum(m % h == 0 for m in group) for group in bystar]
        affine = [int(t % h == 0)-v for t, v in zip(stars, ns)]
        assert (sum(ns)-target[h-1], affine) == (
            (3, [-2]*3) if h == 1 else (0, [0]*3))
    # Independently of how the adversary distributes the 138 leaves,
    # sum of all active prime rows minus C1 yields exactly 2 sum z = 3.
    assert sum(target[p-1] for p in active)-target[0] == 3
    assert all(len(signature(w[m], d))-1 == 2*int(m in stars)
               for m in itertools.chain(stars, *(single[p] for p in active)))
    assert moments(3)[-1] == Q(3, 8)
    print(f"OVERLAP N={n} D={d} T={stars} ref_primes={prim[:3]} "
          f"all_P2={sum(len(single[p]) for p in active)} "
          f"SA2=PASS Las1=PASS SA3=FAIL chosen_leaves={bystar}")


def controls():
    for filename in ("short", "signed"):
        data = json.loads((EXAMPLES / f"{filename}.json").read_text(encoding="utf-8-sig"))
        n, d = data["N"], data["cutoff"]
        w = window(n, data["window"] == ["9/20", "1/2"])
        ref = dict.fromkeys(data["reference"], 1)
        solution = dict(data["weights"])
        assert len(solution) == len(data["weights"])
        assert set(ref) <= w.keys() and set(solution) <= w.keys()
        assert all(v == 1 and len(w[m]) > 1 for m, v in solution.items())
        assert not data["radius"] and not data["extra"]
        for signed in range(int(data["signed"])+1):
            assert row_totals(w, d, ref, signed) == row_totals(w, d, solution, signed)
        print(f"CONTROL {filename}.json N={n} W={len(w)} rows={d*(1+int(data['signed']))} "
              f"zero_prime_binary_support={len(solution)} survives_all_orders")
    for n in (846, 2012, 4014, 4016):
        w = window(n)
        pc = sum(len(fs) == 1 for fs in w.values())
        assert pc > 0
        # C1 alone fixes all coordinates. The complete reference attains it.
        assert len(w) - sum(len(fs) >= 2 for fs in w.values()) == pc
        print(f"FULL_REF N={n} W={len(w)} all_D>=1 box=ILP={pc} no_binary_zero")
    w = window(846, True)
    assert set(w) == {383, 385, 389, 403, 397, 407, 413, 415}
    assert all(m % 13 != 0 for m in w if m != 403)
    assert 403 % 13 == 0
    r = {383: 1, 385: 1}
    z = dict.fromkeys([385, 407, 413, 415], Q(1, 2))
    assert row_totals(w, 29, z) == row_totals(w, 29, r)
    assert row_totals(w, 35, z)[34] == Q(1, 2)
    assert row_totals(w, 35, r)[34] == 1
    mimic = row_totals(w, 29, {385: 1, 403: 1})
    needed = row_totals(w, 29, r)
    assert all(mimic[h-1] == needed[h-1] for h in (1, 5, 7, 11))
    assert mimic[12] != needed[12]
    print("CUT N=846 C13 kills 403 before 4-row core; C35 distinguishes 1/2 from 1")
    # Changing D on the same two-point reference can *restore* a
    # binary witness.  Recompute all rows, including any composite one.
    w = window(2010)
    for r in ({809: 1, 1001: 1}, {907: 1, 1001: 1}):
        assert set(r) <= w.keys()
        candidate = next((m for m, fs in w.items()
                          if len(fs) == 2 and signature(fs, 13) == {13}), None)
        assert candidate and 1309 in w
        assert row_totals(w, 13, r) == row_totals(w, 13, {candidate: 1, 1309: 1})
        print(f"CUT N=2010 ref={list(r)} D=13 zero_binary={[candidate,1309]} D=45 gap")


def main():
    print("Unsigned finite window audit; exact integer/Fraction checks, no LP tolerances")
    controls()
    overlap_control()
    for k in (1, 3, 5, 7, 9):
        mu, num, bad, neg, eig = moments(k)
        print(f"CORE k={k} mu={','.join(map(str,mu))} count={num} "
              f"r*={(k+3)//2} forced_e={bad} mean_bad_junta={neg} Schur={eig}")
        if k >= 3:
            assert neg == -Q(1, {3: 16, 5: 128, 7: 768, 9: 4096}[k])
    total = 0
    for n, d, stars, count, candidates, p2 in CASES:
        w = window(n, n == 846)
        assert len(w) == count
        assert certify(w, n, d, stars, "table", p2) == candidates
        if len(stars) == 1:
            total += pair_audit(n, d, w)
        if len(stars) == 2:
            best, nodes, success = star_search(w, d, 3)
            assert not success and len(best) == 2
            print(f"SEARCH N={n} D={d} nodes={nodes} max_k=2 exhaustive=True")
            certify(w, n, d, stars[:1], "odd-subcluster")
        if len(stars) == 3:
            npoint, p2min = {60668: (891, 205), 200002: (2666, 387),
                             200004: (6343, 848)}[n]
            wp = window(n, pointwise=True)
            assert len(wp) == npoint
            dm = math.isqrt(3*n//4)
            certify(wp, n, d, stars, "pointwise", p2)
            certify(w, n, dm, stars, "minimum", p2min)
            certify(wp, n, dm, stars, "pointwise+minimum")
    assert total == 291
    print(f"PAIR total unsigned 2-subset gaps={total}; article scan list not supplied")
    for n, d, stars, count, p2 in EXTRA:
        w = window(n)
        assert len(w) == count and d == math.isqrt(n)
        best, nodes, success = star_search(w, d, 5)
        assert success and best == stars
        print(f"SEARCH N={n} D={d} nodes={nodes} found_k=5 maximality_not_claimed")
        certify(w, n, d, stars, "new", p2)
    print("PASS exact finite checks. No asymptotic assertion.")


if __name__ == "__main__":
    SPF = sieve(max(row[0] for row in EXTRA))
    main()

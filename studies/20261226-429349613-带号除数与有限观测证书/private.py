"""Exact LPs for private witnesses, distance to the cone and paired observations.

Use --witnesses for sparse solutions, --resolve-distances to rebuild large LPs. Every minimum
requires both primal feasibility and dual bounds on all original columns.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import sys

SAMPLES = Path(__file__).resolve().with_name("samples.json")


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def sparse(values):
    return {k: str(v) for k, v in values.items() if v}


def log_result(label, **kwargs):
    if "--witnesses" not in sys.argv and ("primal" in kwargs or "dual" in kwargs):
        kwargs = {k:v for k,v in kwargs.items() if k not in {"primal","dual"}}
    print(label, json.dumps(kwargs, ensure_ascii=True, sort_keys=True,
                            separators=(",", ":"), default=str), flush=True)


# Integer dictionary simplex. A tableau row means sum row[j] x[j] = row[-1].
# Column -2, when present, is the positive objective scale. Artificial columns
# track the inverse basis even after phase I, giving exact dual multipliers.
def eliminate(row, pivot, col):
    if col not in row:
        return row
    a, b = pivot[col], row[col]
    g = gcd(a, b)
    a, b = a // g, b // g
    out = {j: a*x for j, x in row.items()}
    for j, x in pivot.items():
        t = out.get(j, 0) - b*x
        if t:
            out[j] = t
        else:
            out.pop(j, None)
    g = gcd(*out.values())
    return out if g <= 1 else {j: t//g for j, t in out.items()}


def simplex(equations, n, costs):
    """Solve min c*x for Ax=b and x>=0. Integer c, rational A and b."""
    scales, basis, tab = [], [], []
    for i, (r, b) in enumerate(equations):
        scale = (-1 if b < 0 else 1) * lcm(b.denominator, *(v.denominator for v in r.values()))
        scales.append(scale)
        row = {j: int(v*scale) for j, v in r.items() if v}
        if b:
            row[-1] = int(b*scale)
        basis.append(n+i)
        row[n+i] = 1
        tab.append(row)

    def pivot(i, col, cost=None):
        p = tab[i]
        if p[col] < 0:
            check(-1 not in p)
            tab[i] = p = {j: -x for j, x in p.items()}
        for j, r in enumerate(tab):
            if i != j and col in r:
                tab[j] = eliminate(r, p, col)
        basis[i] = col
        return cost if cost is None else eliminate(cost, p, col)

    def phase(cost):
        obj = {-2: 1, **cost}
        for j, r in zip(basis, tab):
            obj = eliminate(obj, r, j)
        seen, bland, pivots = set(), False, 0
        while True:
            key = tuple(basis)
            if key in seen:
                bland = True
            seen.add(key)
            entering = [j for j, c in obj.items() if 0 <= j < n and c < 0]
            if not entering:
                return obj, pivots
            col = min(entering) if bland else min(entering, key=lambda j: (obj[j], j))
            choices = [(Q(r.get(-1, 0), r[col]), basis[i], i)
                       for i, r in enumerate(tab) if r.get(col, 0) > 0]
            check(choices, "unbounded", col)
            _, _, i = min(choices)
            obj = pivot(i, col, obj)
            pivots += 1

    obj, a = phase(dict.fromkeys(basis, 1))
    check(obj.get(-1, 0) == 0, "infeasible", obj.get(-1, 0))
    for i, j in enumerate(basis):
        if j >= n:
            check(-1 not in tab[i])
            k = min((k for k in tab[i] if 0 <= k < n), default=None)
            if k is not None:
                pivot(i, k)
    obj, b = phase(costs)
    primal = {j: Q(r[-1], r[j]) for j, r in zip(basis, tab) if -1 in r}
    check(all(0 <= k < n and x > 0 for k, x in primal.items()), "primal basis")
    dual = [Q(-obj.get(n+i, 0)*s, obj[-2]) for i, s in enumerate(scales)]
    val = Q(-obj.get(-1, 0), obj[-2])
    check(sum(costs.get(j, 0)*x for j, x in primal.items()) == val)
    return primal, dual, val, (a, b)


def dot(row, weights):
    if len(weights) <= len(row):
        return sum(x*row.get(m, 0) for m, x in weights.items())
    return sum(v*weights.get(m, 0) for m, v in row.items())


def evaluate_dual(rows, y):
    lhs = defaultdict(int)
    for k, x in y.items():
        if x:
            for m, z in rows[k].items():
                lhs[m] += x*z
    return lhs


def certify(W, rows, b, eps, primal, dual, value, distance=False, hard=()):
    """Original columns, original units. No rounding or LP code in checker."""
    check(set(primal) <= set(W) and set(dual) <= set(rows))
    check(all(z >= 0 for z in primal.values()))
    prime_mass = sum(x for m, x in primal.items() if len(W[m]) == 1)
    check(prime_mass == (0 if distance else value))
    for k, row in rows.items():
        rate = (value if k not in hard else 0) if distance else eps.get(k, 0)
        check(abs(dot(row, primal) - b[k]) <= rate, "bad primal", k)
    lhs = evaluate_dual(rows, dual)
    for m, ps in W.items():
        if not distance:
            check(lhs[m] <= int(len(ps) == 1), "bad dual", m, lhs[m])
        elif len(ps) != 1:
            check(lhs[m] <= 0, "bad distance dual", m, lhs[m])
    if distance:
        check(sum(abs(x) for k, x in dual.items() if k not in hard) <= 1)
    check(sum(b[k]*x - eps.get(k, 0)*abs(x) for k, x in dual.items()) == value,
          "dual objective", value)


def large_distance(W, rows, ref, label, expected):
    """Replay a complete pair of rational certificates on the original matrix.

    The primal varies over every composite in W. The dual bound is checked on
    all composite columns, including points omitted from the displayed primal.
    """
    if "--resolve-distances" in sys.argv:
        optimize(W, rows, ref, distance=True, label=label, expected=expected)
        return
    table = json.loads(SAMPLES.with_name("radii.json").read_text(encoding="utf-8-sig"))
    data = table[label]
    check(set(data) == {"primal", "dual", "optimum"} and len(rows) == 561)
    check(data["optimum"] == str(expected))
    for group in ("primal", "dual"):
        check(all(isinstance(x, str) and str(Q(x)) == x for x in data[group].values()))
    check(all(str(int(m)) == m for m in data["primal"]))
    x = {int(m): Q(v) for m,v in data["primal"].items()}
    y = {r: Q(v) for r,v in data["dual"].items()}
    b = {r: dot(row, ref) for r,row in rows.items()}
    certify(W, rows, b, {}, x, y, expected, distance=True)
    log_result(label, optimum=expected, columns=len(W), rows=len(rows),
               primal=sparse(x), dual=sparse(y), objective="rho")


def optimize(W, rows, ref, *, eps=None, distance=False, hard=(), shift=None,
             label=None, expected=None):
    """All nonnegative weights allowed. Exact zero rows and identical variables
    are compressed by equivalence, then certificates lifted to full W."""
    eps, shift = eps or {}, shift or {}
    check(not (distance and eps))
    b = {k: dot(r, ref) + shift.get(k, 0) for k, r in rows.items()}
    allowed = {m for m, ps in W.items() if not distance or len(ps) > 1}
    inactive = {k for k, r in rows.items() if r and not b[k] and not eps.get(k, 0)
                and (not distance or k in hard) and min(r.values()) >= 1}
    for k in inactive:
        allowed.difference_update(rows[k])
    cols = {m: [] for m in sorted(allowed)}
    for k, r in rows.items():
        if k in inactive:
            continue
        for m, z in r.items():
            if m in cols and z:
                cols[m].append((k, z))
    classes = {}
    for m, col in cols.items():
        classes.setdefault((len(W[m]) == 1, tuple(col)), m)
    reps = list(classes.values())
    costs = ({len(reps): 1} if distance else
             {i: 1 for i, m in enumerate(reps) if len(W[m]) == 1})
    variables = len(reps) + int(distance)
    byrow = defaultdict(dict)
    for i, m in enumerate(reps):
        for k, v in cols[m]:
            byrow[k][i] = v
    equations, origin = [], []
    for k, r in byrow.items():
        if eps.get(k, 0) or (distance and k not in hard):
            for sign in (1, -1):
                rr = dict(r)
                if distance:
                    rr[len(reps)] = -sign
                rr[variables] = sign
                variables += 1
                equations.append((rr, b[k] + sign*eps.get(k, 0)))
                origin.append(k)
        else:
            equations.append((r, b[k]))
            origin.append(k)
    check(all(v == 0 or k in byrow for k, v in b.items()), "omitted nonzero row")
    x, y, value, iters = simplex(equations, variables, costs)
    w = {reps[j]: z for j, z in x.items() if j < len(reps)}
    dual = defaultdict(int)
    for k, z in zip(origin, y):
        dual[k] += z
    # Columns eliminated by a nonnegative zero-RHS row are exactly zero.
    # Subtract a nonnegative multiple of that row to restore every dual bound.
    lhs = evaluate_dual(rows, dual)
    for k in sorted(inactive):
        excess = max((lhs[m] - (0 if distance else int(len(W[m]) == 1))
                      for m in rows[k] if not distance or len(W[m]) > 1), default=0)
        if excess > 0:
            dual[k] -= excess
            for m, z in rows[k].items():
                lhs[m] -= excess*z
    dual = {k: z for k, z in dual.items() if z}
    certify(W, rows, b, eps, w, dual, value, distance, hard)
    if expected is not None:
        check(value == expected, label, value, expected)
    if label:
        log_result(label, objective="rho" if distance else "min_P",
                   columns=len(W), rows=len(rows), surviving=len(allowed),
                   classes=len(reps), pivots=iters, optimum=value,
                   mass=sum(w.values()), primal=sparse(w), dual=sparse(dual),
                   shift=sparse(shift), eps=sparse(eps), hard=list(hard))
    return value, w, dual


# Arithmetic support and input rows.
def sieve(n):
    sp = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if sp[p] == p:
            for t in range(p*p, n+1, p):
                if sp[t] == t:
                    sp[t] = p
    return sp


def factor(m, sp):
    fs = []
    while m > 1:
        p = sp[m]
        fs.append(p)
        m //= p
    return tuple(fs)


def eligible(n, a=Q(1, 4), b=Q(3, 4)):
    sp = sieve(n)
    W = {}
    for m in range(int(a*n)+1, int(b*n)+1):
        if m >= b*n or n-m < 2 or sp[n-m] != n-m or sp[m]**5 <= n:
            continue
        ps = factor(m, sp)
        if len(ps) == len(set(ps)):
            W[m] = ps
    log_result(f"W{n}", layers=sorted(Counter(map(len, W.values())).items()),
               N=n, support=len(W), window=[a, b], rough="min(q)^5>N")
    return W


def fixture(name):
    return json.loads(SAMPLES.read_text(encoding="utf-8-sig"))[name]


def indicators(W, family="OE", limit=280):
    rows = {f"{prefix}{d}": {} for d in range(1, limit+1) for prefix in family}
    for m, ps in W.items():
        for r in range(len(ps)+1):
            for a in combinations(ps, r):
                d = prod(a)
                if d <= limit:
                    for prefix in family:
                        val = {"C": 1, "H": (-1)**len(ps),
                               "O": len(ps) % 2, "E": 1-len(ps) % 2}[prefix]
                        if val:
                            rows[f"{prefix}{d}"][m] = val
    return rows


def row(W, f):
    return {m: x for m, ps in W.items() if (x := f(m, ps))}


def subomega(m, ps):
    return sum(q*q <= m for q in ps)


def subpair(m, ps):
    return sum((p*q)**2 <= m for p, q in combinations(ps, 2))


def unit(ref):
    values = dict.fromkeys(ref, 1)
    check(len(values) == len(ref))
    return values


def subset(rows, keys):
    return {k: rows[k] for k in keys}


def remove(rows, key):
    return {k: r for k, r in rows.items() if k != key}


def setup60666():
    data = fixture("signed")
    check((data["N"], data["cutoff"], data["window"]) == (60666, 280, ["1/4", "3/4"]))
    W, R = eligible(60666), unit(data["reference"])
    check(len(W) == 1787 and set(R) <= set(W) and len(R) == 20)
    oe = indicators(W)
    oe["omega"] = row(W, subomega)
    return W, R, oe


def compact60666(oe):
    return subset(oe, ["O1", "E1", "O143", "O187", "O209", "omega"])


# No logarithm library.  2*atanh(z) = log((1+z)/(1-z)).
# 0 <= z <= 1/3 after binary normalization. Floor every retained term,
# bound its rounding error by one unit and the omitted tail geometrically.
SCALE = 10**25


def series(a, b, terms=26):
    check(0 <= 3*a <= b)
    x, y, lower = a, b, 0
    for j in range(terms):
        lower += (2*SCALE*x)//((2*j+1)*y)
        x *= a*a
        y *= b*b
    num = 2*SCALE*x*b*b
    den = (2*terms+1)*y*(b*b-a*a)
    return lower, lower + terms + (num+den-1)//den


LOG2 = series(1, 3)


@cache
def log_bounds(m):
    k = m.bit_length()-1
    lo, hi = series(m-(1<<k), m+(1<<k))
    return lo+k*LOG2[0], hi+k*LOG2[1]


def log_rows(W, scale):
    s, p = {}, {}
    for m, ps in W.items():
        if len(ps) == 1:
            continue
        def nearest(numerators):
            lo, hi = log_bounds(m)
            d = len(numerators)
            bounds = [log_bounds(t) for t in numerators]
            den_lo, den_hi = lo**d, hi**d
            left = (2*scale*prod(v[0] for v in bounds)+den_hi)//(2*den_hi)
            right = (2*scale*prod(v[1] for v in bounds)+den_lo)//(2*den_lo)
            check(left == right, "rounding not certified", m)
            return left
        s[m] = nearest([prod(q for q in ps if q*q <= m)])
        p[m] = nearest([m//q for q in ps])
    return {"s1": s, "Pm": p}


def audit_logs(W, R, base):
    # A true match implies |z*w - z*R| <= 20 for z=nearest_integer(D*f),
    # since both masses are 20. Shift by 21 either way, then interpolate
    # two solutions of opposite signs for a certified upper bound.
    paper = {"s1": Q(277, 922), "Pm": Q(217, 249)}
    high = 10**14
    for D in (1000, high):
        for k, obs in log_rows(W, D).items():
            rows = {**base, k: obs}
            if D == 1000:
                optimize(W, rows, R, label=f"rounded_{k}_{D}", expected=paper[k])
                continue
            check(len(R) == 20 and "O1" in base and "E1" in base)
            low, w0, _ = optimize(W, rows, R, eps={k: 20}, label=f"lower_{k}_{D}")
            upper = []
            for h in (-21, 21):
                objective, w, _ = optimize(W, rows, R, shift={k: h}, label=f"upper_{k}_{D}_{h:+}")
                check(sum(w.values()) == sum(w0.values()) == len(R))
                upper.append(objective)
            hi = max(upper)
            check(paper[k] < low <= hi and hi-low < Q(1, 10**11))
            digits = 10**12
            expected = {"s1": (302529679442, 302529679443),
                        "Pm": (875161413196, 875161413199)}
            check(((low*digits)//1, -((-hi*digits)//1)) == expected[k])
            log_result(f"bounds_{k}", rounded_1_over_1000=paper[k], lo=low, hi=hi,
                       real_lo_outward_trillionths=(low*digits)//1,
                       real_hi_outward_trillionths=-((-hi*digits)//1),
                       excludes_claim=paper[k] < low,
                       domain="upper bound is for real nonnegative weights")


def private_check(W, S, R, given, eps=None, *, label):
    eps = eps or {}
    check(set(given) == set(S))
    for k, w in given.items():
        check(set(w) <= set(W) and all(z >= 0 for z in w.values()))
        check(all(len(W[m]) > 1 for m in w))
        errs = {t: abs(dot(r, w)-dot(r, R)) for t, r in S.items()}
        check({t for t in S if errs[t] > eps.get(t, 0)} == {k}, k, errs)
        log_result(label+"_"+k, primal=sparse(w), mass=sum(w.values()),
                   violation=errs[k], eps=eps.get(k, 0), mass_fixed=(sum(w.values()) == len(R)))


def all_subsets(W, S, R, eps, label):
    # Any two points with equal full vectors and equal cost are equivalent
    # under every subset. Check the 64 LPs, not merely the submitted dual.
    counts = Counter()
    positive = []
    for r in range(len(S)+1):
        for keys in combinations(S, r):
            v, _, _ = optimize(W, subset(S, keys), R, eps=eps)
            counts[str(v)] += 1
            if v:
                positive.append(keys)
    check(positive == [tuple(S)])
    log_result(label, subproblems=sum(counts.values()), histogram=dict(counts),
               only_positive_subset=positive[0])


def test846():
    dual_data, short_data = fixture("dual"), fixture("short")
    W = eligible(846, Q(9, 20), Q(1, 2))
    R = unit(dual_data["reference"])
    check(len(W) == 8 and set(R) == {385, 389, 397} and set(R) <= set(W))
    rows = indicators(W, "C", 29)
    rows["C35"] = row(W, lambda m, ps: int(m % 35 == 0))
    S = {k: r for k, r in rows.items() if r}
    given = {"C1": {385: 1}, "C5": {415: 2, 385: 1}, "C7": {413: 2, 385: 1},
             "C11": {407: 2, 385: 1}, "C13": {403: 2, 385: 1},
             "C35": {415: 1, 413: 1, 407: 1}}
    check(given["C35"] == dict(short_data["weights"]))
    y = dual_data["minorant"]
    check(len(rows) == 30 and len(S) == 6 and
          set(y)-set(S) == {"C2", "C3", "C17", "C19"})
    lower = sum(t*dot(rows[k], R) - abs(t)*Q(dual_data["radius"].get(k, 0))
                for k, t in y.items())
    check(lower == Q(1, 2))
    dual_lhs = evaluate_dual(rows, y)
    check(all(dual_lhs[m] <= int(len(ps) == 1) for m, ps in W.items()))
    log_result("846_input", support=W, rows=len(rows), nonzero_rows=list(S),
               handwritten_bound=lower, handwritten_zero_rows=sorted(set(y)-set(S)))
    for radius in (0, Q(1, 2), 1, Q(3, 2)):
        eps = {"C35": radius}
        v = max(0, 2-2*radius)
        tag = f"846_r{radius}"
        optimize(W, rows, R, eps=eps, label=tag, expected=v)
        if not v:
            continue
        private_check(W, S, R, given, eps, label=tag+"_given")
        all_subsets(W, S, R, eps, tag+"_subsets")
        for k in S:
            optimize(W, remove(rows, k), R, eps=eps, label=tag+"_drop_"+k, expected=0)
        # Separately enforcing sum w=3 makes C1 redundant.
        optimize(W, {**remove(rows, "C1"), "M": unit(W)}, R, eps=eps,
                 label=tag+"_fixed_mass_drop_C1", expected=v)


def test20136():
    W = eligible(20136)
    B = unit([5059, 5083, 5353, 5423, 5767, 5893, 6919, 8437, 8987, 10127,
              11609, 6049, 6103, 6107, 6127, 6169])
    check(set(B) <= set(W) and len(W) == 669)
    for basis, rho in (("OE", Q(3, 5)), ("CH", Q(3, 4))):
        S = {**indicators(W, basis, 1), "omega": row(W, subomega)}
        for sample, R, want in (("B", B, 1), ("W", unit(W), 328)):
            label = "20136_"+basis+"_"+sample
            _, _, y = optimize(W, S, R, label=label, expected=want)
            lhs = evaluate_dual(S, y)
            check(all(lhs[m] == int(len(ps) == 1) for m, ps in W.items()))
            optimize(W, S, R, distance=True, label=label+"_rho", expected=want*rho)


def test60666(W, R, oe):
    S = compact60666(oe)
    check(list(dot(r, R) for r in S.values()) == [10, 10, 3, 0, 0, 35])
    given = {
        "O1": {15347: 10, 16159: 3, 15433: Q(16, 3)},
        "E1": {15433: 7, 16159: 3, 15347: 5},
        "O143": {15433: 5, 21307: 5, 15347: 10},
        "O187": {15433: 5, 36839: 2, 21307: 3, 15347: 10},
        "O209": {15433: 5, 44099: 2, 21307: 3, 15347: 10},
        "omega": {15433: 7, 15347: 10, 16159: 3},
    }
    private_check(W, S, R, given, label="60666_given")
    # R with its single prime removed is even binary and fails only O1
    # in all 561 OE rows: no prime has a non-trivial divisor <=280 here.
    binary = remove(R, 15227)
    integral = {15347: 10, 15433: 6, 16159: 1, 21307: 2}
    for variant, w, rows in (("integer4", integral, S), ("binary19", binary, oe)):
        check(all(m in W and len(W[m]) > 1 and type(t) is int and t > 0 for m, t in w.items()))
        check([k for k, r in rows.items() if dot(r, w) != dot(r, R)] == ["O1"])
        log_result("60666_drop_O1_"+variant, primal=sparse(w), rows=len(rows)-1,
                   mass=sum(w.values()), min_P=0)

    # Any integral solution of S\O1 has E1=10, so 10 units from semiprimes.
    # Write a,b for O143 columns with omega=2,3 and c for other triples.
    types = Counter(tuple(r.get(m, 0) for r in S.values()) for m, ps in W.items()
                    if len(ps) > 1 and m not in S["O187"] and m not in S["O209"])
    check(set(types) == {(0, 1, 0, 0, 0, 1), (1, 0, 0, 0, 0, 3),
                         (1, 0, 1, 0, 0, 2), (1, 0, 1, 0, 0, 3)})
    triples = [(a, 3-a, c) for a in range(4) for c in range(9)
               if 2*a + 3*(3-a+c) == 25]
    check(triples == [(2, 1, 6)])
    log_result("60666_drop_O1_integrality", profiles=sorted(types.items()),
               unique_integral_counts=triples, minimum_integer_support=4,
               three_point_example_denominator=3)
    all_subsets(W, S, R, {}, "60666_S_subsets")
    v = Q(2, 3)
    fixed = {**S, "M": unit(W)}
    for name, t, expected, rho in (
        ("S", S, [0]*6, Q(1, 4)),
        ("fixed_mass_S", fixed, [v, v, 0, 0, 0, 0], Q(1, 3)),
        ("OE561", oe, [0, v, Q(1, 2), v, v, 0], Q(1, 4)),
    ):
        tag = "60666_"+name
        optimize(W, t, R, label=tag, expected=v)
        for k, target in zip(S, expected, strict=True):
            optimize(W, remove(t, k), R, label=tag+"_drop_"+k, expected=target)
        if name == "OE561":
            large_distance(W, t, R, tag+"_rho", rho)
        else:
            optimize(W, t, R, distance=True, hard=("M",) if "M" in t else (),
                     label=tag+"_rho", expected=rho)
    # The IP-19 zero-prime witness still attains zero before augmentation.
    B = dict(fixture("signed")["weights"])
    check(all(m in W and len(W[m]) > 1 and x == 1 for m, x in B.items()))
    check(all(dot(r, B) == dot(r, R) for r in remove(oe, "omega").values()))
    check((dot(oe["omega"], R), dot(oe["omega"], B)) == (35, 37))
    log_result("60666_unaugmented", rows=560, B=sparse(B), omega_R=35, omega_B=37)



def check_fixed_pair_rows():
    """Dynamic half-divisor identity and fixed-window lower bounds.

    The variable omega counts prime factors up to sqrt(m). An eligible pair
    row in the fixed variant must use the global fifth-root cutoff.
    """
    known = [
        # N, expected prime count, eligible pair products, three times bound
        (846, 30, [], 90), (2010, 72, [], 216), (4014, 104, [], 312),
        (10002, 180, [77], 539), (20136, 328, [], 984),
        (40014, 644, [], 1932), (60666, 762, [143, 187, 209], 2270),
        (100002, 1316, [143, 187, 209, 221, 247, 253], 3902),
    ]

    def fixed(n):
        D = isqrt(3*n//4)
        sp = sieve(D)
        primes = [p for p in range(2, D+1)
                  if sp[p] == p and p**5 > n and n % p]
        return sorted(p*q for p, q in combinations(primes, 2) if p*q <= D)

    for n, pc, expected, lb in known:
        W = eligible(n)
        pq = fixed(n)
        check(pq == expected)
        total = 0
        for m, ps in W.items():
            odd, prime = len(ps) % 2, int(len(ps) == 1)
            short, pairs = subomega(m, ps), subpair(m, ps)
            # The complete dynamic identity holds on the squarefree support.
            dynamic = 3*odd + (1-odd) - short - odd*pairs
            check(dynamic == 3*(prime-int(len(ps) == 4)), n, m)
            fixed_count = odd*sum(m % d == 0 for d in pq)
            value = 3*odd + (1-odd) - short - fixed_count
            check(value <= dynamic, n, m)
            total += value
            # Recompute the unsigned half-Mobius row directly from divisors.
            mob = sum((-1)**j for j in range(len(ps)+1)
                      for terms in combinations(ps,j) if prod(terms)**2 < m)
            check(mob == 1-short+pairs)
            check(2*odd + mob - 2*fixed_count <= 3*prime, n, m)
        check(total == lb and sum(len(ps) == 1 for ps in W.values()) == pc)
        den_oe, den_ch = 3, 6 if pq else 3
        check(den_oe.bit_length() == 2 and den_ch.bit_length() == 2+bool(pq))
        log_result(f"fixed_{n}", pair_rows=pq, value=Q(total,3), primes=pc,
                   explicit_norm_OE=Q(5+len(pq),3), explicit_norm_CH=Q(4+len(pq),3),
                   denominator_bits_OE=den_oe.bit_length(), denominator_bits_CH=den_ch.bit_length())

    # A local fifth-root test alone cannot justify the global row filter.
    n, m = 3126, 1295
    sp = sieve(n)
    ps = factor(m,sp)
    check(ps == (5,7,37) and ps[0]**5 > m and ps[0]**5 <= n)
    check(n < 4*m < 3*n and sp[n-m] == n-m and gcd(m,n) == 1)
    check(subpair(m,ps) == 1 and subomega(m,ps) == 2)
    check(3-subomega(m,ps)-sum(m%d==0 for d in fixed(n)) == 1)
    log_result("local_fifth_root_failure", N=n, m=m, factors=ps, fixed_bound=Q(1,3))


def supporting_cases(W,R,oe):
    half = {m: ps for m, ps in W.items() if 2*m < 60666}
    check(len(half) == 873)
    for D, value in [(140,Q(3,4)),(220,1)]:
        optimize(half, indicators(half,"OE",D), R, expected=value, label=f"lower_half_{D}")
    unsigned = {**indicators(W,"C",280),"omega":oe["omega"]}
    optimize(W, unsigned, R, expected=0, label="unsigned_with_omega")


def test_tournament(W, R, oe):
    base = remove(oe, "omega")
    n = 60666
    def carry(m, ps):
        total = 0
        for p in ps:
            pk = p*p
            while pk <= n:
                total += n//pk - m//pk - (n-m)//pk
                pk *= p
        return total

    def joint(c):
        return lambda m, ps: int(all(pow(t, (p-1)//2, p) == 1
                                     for p in ps for t in (431, c)))

    # The first 10 of 12 have exact rational entries. Scaling m/N to m is
    # allowed at zero radius only. s1 and Pm are treated separately above.
    features = [
        ("O281", lambda m, ps: int(m % 281 == 0 and len(ps) % 2), 0),
        ("mod4", lambda m, ps: int(m % 4 == 1), 0),
        ("carry", carry, 0),
        ("J431_823", joint(823), 0),
        ("V", subpair, Q(1, 3)),
        ("lower_half", lambda m, ps: int(2*m < n), 1),
        ("position", lambda m, ps: Q(m, n), Q(64093, 90349)),
        ("J431_1871", joint(1871), 1),
        ("M_mobius", lambda m, ps: 1-subomega(m, ps)+subpair(m, ps), Q(1, 3)),
        ("omega", subomega, Q(2, 3)),
    ]
    for name, f, expected in features:
        S = {**base, name: row(W, f)}
        optimize(W, S, R, label="contest_"+name, expected=expected)
        if name in ("J431_1871", "M_mobius"):
            rho = Q(1,7) if name == "J431_1871" else Q(1,9)
            large_distance(W, S, R, "rho_"+name, rho)
    audit_logs(W, R, base)


def test_lemmas():
    n = 200002
    sp = sieve(n)
    count1, count2, count3 = 0, 0, 0
    types = Counter()
    for m in range(2, n+1):
        ps = factor(m, sp)
        if len(set(ps)) != len(ps):
            continue
        prime = int(len(ps) == 1)
        if ps[0]**5 > m and len(ps) % 2:
            check(3*prime + subomega(m, ps)+subpair(m, ps) == 3, "L1", m)
            count1 += 1
        if ps[0]**4 > m:
            a = sum(q**3 <= m for q in ps)
            b = sum(q**3 > m and q*q <= m for q in ps)
            types[a, b] += 1
            check((1-a)*(1-b) == prime and a*b == 2*int(len(ps) == 3), "L2", m)
            count2 += 1
    check(count1 == 22554)
    check(count2 == 36678 and set(types) == {(0, 0), (1, 0), (0, 1), (1, 2), (2, 1)})
    # L3: work on the discrete box from the cited source, not all Q^2.
    def cubic(k, x, y):
        return -Q(1, k)*(x-1)*(y-1)*(x+y-k)
    for k in range(2, 5):
        for x, y in product(range(k+1), repeat=2):
            check(cubic(k, x, y) <= int(x == y == 0))
            count3 += 1
        check(cubic(k, 0, k+1) == 1)
        check(cubic(k, 0, Q(1, 2)) > 0)
    check(count3 == 50 and cubic(5, 2, 2) == Q(1, 5))
    log_result("finite_L1_L2_L3", cap=n, L1=count1, L2=count2, L2_states=sorted(types.items()),
               L3=count3, K5_2_2=cubic(5, 2, 2), K4_0_5=cubic(4, 0, 5),
               K4_0_half=cubic(4, 0, Q(1, 2)))



def least_cardinality(W, R, oe):
    """Determine the shortest positive subset of the unnormalised 561 OE rows."""
    B = dict(fixture("signed")["weights"])
    # Missing O1: R without its prime. Missing omega: the old binary B.
    for k, witness in (("O1", remove(R, 15227)), ("omega", B)):
        check(all(len(W[m]) > 1 and v == 1 for m, v in witness.items()))
        check({j for j, r in oe.items() if dot(r, witness) != dot(r, R)} == {k})
    # Missing E1: among at most three other E rows each hits at most one
    # semiprime in B. Delete any two unhit ones; omega falls from 37 to 35.
    E = {m for m in B if len(W[m]) == 2}
    check(len(E) == 10 and all(oe["omega"][m] == 1 for m in E))
    check(max(len(E & r.keys()) for k, r in oe.items()
              if k.startswith("E") and k != "E1") == 1)
    check(dot(oe["omega"], B)-dot(oe["omega"], R) == 2)
    check(all(not E & r.keys() for k, r in oe.items() if k.startswith("O")))
    # Only two slots remain. Keep the even part of R verbatim. Five triples
    # of subomega 2 and five of subomega 3 give the required O1 and omega.
    # Search for exact integer zero-prime witnesses, then LP-test exceptions.
    odds = [k for k, r in oe.items() if k.startswith("O") and k != "O1" and r]
    even = {m: 1 for m in R if len(W[m]) == 2}
    triples = {d: [m for m, ps in W.items() if len(ps) == 3 and subomega(m, ps) == d]
               for d in (2, 3)}
    check(len(even) == 10 and len(odds) == 53)
    def sums(keys, points):
        representatives = {tuple(oe[k].get(m, 0) for k in keys): m for m in points}
        table = {(0,)*len(keys): ()}
        for _ in range(5):
            table = {tuple(a+b for a, b in zip(u, v)): p+(m,)
                     for u, p in table.items() for v, m in representatives.items()}
        return table
    survivors, covered = [], Counter()
    for size in range(3):
        for keys in combinations(odds, size):
            x = sums(keys, triples[2])
            y = sums(keys, triples[3])
            b = tuple(dot(oe[k], R) for k in keys)
            for u, points in x.items():
                v = tuple(a-c for a, c in zip(b, u))
                if v in y:
                    w = even | dict(Counter(points+y[v]))
                    check(all(dot(oe[k], w) == dot(oe[k], R)
                              for k in ("O1", "E1", "omega", *keys)))
                    check(all(len(W[m]) > 1 for m in w))
                    check({m: w[m] for m in w if len(W[m]) == 2} == even)
                    covered[size] += 1
                    break
            else:
                survivors.append(keys)
    check(survivors == [("O11", "O253")] and covered == {0: 1, 1: 53, 2: 1377})
    S5 = subset(oe, ["O1", "E1", "O11", "O253", "omega"])
    log_result("60666_cardinality", tested_active_odd_rows=len(odds),
               integer_zero_tests=sorted(covered.items()), only_exception=survivors,
               minimum_size_positive=5, minimum_size_for_two_thirds=6)
    optimize(W, S5, R, label="60666_S5", expected=Q(1, 3))
    optimize(W, S5, R, distance=True, label="60666_S5_rho", expected=Q(1, 7))
    for k in S5:
        optimize(W, remove(S5, k), R, label="60666_S5_drop_"+k, expected=0)


def main():
    test846()
    test20136()
    W, R, oe = setup60666()
    test60666(W, R, oe)
    least_cardinality(W, R, oe)
    supporting_cases(W, R, oe)
    check_fixed_pair_rows()
    test_tournament(W, R, oe)
    ch = {**indicators(W, "CH"), "omega": oe["omega"]}
    large_distance(W, ch, R, "60666_CH561_rho", Q(2, 7))
    test_lemmas()
    print("PASS finite primal/dual and interval audit; no Lean or asymptotic claim.")


if __name__ == "__main__":
    main()

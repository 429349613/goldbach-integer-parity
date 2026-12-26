"""IP-19/22 finite-mass audit at fixed support.

Default replay checks the saved LP certificates with the standard library.
Use --solve to search for new witnesses (SciPy), without changing the saved data.

HiGHS proposes primal and dual multipliers only. All checks after reconstruction
use exact arithmetic, including the inequality at *every* eligible point.
No reliance on the primal witnesses in signed.json or check_parity_scout.py.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json
from math import isqrt, prod
import os
from pathlib import Path

DIR = Path(__file__).resolve().parent
ROOT = DIR.parents[2]
RAW = ROOT / ".agents/skills/integer-goldbach-parity/examples/signed.json"
FILE = DIR / "color_lp.json"
N0 = 60666


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def candidates(n, a):
    """Complete open (1/a,1-1/a) window, a=4 excludes repeated factors."""
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for v in range(p*p, n + 1, p):
                if spf[v] == v:
                    spf[v] = p
    out = {}
    for m in range(n//a + 1, ((a - 1)*n - 1)//a + 1):
        if spf[n - m] != n - m or spf[m]**5 <= n:
            continue
        v, fac = m, []
        while v > 1:
            fac.append(spf[v])
            v //= spf[v]
        if a == 4 and len(set(fac)) != len(fac):
            continue
        require(n < a*m < (a-1)*n and prod(fac) == m and len(fac) <= 4,
                ("support", n, m, fac))
        out[m] = tuple(fac)
    qs = [q for q in range(2, isqrt((a-1)*n//a) + 1)
          if spf[q] == q and q**5 > n]
    return out, qs


def dot(row, weights):
    return sum((row[m]*v for m, v in weights.items() if m in row), F(0))


@dataclass(frozen=True)
class Row:
    tag: str
    vec: dict
    sense: str
    rhs: F

    def adjust(self, change):
        return Row(self.tag, self.vec, self.sense, self.rhs + change)


def prepare(form, weights, sense="="):
    return [Row(tag, vec, sense, dot(vec, weights)) for tag, vec in form.items()]


def primal_dual_search(points, rows, cost):
    # Solver success and floating-point values alone are never accepted.
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"
    from scipy.sparse import csr_matrix
    from scipy.optimize import linprog
    index = {m: i for i, m in enumerate(points)}
    eql = [r for r in rows if r.sense == "="]
    upper = [r for r in rows if r.sense != "="]

    def matrix(block):
        if not block:
            return None, None
        values, columns, offsets, rhs = [], [], [0], []
        for r in block:
            z = -1 if r.sense == ">=" else 1
            for m, v in r.vec.items():
                values.append(z*v)
                columns.append(index[m])
            offsets.append(len(columns))
            rhs.append(float(z*r.rhs))
        return csr_matrix((values, columns, offsets), shape=(len(block), len(points))), rhs

    eq, eqb = matrix(eql)
    ub, ubb = matrix(upper)
    res = linprog([cost.get(m, 0) for m in points], A_eq=eq, b_eq=eqb,
                  A_ub=ub, b_ub=ubb, bounds=(0, None), method="highs-ds",
                  options={"primal_feasibility_tolerance": 1e-9,
                           "dual_feasibility_tolerance": 1e-9})
    require(res.success, res.message)

    def recover(values):
        out = {}
        for key, item in values:
            q = F(float(item)).limit_denominator(100000)
            if q:
                out[str(key)] = str(q)
        return out
    x = recover(zip(points, res.x, strict=True))
    y = recover([(r.tag, v) for r, v in zip(eql, res.eqlin.marginals, strict=True)]
                + [(r.tag, -v if r.sense == ">=" else v)
                   for r, v in zip(upper, res.ineqlin.marginals, strict=True)])
    return {"x": x, "y": y}


def certify(case, data, points, rows, cost):
    """Check x>=0, row feasibility, y signs, A^t y<=cost and exact zero gap."""
    x = {int(k): F(v) for k, v in data["x"].items()}
    y = {k: F(v) for k, v in data["y"].items()}
    require(set(x) <= set(points) and all(v >= 0 for v in x.values()), (case, "support"))
    names = {r.tag for r in rows}
    require(len(names) == len(rows) and set(y) <= names, (case, "rows"))
    bound = dict.fromkeys(points, 0)
    lower = F()
    for r in rows:
        lhs, rhs, u = dot(r.vec, x), r.rhs, y.get(r.tag, 0)
        ok = {"=": lhs == rhs, ">=": lhs >= rhs and u >= 0,
              "<=": lhs <= rhs and u <= 0}[r.sense]
        require(ok, (case, r.tag, lhs, r.sense, rhs, u))
        if u:
            lower += u*rhs
            for m, a in r.vec.items():
                bound[m] += a*u
    for m, lhs in bound.items():
        require(lhs <= cost.get(m, 0), (case, "dual", m, lhs, cost.get(m, 0)))
    upper = dot(cost, x)
    require(lower == upper, (case, "gap", lower, upper))
    return lower


class Run:
    def __init__(self, replay):
        self.replay = replay
        self.data = json.loads(FILE.read_text(encoding="utf8")) if replay else {}
        self.values = {}
        self.ncols = self.nrows = 0

    def solve(self, case, points, rows, cost, verbose=True):
        require(case not in self.values, ("duplicate", case))
        if not self.replay:
            self.data[case] = primal_dual_search(points, rows, cost)
        data = self.data[case]
        value = certify(case, data, points, rows, cost)
        self.ncols += len(points)
        self.nrows += len(rows)
        self.values[case] = value
        if verbose:
            print(f"{case:41s} rows={len(rows):3d} vars={len(points):5d} "
                  f"opt={value} nnz(x,y)={len(data['x'])},{len(data['y'])}")
        return value


def indicator(points, predicate):
    return {m: 1 for m, f in points.items() if predicate(m, f)}


def short(points):
    result = {}
    for d in range(1, 281):
        c = {m: 1 for m in points if m % d == 0}
        result[f"C{d}"] = c
        result[f"H{d}"] = {m: (-1)**len(points[m]) for m in c}
    return result


def jacobi_forms(points, c):
    # Compute (b/q), never (q/b). A zero symbol has its own bin.
    pairs = (431, c)
    symbols = {}
    for q in {q for f in points.values() for q in f}:
        symbols[q] = tuple(0 if b % q == 0 else
                           1 if pow(b, (q-1)//2, q) == 1 else -1 for b in pairs)
    singles = {f"L{b}": indicator(points, lambda m, f:
                                  all(symbols[q][i] == 1 for q in f))
               for i, b in enumerate(pairs)}
    hist = {f"A{c}[{i},{j}]": {} for i, j in product((1, -1, 0), repeat=2)}
    joint = {}
    for m, f in points.items():
        i, j = (prod(symbols[q][k] for q in f) for k in range(2))
        hist[f"A{c}[{i},{j}]"][m] = 1
        if all(m in s for s in singles.values()):
            joint[m] = 1
    return singles, hist, {f"J{c}": joint}


def color(points, qs):
    # The full unit group mod 3. Do not impose minimality on a qD row.
    homog = indicator(points, lambda m, f: len({p % 3 for p in f}) == 1)
    ordinary = {f"Cq{q}": {} for q in qs}
    bonded = {f"B{q}": {} for q in qs}
    for m, f in points.items():
        require(m % 3 != 0, ("non-unit", m))
        for q in sorted(set(f)):
            if f"Cq{q}" not in ordinary:
                continue
            ordinary[f"Cq{q}"][m] = 1
            if (m//q) % 3 in {pow(q, i, 3) for i in (1, 2, 3)}:
                bonded[f"B{q}"][m] = 1
        if m in homog and len(f) > 1:
            require(m in bonded[f"B{f[0]}"], ("uncovered", m))
    return ordinary, bonded, {"Hcolor": homog}


def signed_audit(run):
    data = json.loads(RAW.read_text(encoding="utf8"))
    require((data["N"], data["window"], data["cutoff"], data["signed"], data["radius"],
             data["extra"]) == (N0, ["1/4", "3/4"], 280, True, {}, []), "input")
    pts, qs = candidates(N0, 4)
    counts = Counter(map(len, pts.values()))
    require(counts == {1: 762, 2: 867, 3: 158}, counts)
    R = dict.fromkeys(data["reference"], 1)
    W = dict.fromkeys(pts, 1)
    require(len(R) == 20 and R.keys() <= pts.keys(), "R")
    prime = indicator(pts, lambda m, f: len(f) == 1)
    require(set(prime) & set(R) == {15227}, "R prime")
    old = short(pts)
    _, bonded, h = color(pts, qs)
    # Pointwise proof using only allowed rows. Use O_d=(C_d-H_d)/2.
    visible = sorted({q for f in pts.values() for q in f if q <= 280}
                     - {229, 241, 263})
    def short_cost(m):
        f = pts[m]
        return (len(f) % 2)*sum(q in f for q in visible)
    for m, f in pts.items():
        odd = len(f) % 2
        s = short_cost(m)
        t = int(m % 143 == 0)*odd
        rhs = 3*odd - s - t
        require(rhs <= 3*prime.get(m, 0), ("short bound", m))
        rhs += int(m % 163 == 0)*odd - int(m in bonded["B163"])
        require(rhs <= 3*prime.get(m, 0), ("one joint bound", m))
        require((m in bonded["B163"]) == (m % (3*163) == 163), ("CRT", m))
    require([m for m, f in pts.items() if len(f) == 3 and m%163 == 0]
            == [23309, 41239], "163 fibers")
    print("Visible odd-prime divisor rows omit 229,241,263. CRT B163=m mod 489 is 163.")
    print("\nIP-19/22 squarefree quarter window", N0, "layers", dict(sorted(counts.items())))
    for sample, ref in (("R", R), ("W", W)):
        base = prepare(old, ref)
        print(sample, "total", len(ref), "actual", dot(prime, ref), "homogeneous", dot(h["Hcolor"], ref))
        O1 = sum(len(pts[m]) % 2 for m in ref)
        S = sum(short_cost(m) for m in ref)
        O143 = sum((len(pts[m]) % 2) * int(m % 143 == 0) for m in ref)
        O163 = sum((len(pts[m]) % 2) * int(m % 163 == 0) for m in ref)
        B163 = dot(bonded["B163"], ref)
        print(sample, "(O1,S,O143,O163,B163)", O1, S, O143, O163, B163)
        start = run.solve(sample + "/base", pts, base, prime)
        require(F(3*O1-S-O143,3) == start, "closed-form base")
        if sample == "R":
            require(start == 0, "R base")
        else:
            require(start == F(2279,3), "W base")
        for c in (823, 1871):
            singles, hist, joint = jacobi_forms(pts, c)
            marg = prepare(singles | hist, ref)
            j = prepare(joint, ref)
            prefix = f"{sample}/{c}"
            print(prefix, "singles, hist(++,+-,-+,--,others), J",
                  [int(r.rhs) for r in marg[:2]],
                  [int(r.rhs) for r in marg[2:] if "0" not in r.tag.split("[")[1]],
                  sum(r.rhs for r in marg[2:] if "0" in r.tag.split("[")[1]), j[0].rhs)
            # Keep zero bins as well as the four nonzero character pairs.
            partial = [run.solve(f"{prefix}/marg{i}", pts, base + marg[:i], prime, False)
                       for i in range(1, len(marg))]
            v0 = run.solve(prefix + "/marg", pts, base + marg, prime)
            require(all(v == start for v in partial + [v0]), ("marginal prefix", prefix))
            print(prefix, "each of 11 marginal prefixes has the base optimum")
            v1 = run.solve(prefix + "/onlyJ", pts, base + j, prime)
            v2 = run.solve(prefix + "/all", pts, base + marg + j, prime)
            require(start <= min(v0, v1) <= max(v0, v1) <= v2, "monotonicity")
            if sample == "R":
                require((v0, v1, v2) == (0, int(c == 1871), int(c == 1871)), "IP-22")
            if c == 1871:
                terms = [53, 61, 67, 103, 107, 157]
                slack = Counter()
                for m, f in pts.items():
                    t = sum(q in f for q in terms) if len(f) % 2 == 0 else 0
                    slack[prime.get(m, 0) - j[0].vec.get(m, 0) + t] += 1
                lb = j[0].rhs - sum(dot(old[f"C{q}"], ref) + dot(old[f"H{q}"], ref)
                                    for q in terms)/2
                require(slack == {0: 1157, 1: 630} and lb == (1 if sample == "R" else 132),
                        ("IP-22 dual", slack, lb))
                print(prefix, "IP-22 formula (1) bound", lb, "slacks", dict(sorted(slack.items())))
                if sample == "R":
                    for loss in (F(1,2), F(1)):
                        jr = Row(j[0].tag, j[0].vec, ">=", j[0].rhs - loss)
                        p = run.solve(prefix + f"/loss{loss}", pts, base + marg + [jr], prime)
                        require(p == 1-loss, "loss")
        caps = prepare(bonded, ref, "<=")
        lower = prepare(h, ref, ">=")
        profile = [(q, run.solve(f"{sample}/B3prefix{q}", pts, base + caps[:i], prime, False))
                   for i, q in enumerate(qs, 1)]
        print(sample, "q-prefix without H", " ".join(f"{q}:{p}" for q,p in profile))
        single = [r for r in caps if r.tag == "B163"]
        rest = [r for r in caps if r.tag != "B163"]
        p1 = run.solve(f"{sample}/B163", pts, base + single, prime)
        pt = run.solve(f"{sample}/B3caps", pts, base + caps, prime)
        rest_val = run.solve(f"{sample}/B3except163", pts, base + rest, prime)
        require(pt == p1 == max(start, F(3*O1-S-O143+O163-B163, 3)), "one row")
        require(profile[-1][1] == pt and all(not (x[1] > y[1])
                for x,y in zip(profile,profile[1:])), "ordered prefixes")
        print(sample, "increment from all rows other than B163", rest_val-start)
        run.solve(f"{sample}/H3", pts, base + lower, prime)
        run.solve(f"{sample}/B3caps+H3", pts, base + caps + lower, prime)
        if sample == "R":
            # Add one LP variable at index 0 for a common one-sided error.
            # It cannot carry arithmetic mass. This diagnostic does not relax
            # any of the 560 base rows.
            enlarged = dict(pts)
            enlarged[0] = ()
            relaxed = [Row(r.tag, {**r.vec, 0: -1}, r.sense, r.rhs) for r in caps]
            z = Row("prime", prime, "=", F())
            radius = run.solve("R/B3-zero-radius", enlarged, base + relaxed + [z], {0: 1})
            require(radius == 1, "positive margin")
            for factor in (F(1,2), F(1)):
                relaxed = [r.adjust(radius*factor) for r in caps]
                v = run.solve(f"R/B3-radius*{factor}", pts, base + relaxed, prime)
                require(v == (1-factor)/3, "radius consistency")
        for c in (823, 1871):
            full = prepare({k: v for block in jacobi_forms(pts,c) for k,v in block.items()}, ref)
            run.solve(f"{sample}/{c}/all+B163", pts, base + full + single, prime)
            run.solve(f"{sample}/{c}/all+B3except163", pts, base + full + rest, prime)
            run.solve(f"{sample}/{c}/all+B3caps", pts, base + full + caps, prime)
            run.solve(f"{sample}/{c}/all+B3caps+H3", pts, base + full + caps + lower, prime)


def center_audit(run, n):
    pts, qs = candidates(n, 3)
    require(3**10 <= n and 3**5 < n, ("D=3", n))
    one = dict.fromkeys(pts, 1)
    prime = indicator(pts, lambda m, f: len(f) == 1)
    ordinary, bonded, h = color(pts, qs)
    mass = prepare({"mass": one}, one)
    caps = prepare(bonded, one, "<=")
    freq = prepare(ordinary, one, "<=")
    lo = prepare(h, one, ">=")
    counts = Counter(map(len, pts.values()))
    H = lo[0].rhs
    expected = {60666: (824, 510), 200006: (1490, 667), 1000000: (3728, 3386)}
    require((H, len(prime)) == expected[n], ("central check", n, H, len(prime)))
    tag = f"C{n}"
    print("\nIP-22 central, powers included", n, "mass", len(pts),
          "layers", dict(sorted(counts.items())), "non-squarefree",
          sum(len(f) > len(set(f)) for f in pts.values()))
    print(tag, "q-count", len(qs), "H", H, "prime",len(prime),
          "sum B", sum(r.rhs for r in caps), "sum Cq", sum(r.rhs for r in freq))
    run.solve(tag + "/mass", pts, mass, prime)
    run.solve(tag + "/mass+H3", pts, mass + lo, prime)
    v = run.solve(tag + "/B3caps", pts, mass + caps, prime)
    if n % 3 == 2:
        # Then m=1 mod 3, so the condition on m/q is automatic.
        require(all(m % 3 == 1 for m in pts), ("local m", n))
        require(list(ordinary.values()) == list(bonded.values()), ("local q", n))
        print(tag, "all Bq are Cq by m=1 mod 3")
    run.solve(tag + "/B3eq", pts, mass + prepare(bonded, one), prime)
    run.solve(tag + "/Cqcaps", pts, mass + freq, prime)
    run.solve(tag + "/Cqcaps+H3", pts, mass + freq + lo, prime)
    opt = run.solve(tag + "/B3caps+H3", pts, mass + caps + lo, prime)
    run.solve(tag + "/B3eq+H3", pts, mass + prepare(bonded, one) + lo, prime)
    run.solve(tag + "/Cqcaps+B3caps+H3", pts, mass + freq + caps + lo, prime)
    require(opt >= max(0, H - sum(r.rhs for r in caps)), ("cover", opt))
    if v > 0:
        print(tag, "zero prime mass infeasible already with B3 caps, certified min", v)
        return
    blind = [m for m in pts if m not in prime and m not in h["Hcolor"]
             and all(m not in r.vec for r in caps)]
    require(blind and all(prime.keys().isdisjoint(r.vec) for r in caps),
            ("free transfer", tag))
    print(tag, "uncharged non-monochrome", blind[0], pts[blind[0]], "p", n-blind[0])
    # An exact primal at zero prime mass and an upper-bound dual certify H0.
    no_prime = Row("prime", prime, "=", F(0))
    neg_h = {m: -1 for m in h["Hcolor"]}
    H0 = -run.solve(tag + "/-maxH_at_zero", pts, mass + caps + [no_prime], neg_h)
    print(tag, "H0", H0, "H-H0", H-H0, "Pmin", opt)
    require(opt == max(F(), H-H0), ("threshold", tag))
    if n == N0:
        # A unit-cost monochrome cover, improved over summing all B_q.
        omit = {149, 179, 181, 191, 199}
        cover = [r for q,r in zip(qs, caps, strict=True) if q not in omit]
        hit = {m for r in cover for m in r.vec}
        require(set(h["Hcolor"]) - set(prime) <= hit, "cover misses composite")
        require(sum(r.rhs for r in cover) == H0 == 744, "cover cost")
        require(pts[37249] == (193,193) and 37249 in h["Hcolor"] and
                all(37249 not in bonded[f"B{q}"] for q in qs if q < 193), "square")
        print(tag, "exact cover omits", sorted(omit), "missed before q=193:", 37249)
    require(run.solve(tag + "/B3caps+H0", pts, mass + caps + [lo[0].adjust(H0-H)],
                      prime) == 0, tag)
    if n == N0:
        # All q-ordered prefixes, upper bounds only, with the same H lower bound.
        levels = []
        for k, q in enumerate(qs, 1):
            p = run.solve(f"{tag}/prefix{q}", pts, mass + caps[:k] + lo, prime, False)
            levels.append((q, p))
        require(levels[-1][1] == opt and all(x[1] <= y[1] for x,y in zip(levels, levels[1:])),
                "prefix monotonicity")
        print(tag, "q-prefix minima", " ".join(f"{q}:{p}" for q, p in levels))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--solve", action="store_true", help="run HiGHS instead of loading the rational witnesses")
    args = p.parse_args()
    r = Run(not args.solve)
    signed_audit(r)
    for n in (60666, 200006, 1000000):
        center_audit(r, n)
    require(r.data.keys() == r.values.keys(), "missing/extra certificate")
    print(f"\nPASS exact: {len(r.values)} LPs, {r.nrows} primal row checks, "
          f"{r.ncols} dual column checks, all gaps zero")


if __name__ == "__main__":
    main()

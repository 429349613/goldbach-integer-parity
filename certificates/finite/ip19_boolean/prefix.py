"""Prefix discrepancy under reflected rows. Integer checks, no optimizer."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
N, CUT = 4058, 54


def bound(base, record):
    """Certify b|D| + sum l(r,y) (D-E)(y;4,r) >= rhs."""
    n, P, B, products = base
    b, f, spans = record["b"], record["price"], record["spans"]
    assert type(b) is int and b >= 0 and len(f) == CUT and all(type(a) is int for a in f)
    assert all(0 <= r < 4 and 1 <= y < n and type(v) is int and v > 0 for r, y, v in spans)
    charged, credited = Counter(), Counter()
    for c, p, w in record["links"]:
        assert p in P-B and p in products[c] and type(w) is int and w >= 0
        charged[c] += w
        credited[p] += w
    fee = {}
    for s in P | products.keys():
        fee[s] = sum(a for d, a in enumerate(f, 1) if (n-s) % d == 0)
        fee[s] += sum(v for r, y, v in spans if s <= y and s % 4 == r)
    orbits = Counter()
    for c in products:
        key = min(c, n-c)
        orbits[key] = max(orbits[key], fee[c]-charged[c])
    rhs = sum(b+fee[p] for p in B)-sum(orbits.values())
    rhs -= sum(max(0, credited[p]-fee[p]-b) for p in P-B)
    assert rhs == record["rhs"]
    print(f"b={b}, prefix coefficients={spans}, lower={rhs}")
    return b, sum(v for r, y, v in spans), rhs


def witness(base, data, read):
    n, P, B, products = base
    assert set(data) == {"deleted", "added"}
    K, E = read(base, data, CUT)
    D = B | set(data["deleted"])
    assert K == len(D) == len(E)
    # Step through every integer including prefixes where no change occurs.
    runs = [0]*4
    delta = {}
    for s in range(1, n):
        runs[s % 4] += int(s in D)-int(s in E)
        delta[s % 4, s] = runs[s % 4]
    assert runs == [0]*4
    return K, delta


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    old = runpy.run_path(str(HERE / "reflected.py"))
    base = old["model"](N)
    data = json.loads((HERE / "prefix.json").read_text(encoding="utf-8"))
    certificates = [bound(base, row) for row in data["prices"]]
    assert certificates == [(0, 6, 44), (3, 2, 621), (1, 1, 211), (5, 51, 1451), (0, 1, 7)]
    assert data["prices"][0]["spans"] == [[1, 197, 1], [3, 139, 4], [3, 499, 1]]
    assert [x["spans"] for x in data["prices"][1:3]] == [[[3, 751, 2]], [[3, 751, 1]]]
    assert data["prices"][-1]["spans"] == [[3, 139, 1]]

    points = [witness(base, x, old["witness"]) for x in data["frontier"]]
    controls = [witness(base, x, old["witness"]) for x in data["other"]]
    peaks = [(K, max(map(abs, v.values()))) for K, v in points]
    assert any(not b and rhs > 7*g for b, g, rhs in certificates)
    optimum = {}
    for t in range(8, 15):
        lower = max((rhs-t*g+b-1)//b for b, g, rhs in certificates if b)
        upper = min(K for K, peak in peaks if peak <= t)
        assert lower == upper
        optimum[t] = upper
    assert list(optimum.values()) == [209, 202, 201, 200, 199, 199, 198]

    # Each proper pair of tests can be satisfied at level 7. All three cannot.
    triple = ((1, 197), (3, 139), (3, 499))
    for pair in combinations(triple, 2):
        assert any(all(v[i] == 7 for i in pair) for _, v in controls)
    # For any fixed (residue,prefix), choose a new table from this finite list.
    # The last event in the residue already accounts for intermediate prefixes.
    tables = points + controls
    best_per_prefix = {i: min(abs(v[i]) for _, v in tables) for i in points[0][1]}
    assert best_per_prefix[3, 139] == max(best_per_prefix.values()) == 7
    print("N=4058, rows through 54. Minimum deletions by prefix bound:", optimum)
    print("All witnesses preserve the mod-4 endpoint. Worst separate optimum 7, joint optimum 8.")


if __name__ == "__main__":
    check()

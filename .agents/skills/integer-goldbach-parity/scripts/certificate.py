"""Exact certificates on integer complement samples, using only standard Python.

The feasible variables are nonnegative masses on a finite window, with
total mass matching a supplied reference subset. This is not an estimate
for all primes, nor a single set satisfying conditions at several targets.
"""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(x):
    require(type(x) in (int, str), "Use integers or quoted fractions, never floats")
    return Fraction(x)


def factors(m):
    result = []
    d = 2
    while d*d <= m:
        while m % d == 0:
            result.append(d)
            m //= d
        d += 1
    if m > 1:
        result.append(m)
    return result


def eligible(n, left, right):
    for m in range(2, n-1):
        if not left*n < m < right*n or len(factors(n-m)) != 1:
            continue
        ps = factors(m)
        if ps[0]**5 > n and len(set(ps)) == len(ps):
            yield m, len(ps)


def verify(data):
    mode = data["mode"]
    require(mode in ("dual", "countermodel"), "Invalid mode")
    fields = {"N", "window", "reference", "cutoff", "signed", "extra", "radius", "mode"}
    require(set(data) == fields | ({"weights"} if mode == "countermodel" else {"minorant"}),
            "Incorrect fields for the finite model")
    n, cutoff = data["N"], data["cutoff"]
    require(type(n) is int and n >= 4 and n % 2 == 0, "Expected one even target >= 4")
    require(type(cutoff) is int and 1 <= cutoff <= n, "Invalid common divisor cutoff")
    require(type(data["signed"]) is bool, "signed must be Boolean")
    require(type(data["window"]) is list and len(data["window"]) == 2, "Expected open window")
    a, b = map(rational, data["window"])
    require(0 <= a < b <= 1, "Window outside [0,1]")
    support = dict(eligible(n, a, b))
    ref = data["reference"]
    require(type(ref) is list and ref and all(type(m) is int and m in support for m in ref)
            and len(ref) == len(set(ref)), "Invalid or repeated reference point")
    rows = {f"C{d}" for d in range(1, cutoff+1)}
    if data["signed"]:
        rows.update(f"H{d}" for d in range(1, cutoff+1))
    require(isinstance(data["extra"], list), "extra must list observation names")
    for key in data["extra"]:
        require(isinstance(key, str) and re.fullmatch(r"[CH][1-9][0-9]*", key)
                and int(key[1:]) <= n and key not in rows, "Invalid extra row")
        rows.add(key)
    require(isinstance(data["radius"], dict) and data["radius"].keys() <= rows, "Unknown error row")
    errors = {k: rational(v) for k, v in data["radius"].items()}
    require(all(x >= 0 for x in errors.values()) and not errors.get("C1", 0), "Invalid count error")

    def feature(k, m):
        if m % int(k[1:]):
            return 0
        return 1 if k[0] == "C" else (-1)**support[m]

    center = {k: sum(feature(k, m) for m in ref) for k in rows}
    result = dict(mode=mode, N=n, support=len(support), rows=len(rows), mass=len(ref),
                  reference_prime_count=sum(support[m] == 1 for m in ref),
                  scope="finite_squarefree_fifth_rough_complements")
    if mode == "countermodel":
        weights = {}
        require(isinstance(data["weights"], list), "Expected [m, mass] entries")
        for m, w in data["weights"]:
            require(type(m) is int and m in support and m not in weights, "Invalid witness support")
            weights[m] = rational(w)
            require(weights[m] >= 0 and (not weights[m] or support[m] > 1), "Invalid mass or prime present")
        require(sum(weights.values()) == len(ref), "Mass mismatch")
        for k in sorted(rows):
            actual = sum(w * feature(k, m) for m, w in weights.items())
            require(abs(actual - center[k]) <= errors.get(k, 0), f"Moment mismatch at {k}")
        result.update(prime_mass="0", binary=all(w in (0, 1) for w in weights.values()))
    else:
        coeff = data["minorant"]
        require(isinstance(coeff, dict) and coeff.keys() <= rows, "Minorant uses an unavailable row")
        coeff = {k: rational(v) for k, v in coeff.items()}
        for m, omega in support.items():
            lhs = sum(c * feature(k, m) for k, c in coeff.items())
            require(lhs <= int(omega == 1), f"Minorant fails at m={m}")
        cost = sum(abs(c) * errors.get(k, 0) for k, c in coeff.items())
        lower = sum(c * center[k] for k, c in coeff.items()) - cost
        require(lower > 0, f"Insufficient margin after error cost: {lower}")
        result.update(cost=str(cost), prime_mass_lower=str(lower))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(verify(json.loads(args.file.read_text(encoding="utf-8-sig"))), indent=2))
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))

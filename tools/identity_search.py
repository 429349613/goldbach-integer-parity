"""Compare short-subset counts and signed log masses by exact complement equations."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb, isqrt, lcm, prod


ROOTS = range(3, 9)  # At most eight columns, hence at most 255 nonempty supports.
SCOPE = ("On 1 < m < N with minFac(m)^d > N. Only the selected complement "
         "equations and roughness are used. No estimate or Goldbach positivity follows.")


def system(d, unsigned=False, measure="count"):
    """Each row is one constant or free-variable coefficient, then the target."""
    if d not in ROOTS:
        raise ValueError("root must be in 3..8")
    width = (d + 1) // 2
    if measure not in ("count", "log"):
        raise ValueError("unknown measure")
    mass = measure == "log"
    tag = "W" if mass else "V"
    names = ["1"] + [f"{tag}{j}" for j in range(1, width)]
    if not unsigned:
        names = [col for v in names for col in (v, "lambda" if v == "1" else "lambda*" + v)]
    rows = {}
    for k in range(1, d):
        base = [1] + [0] * (width - 1)  # V0 = 1, Vk = 0 since m > 1.
        terms = {f"k={k}": base}
        for j in range(1, k // 2 + 1):
            other = k - j
            # A subset of size >= d/2 is strictly longer than sqrt(m).
            # V_j + V_(k-j) = C(k,j). W uses 1 - 2 log_m(product).
            # Complement reverses its sign, so W_j - W_(k-j) is fixed.
            if mass:
                base[j] = comb(k, j) - 2 * comb(k-1, j-1)
            else:
                base[j] = comb(k, j) // 2 if j == other else comb(k, j)
            if other < width and (mass or j < other):
                delta = [0] * width
                delta[j], delta[other] = (1 if mass else -1), 1
                terms[f"k={k},{tag}{other}"] = delta
        for label, row in terms.items():
            if not unsigned:
                row = [entry for v in row for entry in (v, (-1)**k * v)]
            rows[label] = row + [int(label == "k=1")]
    return names, rows


def solve(rows):
    """Row-reduce an augmented system over Q. Set any free unknowns to zero."""
    a = [list(map(Fraction, row)) for row in rows]
    n = len(a[0]) - 1
    pivots = []
    for col in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        a[r] = [x / a[r][col] for x in a[r]]
        for i, row in enumerate(a):
            if i != r and row[col]:
                a[i] = [x - row[col] * y for x, y in zip(row, a[r])]
        pivots.append(col)
    if any(row[-1] for row in a[len(pivots):]):
        return None
    answer = [Fraction(0)] * n
    for i, col in enumerate(pivots):
        answer[col] = a[i][-1]
    return answer


def search(d, unsigned=False, measure="count"):
    names, rows = system(d, unsigned, measure)
    n = len(names)
    result = dict(root=d, measure=measure, columns=names, equations=rows, supports_tested=0,
                  scope=SCOPE, identity=None, obstruction=None)
    # A witness w satisfies wA=0 and wb=1 for the augmented matrix [A|b].
    witness = solve([*column, int(i == n)] for i, column in enumerate(zip(*rows.values())))
    if witness is not None:
        result["obstruction"] = {key: w for key, w in zip(rows, witness) if w}
        return result
    for size in range(1, n + 1):
        for support in combinations(range(n), size):
            result["supports_tested"] += 1
            answer = solve([*(row[i] for i in support), row[-1]] for row in rows.values())
            if answer is not None:
                result["identity"] = {names[i]: c for i, c in zip(support, answer) if c}
                return result
    raise ArithmeticError("inconsistent primal and dual searches")


def factors(m):
    """Factor with multiplicity by trial division."""
    primes = []
    q = 2
    while q * q <= m:
        while m % q == 0:
            primes.append(q)
            m //= q
        q = 3 if q == 2 else q + 2
    if m > 1:
        primes.append(m)
    return primes


def features(primes, d, log_index=None):
    """Count, or return coefficients of log(p_i) after multiplying by log(m)."""
    m = prod(primes)
    sign = (-1)**len(primes)
    values = {"1": 1, "lambda": sign}
    for j in range(1, (d + 1) // 2):
        twice = 0
        for indices in combinations(range(len(primes)), j):
            square = prod(primes[i] for i in indices)**2
            mult = 1 if log_index is None or log_index not in indices else -1
            twice += mult * (2 * (square < m) + (square == m))
        v = Fraction(twice, 2)
        col = ("V" if log_index is None else "W") + str(j)
        values[col], values["lambda*" + col] = v, sign * v
    return values


def check_points(N, d, identity):
    if N < 4 or N % 2:
        raise ValueError("holdouts must be even integers >= 4")
    checked = repeated = squares = 0
    for m in range(N // 3 + 1, (2 * N + 2) // 3):
        if len(factors(N - m)) != 1:
            continue
        primes = factors(m)
        if primes[0]**d <= N:
            continue
        indices = range(len(primes)) if any("W" in key for key in identity) else [None]
        for i in indices:
            values = features(primes, d, i)
            value = sum(c * values[name] for name, c in identity.items())
            if value != int(len(primes) == 1):
                raise ArithmeticError(f"N={N}, m={m}, factors={primes}, index={i}, got {value}")
        checked += 1
        repeated += len(primes) > len(set(primes))
        squares += isqrt(m)**2 == m
    return dict(N=N, checked=checked, repeated=repeated, squares=squares)


def formula(identity):
    scale = lcm(*(c.denominator for c in identity.values()))
    terms = []
    for name, c in identity.items():
        a = abs(int(scale * c))
        term = str(a) if name == "1" else ("" if a == 1 else f"{a}*") + name
        terms.append(("- " if c < 0 else "+ " if terms else "") + term)
    return (f"{scale}*" if scale != 1 else "") + "1_P = " + " ".join(terms)


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "JSON equations give coefficients in column order followed by the target. "
        "Rows k=i,Vj give the coefficient of free Vj in layer i. "
        "Holdouts are checked only if a formula is found."))
    parser.add_argument("--root", type=int, choices=ROOTS, default=5, help="roughness exponent d")
    parser.add_argument("--unsigned", action="store_true", help="exclude all lambda terms")
    parser.add_argument("--measure", choices=("count", "log"), default="count",
                        help="V counts short subsets, W weights by 1 - 2 log_m(product)")
    parser.add_argument("--holdout", nargs="+", type=int, default=[], metavar="N",
                        help="check even N on N/3 < m < 2N/3 with N-m prime")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if any(n < 4 or n % 2 for n in args.holdout):
        parser.error("holdouts must be even integers >= 4")
    result = search(args.root, args.unsigned, args.measure)
    identity = result["identity"]
    result["holdouts"] = [check_points(n, args.root, identity) for n in args.holdout] if identity else []
    if args.json:
        print(json.dumps(result, default=str, indent=2))
        return
    print(f"d={args.root}, {len(result['columns'])} columns, {len(result['equations'])} equations, "
          f"{result['supports_tested']} supports tested")
    print(SCOPE)
    if identity is None:
        print("No solution in this formal system. Row combination giving 0 = 1:")
        print(json.dumps(result["obstruction"], default=str))
        return
    print(formula(identity))
    for counts in result["holdouts"]:
        print(" ".join(f"{name}={count}" for name, count in counts.items()))


if __name__ == "__main__":
    main()

"""Exact small checks for the stage and two-linear-form calculations."""
from fractions import Fraction as F
from itertools import product
from math import prod


def bounds(L, U):
    return [(n, U - n) for n in range(L + 1, U // 2)]


def draws(edges, w):
    rows = [((0, 0), (a, w[a]), (b, w[b])) for a, b in edges]
    rows = [((0, 1 - wa - wb), (a, wa), (b, wb))
            for ((_, _), (a, wa), (b, wb)) in rows]
    for choices in product(*rows):
        yield set(n for n, _ in choices if n), prod(v for _, v in choices)


def stage_count(S, x, J, L, U):
    return sum(1 for n in J if n in S and x - n in S
               and L < max(n, x - n) <= U)


def stage_expectation(x, J, L, U, old, w):
    free = {n for e in bounds(L, U) for n in e}
    def one(n):
        if n <= L:
            return F(n in old)
        return w[n] if n in free else F(0)
    total = F(0)
    for n in J:
        m = x - n
        if not L < max(n, m) <= U:
            continue
        if n == m:
            total += one(n)
        elif not (x == U and n in free and m in free):
            total += one(n) * one(m)
    return total


def main():
    U = 20
    w = {n: F(1 + n % 3, 13) for n in range(1, U + 1)}
    choices = list(draws(bounds(6, U), w))
    assert sum(v for _, v in choices) == 1
    exact = 0
    for old in [set(), {1, 3, 5}, {2, 4, 6}, set(range(1, 7))]:
        for x in range(7, 2 * U + 1):
            for J in [range(1, x), range(x // 4, x // 2), range(x // 2, x // 2 + 1)]:
                explicit = sum(v * stage_count(old | S, x, J, 6, U) for S, v in choices)
                assert explicit == stage_expectation(x, J, 6, U, old, w)
                if x == U:
                    assert explicit == 0
                exact += 1
    # Old-stage contributions do reach past their selection cutoff.
    X = 32
    S = {13, 19, 17, 15, 25, 7}
    J = range(1, X)
    pieces = [stage_count(S, X, J, L, U) for L, U in [(0, 6), (6, 20), (20, 50)]]
    assert pieces == [0, 4, 2]
    assert sum(pieces) == sum(1 for n in J if n in S and X - n in S)
    crt = 0
    P = [2, 3, 5, 7]
    for a,b in product(range(1, 5), repeat=2):
        left,right=P[:a],P[:b]
        D=prod(P[:max(a,b)])
        V=prod(F(p-1,p) for p in left)*prod(F(p-1,p) for p in right)
        for x in range(2, 50, 2):
            cnt=sum(all(n%p for p in left) and all((x-n)%p for p in right) for n in range(D))
            expected=prod((1-F(1,p))**-1 if x%p==0 else F(p*(p-2),(p-1)**2) for p in P[:min(a,b)])
            assert F(cnt,D)==V*expected
            crt+=1
    print(f"{exact} exact stage expectations, {crt} two-cutoff CRT cases, and old-stage spillover passed.")


if __name__ == "__main__":
    main()

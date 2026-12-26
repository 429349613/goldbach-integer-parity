"""SV-75. A six-dimensional exact 1/24 bound on the *three-factor* regions.

Two independent checks: eliminate the strict counterexample variable last,
then enumerate all feasible intersections of six independent boundary planes.
No two-factor or Heath-Brown reduction is assumed or certified here.
"""
from fractions import Fraction as F
from itertools import combinations

THETA_L = F(7, 32)


def lin_add(e1, e2): return tuple(a + b for a, b in zip(e1, e2))
def lin_sub(e1, e2): return tuple(a - b for a, b in zip(e1, e2))
def lin_scale(k, e): return tuple(k * a for a in e)
def lin_const(val, dim): return (F(0),) * dim + (F(val),)
def lin_var(idx, dim):
    v = [F(0)] * (dim + 1)
    v[idx] = F(1)
    return tuple(v)
def lin_le(e1, e2):
    d = lin_sub(e1, e2)
    return (d[:-1], -d[-1])
def lin_ge(e1, e2): return lin_le(e2, e1)


def fm_find_point(ineqs, dim):
    stack = [list(ineqs)]
    for d in range(dim - 1, 0, -1):
        pos, neg, zero = [], [], []
        for coeffs, rhs in stack[-1]:
            a = coeffs[d]
            rest = coeffs[:d]
            if a > 0:
                pos.append((tuple(c / a for c in rest), rhs / a))
            elif a < 0:
                neg.append((tuple(c / (-a) for c in rest), rhs / (-a)))
            else:
                zero.append((rest, rhs))
        nxt = list(zero)
        for cp, rp in pos:
            for cn, rn in neg:
                nxt.append((tuple(cp[i] + cn[i] for i in range(d)), rp + rn))
        best = {}
        for coeffs, rhs in nxt:
            if all(c == 0 for c in coeffs):
                if rhs < 0:
                    return None
                continue
            nz = next(abs(c) for c in coeffs if c != 0)
            nc = tuple(c / nz for c in coeffs)
            nr = rhs / nz
            if nc not in best or nr < best[nc]:
                best[nc] = nr
        cleaned = []
        for nc, nr in best.items():
            opp = tuple(-c for c in nc)
            if opp in best and nr + best[opp] < 0:
                return None
            cleaned.append((nc, nr))
        stack.append(cleaned)
    lo, hi = None, None
    for coeffs, rhs in stack[-1]:
        a = coeffs[0]
        if a > 0:
            hi = rhs / a if hi is None else min(hi, rhs / a)
        elif a < 0:
            lo = rhs / a if lo is None else max(lo, rhs / a)
        elif rhs < 0:
            return None
    if lo is not None and hi is not None and lo > hi:
        return None
    pt = [(lo + hi) / 2 if (lo is not None and hi is not None) else (lo if lo is not None else (hi if hi is not None else F(0)))]
    for d in range(1, dim):
        lo, hi = None, None
        for coeffs, rhs in stack[dim - 1 - d]:
            a = coeffs[d]
            rem = rhs - sum(coeffs[i] * pt[i] for i in range(d))
            if a > 0:
                hi = rem / a if hi is None else min(hi, rem / a)
            elif a < 0:
                lo = rem / a if lo is None else max(lo, rem / a)
        if lo is not None and hi is not None and lo > hi:
            return None
        pt.append((lo + hi) / 2 if (lo is not None and hi is not None) else (lo if lo is not None else (hi if hi is not None else F(0))))
    return tuple(pt)


def di12_constraints(C, D, N_di, R, S, margin_val, dim, theta=THETA_L):
    RS = lin_add(R, S)
    DR = lin_add(D, R)
    CS = lin_add(C, S)
    target_adj = lin_sub(lin_add(lin_const(2 - margin_val, dim), N_di), RS)
    conjs = [
        (lin_add(lin_const(1 + theta, dim), lin_add(N_di, RS)), target_adj),
        (lin_add(lin_scale(2, D), lin_add(N_di, R)), target_adj),
    ]
    base_t3 = lin_add(CS, lin_scale(2 * theta, lin_add(C, lin_add(D, lin_scale(F(1, 2), R)))))
    for M1 in (N_di, RS):
        for M2 in (C, DR):
            conjs.append((lin_add(lin_const(theta, dim), lin_add(CS, lin_add(M1, M2))), target_adj))
            conjs.append((lin_add(base_t3, lin_add(lin_scale(1 - theta, M1), lin_scale(1 - 2 * theta, M2))), target_adj))
    return conjs

def regions():
    """The two closed branches for r_x. The explicit block is choice 31, zero-based."""
    margin_target = F(1, 24)
    dim = 6  # (a, e2, y1, rx, x1, x2)
    a, e2, y1, rx, x1, x2 = [lin_var(i, dim) for i in range(dim)]
    c1 = lin_const(1, dim)
    da = lin_sub(a, y1)
    rc = lin_sub(c1, lin_add(a, lin_scale(2, e2)))
    u_hi = lin_sub(lin_const(F(25, 96), dim), lin_scale(F(1, 3), da))
    x3 = lin_sub(c1, lin_add(rx, lin_add(x1, x2)))

    # C=x2, D=1-a, N_di=1-y1-x1, R=a-y1, S=1-x1-x2.
    rows = di12_constraints(x2, lin_sub(c1, a), lin_sub(c1, lin_add(y1, x1)),
                            da, lin_sub(c1, lin_add(x1, x2)), margin_target, dim)
    goals = [lin_le(lhs, rhs) for lhs, rhs in rows]
    for branch_ulo in (lin_scale(2, da), lin_sub(lin_scale(2, a), c1)):
        base6 = [
            lin_ge(a, lin_const(F(1, 2), dim)),
            lin_ge(e2, lin_const(0, dim)),
            lin_le(lin_add(lin_scale(13, a), lin_scale(8, e2)), lin_const(F(105, 16), dim)),
            lin_ge(y1, rc),
            lin_le(y1, lin_const(F(1, 2), dim)),
            lin_ge(rx, lin_const(0, dim)),
            lin_le(rx, branch_ulo),
            lin_le(x1, lin_const(F(1, 2), dim)),
            lin_ge(x1, x2),
            lin_ge(x2, x3),
            lin_ge(x3, u_hi),
        ]

        yield base6, goals


def vertex(rows):
    mat = [list(c) + [b] for c, b in rows]
    for j in range(6):
        pivot = next((i for i in range(j, 6) if mat[i][j]), None)
        if pivot is None:
            return None
        mat[j], mat[pivot] = mat[pivot], mat[j]
        denom = mat[j][j]
        mat[j] = [x / denom for x in mat[j]]
        for i in range(6):
            if i != j and mat[i][j]:
                k = mat[i][j]
                mat[i] = [x - k*y for x, y in zip(mat[i], mat[j])]
    return tuple(row[-1] for row in mat)


def dot(c, x):
    return sum(a*b for a, b in zip(c, x, strict=True))


def check_region(base, goals):
    assert len(base) == 11 and len(goals) == 10
    # Fail c.x <= b precisely when c.x >= b+d for some d in (0,1].
    # Project to d with exact Fourier-Motzkin, retaining [0,1].
    # A feasible interval with positive upper endpoint has positive midpoint.
    lifted = [((F(0),) + c, b) for c, b in base]
    lifted += [((F(i),) + (F(0),)*6, F(i == 1)) for i in (-1, 1)]
    boundary = 0
    for c, b in goals:
        cuts = lifted + [((F(1),) + tuple(-v for v in c), -b)]
        pt = fm_find_point(cuts, 7)
        if pt is not None:
            assert all(dot(u, pt) <= z for u, z in cuts)
            assert pt[0] == 0
            boundary += 1

    # The bounds on a,e2 imply bounds on y1, then r_x and x3.
    # x3 <= x2 <= x1 <= 1/2 bounds the remaining variables.
    vertices = {x for rows in combinations(base, 6) if (x := vertex(rows)) is not None
                and all(dot(c, x) <= b for c, b in base)}
    assert vertices
    slack = tuple(min(b - dot(c, x) for x in vertices) for c, b in goals)
    assert min(slack) >= 0 and boundary == slack.count(0)
    return len(vertices), slack


def check():
    expected = [
        (24, '0 55/96 71/192 1255/3072 17/96 461/1536 37/192 415/1536 0 497/3072'),
        (21, '17/416 19/32 487/1248 41/96 5/24 997/3072 269/1248 2915/9984 17/416 967/4992'),
    ]
    for i, ((base, goals), (count, values)) in enumerate(zip(regions(), expected, strict=True)):
        n, slack = check_region(base, goals)
        assert n == count and slack == tuple(map(F, values.split()))
        print(f'Jam branch {i}: {n} vertices, 10 constraints, minimum excess over 1/24 = {min(slack)}')
    # Point strictly below the oblique cap, violating the attempted small-factor implication.
    a, e, y = F(1, 2), F(1, 256), F(1, 2)
    assert 13*a + 8*e < F(105, 16) and 1-a-2*e <= y <= F(1, 2)
    assert max(2*(a-y), 2*a-1) == 0 < e
    assert F(1, 4) < F(25, 96) - F(1, 192) == F(49, 192) < F(1, 3)


if __name__ == '__main__':
    check()

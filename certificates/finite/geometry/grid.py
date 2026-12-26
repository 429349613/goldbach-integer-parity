"""SV-75 finite midpoint grid. All open endpoints use exact rational arithmetic.

The historical W8 test pooled two different coefficient classes. Keep it solely
as an explicit diagnostic. The conservative count omits W8 entirely.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement

THETA_L = F(7, 32)


def merge_intervals(ivs):
    clean = sorted((l, r) for (l, r) in ivs if l < r)
    if not clean:
        return []
    out = [clean[0]]
    for l, r in clean[1:]:
        if l < out[-1][1]:
            if r > out[-1][1]:
                out[-1] = (out[-1][0], r)
        else:
            out.append((l, r))
    return out


@cache
def b4_cap(a_side, b_opp):
    """Candidate ceiling before the two-piece support condition."""
    if a_side + b_opp / 2 >= 1:
        return F(0)
    s = a_side + b_opp
    h = s - 1
    r0 = min((F(57, 32) - s) / 3, F(57, 64) - b_opp)
    r1 = (F(121, 64) - s) / 3 if s < F(73, 64) else (F(105, 64) - s) / 2
    r2 = (3 - 2 * s) / 3 if s < F(9, 8) else (F(5, 2) - 2 * s)
    best = min(a_side, max(r0, r1, r2))
    return best if best > h else F(0)

@cache
def b4_afe_exact(a_side, b_opp):
    if 2 * (a_side + b_opp - 1) >= a_side:
        return F(0)
    return b4_cap(a_side, b_opp)


@cache
def smooth_kuz_hecke4_d_intervals(p_fix, p_split, v):
    """Exact 4 convex open intervals of d in (0, p_split) for SmoothMod-Disp-Hecke4."""
    ivs = []
    # Interval 0 (elementary subcritical q1 + 2*q2 + v < 1):
    ivs.append((max(F(0), p_fix + 2 * p_split + v - 1), min(p_split, v - p_fix)))
    # Interval 1 (old B4-Kuznetsov):
    hi_old = min(p_split, v - p_fix, F(25, 32) - 3 * v - p_fix)
    lo_old = max(F(0), 3 * v + 2 * p_split + p_fix - F(57, 32))
    ivs.append((lo_old, hi_old))
    # Interval 2 (Holder 4,2,4):
    c_v = max(F(0), F(1, 4) - v)
    hi_424 = min(p_split, v - p_fix, F(57, 64) - 3 * v - c_v - p_fix)
    lo_424 = max(F(0), 3 * v + c_v + 2 * p_split + p_fix - F(121, 64))
    ivs.append((lo_424, hi_424))
    # Interval 3 (Holder 2,4,4 ZERO-KS):
    c_v2 = max(F(0), F(1, 2) - 2 * v)
    hi_244 = min(p_split, v - p_fix, 1 - 3 * v - c_v2 - p_fix)
    lo_244 = max(F(0), 4 * v + c_v2 + 2 * p_split + p_fix - 2)
    ivs.append((lo_244, hi_244))
    return tuple(merge_intervals(ivs))


@cache
def prop52_all_ok(u, A, B, C):
    th = THETA_L
    if u <= 0 or A < 0 or B < 0 or C < 0:
        return False
    if u <= A or 2*u+B+2*C >= 1:
        return False
    if th+u+A+5*B+2*C >= 2 or 2*th*(u+C-B)+u+A+5*B+2*C >= 2:
        return False
    if 3*u+2*B+2*C >= 2 or 3*(A+B+C) >= 2 or u+A+2*B+2*C >= 2:
        return False
    if B > 0:
        if not (1 - (2 * u + 2 * C) > 0 and 1 - (u + A + B + 2 * C) > 0):
            return False
    return True


@cache
def in_w7a_plus(a, b):
    x, y = (a, b) if a <= b else (b, a)
    if x < F(1, 2):
        return True
    if x >= F(249, 448):
        return False
    if x <= F(57, 112):
        return y < F(505, 448) - x
    if x <= F(1039, 1904):
        return 29 * x + 20 * y < F(217, 8)
    return 10 * x + 11 * y < F(747, 64)


def in_w4_plus(p1, p2, r1, r2, cap=b4_afe_exact):
    a, b = p1 + p2, r1 + r2
    for a1, a2, ob in ((p1, p2, b), (p2, p1, b), (r1, r2, a), (r2, r1, a)):
        if a1 + ob < 1 and a1 + a2 + ob / 2 < 1 and a2 < cap(a1 + a2, ob):
            return True
    return False


def in_w5_plus(p1, p2, r1, r2):
    def one(a1, b1, a2, b2):
        if a1 + a2 >= 1 or a1 + b1 + a2 / 2 >= 1:
            return False
        s, v = a1 + b1 + a2 + b2, b1 + b2
        if s + 3 * v < F(57, 32) and b1 + 2 * b2 + a2 < F(57, 64):
            return True
        if (v >= F(1, 4) and s + 3 * v < F(121, 64)) or (v < F(1, 4) and s + 2 * v < F(105, 64)):
            return True
        if (v >= F(1, 4) and 2 * s + 3 * v < 3) or (v < F(1, 4) and 2 * s + v < F(5, 2)):
            return True
        return False
    for u1, v1 in ((p1, p2), (p2, p1)):
        for u2, v2 in ((r1, r2), (r2, r1)):
            if one(u1, v1, u2, v2) or one(u2, v2, u1, v1):
                return True
    return False


def in_w6_prime_or_smooth(p1, p2, r1, r2):
    for m_parts, n_side in (((p1, p2), (r1, r2)), ((r1, r2), (p1, p2))):
        m1, m2 = m_parts
        n_tot = n_side[0] + n_side[1]
        for u in (1 - n_tot, n_side[0], n_side[1]):
            for A, B, C in (
                (F(0), m1, m2), (F(0), m2, m1),
                (m1, F(0), m2), (m2, F(0), m1),
                (m1, m2, F(0)), (m2, m1, F(0)),
            ):
                if prop52_all_ok(u, A, B, C):
                    return True
    return False


def in_w9a_t1d(p1, p2, r1, r2):
    a, b = p1 + p2, r1 + r2
    if a < F(2, 3) and (6 * a + 2 * b - 4 < p1 < 1 - b or 6 * a + 2 * b - 4 < p2 < 1 - b):
        return True
    if b < F(2, 3) and (6 * b + 2 * a - 4 < r1 < 1 - a or 6 * b + 2 * a - 4 < r2 < 1 - a):
        return True
    return False


@cache
def p52_d_intervals(p_fix, p_split, u):
    """Exact open intervals of d in (0, p_split) where some (A,B,C) permutation of (p_fix, d, p_split-d) passes Prop 5.2."""
    th = THETA_L
    a = p_fix + p_split
    if u <= 0 or a >= F(2, 3):
        return ()
    ivs = []
    # Express each of the 6 permutations (A, B, C) as linear functions (A0 + A1*d, B0 + B1*d, C0 + C1*d)
    perms = [
        ((p_fix, F(0)), (F(0), F(1)), (p_split, F(-1))),
        ((p_fix, F(0)), (p_split, F(-1)), (F(0), F(1))),
        ((F(0), F(1)), (p_fix, F(0)), (p_split, F(-1))),
        ((F(0), F(1)), (p_split, F(-1)), (p_fix, F(0))),
        ((p_split, F(-1)), (p_fix, F(0)), (F(0), F(1))),
        ((p_split, F(-1)), (F(0), F(1)), (p_fix, F(0))),
    ]
    for (A0, A1), (B0, B1), (C0, C1) in perms:
        lo, hi = F(0), p_split
        # Each inequality c0 + c1*d > 0:
        lin_checks = [
            (u - A0, -A1),
            (1 - 2 * u - B0 - 2 * C0, -(B1 + 2 * C1)),
            (2 - th - u - A0 - 5 * B0 - 2 * C0, -(A1 + 5 * B1 + 2 * C1)),
            (2 - 2 * th * (u + C0 - B0) - u - A0 - 5 * B0 - 2 * C0, -(2 * th * (C1 - B1) + A1 + 5 * B1 + 2 * C1)),
            (1 - F(3, 2) * u - B0 - C0, -(B1 + C1)),
            (2 - u - A0 - 2 * B0 - 2 * C0, -(A1 + 2 * B1 + 2 * C1)),
            (1 - 2 * u - 2 * C0, -2 * C1),
            (1 - u - A0 - B0 - 2 * C0, -(A1 + B1 + 2 * C1)),
        ]
        ok = True
        for c0, c1 in lin_checks:
            if c1 == 0:
                if c0 <= 0:
                    ok = False
                    break
            elif c1 > 0:
                lo = max(lo, -c0 / c1)
            else:
                hi = min(hi, -c0 / c1)
        if ok and lo < hi:
            ivs.append((lo, hi))
    return tuple(ivs)


def w8_intervals(p_fix, p_split, r1, r2, guarded=True):
    '''Keep smooth-only and unrestricted Type-II intervals separate.

    The 0.9346 cap is an explicit restriction here, not a consequence of
    the four SmoothMod inequalities. Return None when Type I has no room.
    '''
    a, b = p_fix + p_split, r1 + r2
    h = a + b - 1
    t1 = 1 - F(3, 2) * b - p_fix
    if t1 <= 0:
        return None
    smooth = [iv for v in (r1, r2) if not guarded or a + v <= F('0.9346')
              for iv in smooth_kuz_hecke4_d_intervals(p_fix, p_split, v)]
    general = [iv for u in (1 - b, r1, r2) for iv in p52_d_intervals(p_fix, p_split, u)]
    b4 = (b4_afe_exact if guarded else b4_cap)(a, b)
    if b4 > h:
        general.append((max(F(0), h), min(p_split, b4)))
    return min(t1, p_split / 3), p_split / 2, general, smooth


def w8_status(p1, p2, r1, r2):
    '''Return (legacy pooled, guarded pooled, general-only, smooth-only).'''
    pooled = guarded = general = smooth = False
    for args in ((p1, p2, r1, r2), (p2, p1, r1, r2),
                 (r1, r2, p1, p2), (r2, r1, p1, p2)):
        raw = w8_intervals(*args, guarded=False)
        if raw is None:
            continue
        lo, hi, unrestricted, special = raw
        def covers(ivs):
            return any(l < lo and hi < r for l, r in merge_intervals(ivs))
        if not covers(unrestricted + special):
            continue
        pooled = True
        _, _, unrestricted, special = w8_intervals(*args)
        guarded |= covers(unrestricted + special)
        general |= covers(unrestricted)
        smooth |= covers(special)
    return pooled, guarded, general, smooth


def in_w8_smoothmod_core(p1, p2, r1, r2):
    '''Conservative single-class diagnostic. It is not part of the main count.'''
    return w8_status(p1, p2, r1, r2)[2]


def grid(n):
    vals = [F(2 * j + 1, 4 * n) for j in range(n)]
    pairs = list(combinations_with_replacement(vals, 2))
    freq = Counter()
    least = {}
    total = unique_w6 = mixed_orbits = 0
    def miss(label, size, weight):
        if label not in least or size < least[label][0]:
            least[label] = [size, 0, 0]
        if size == least[label][0]:
            least[label][1] += 1
            least[label][2] += weight

    for u, v in combinations_with_replacement(pairs, 2):
        w = (1 + (u[0] != u[1])) * (1 + (v[0] != v[1])) * (1 + (u != v))
        total += w
        a, b = sum(u), sum(v)
        x = u + v
        if min(a, b) < F(1, 2):
            freq['base'] += w
            continue
        if in_w7a_plus(a, b):
            freq['W7A'] += w
            continue
        # If the guard can change a cap, also evaluate the earlier rule.
        accepted = in_w4_plus(*x)
        if 2*(a+b-1) >= min(a,b):
            assert accepted == in_w4_plus(*x, cap=b4_cap), x
        if accepted:
            freq['W4'] += w
            continue
        if in_w5_plus(*x):
            freq['W5'] += w
            continue
        w6 = in_w6_prime_or_smooth(*x)
        w9 = in_w9a_t1d(*x)
        if w9:
            freq['W6' if w6 else 'W9A'] += w
            continue
        if min(a, b) >= F(2, 3):
            pooled = False  # all Type I cutoffs are nonpositive
        else:
            pooled, _, general, smooth = w8_status(*x)
        if w6:
            freq['W6'] += w
            if not pooled:
                unique_w6 += w
            continue
        miss('without_W8', a + b, w)
        if pooled:
            assert not general and not smooth
            mixed_orbits += 1
            freq['W8_mixed'] += w
        else:
            miss('legacy', a + b, w)
    legacy = sum(freq.values())
    safe = legacy - freq['W8_mixed']
    assert total == n ** 4
    print(f'{n}^4: without W8 {safe}/{total}, pooled {legacy}/{total}, '
          f'pooled without W6 {legacy-unique_w6}/{total}, W8-only orbits {mixed_orbits}')
    print('  first hits', dict(freq), 'first misses [sum, orbits, cells]', least)
    return safe, legacy, legacy-unique_w6, mixed_orbits, least


def check():
    # Direct counterexamples to the three unguarded implications.
    p, s, u, v = F(5, 64), F(121, 256), F(1, 4), F(23, 64)
    assert w8_status(p, s, u, v)[0] and not in_w8_smoothmod_core(p, s, u, v)
    _, _, gen, sm = w8_intervals(p, s, u, v, guarded=False)
    def distance(x, ivs):
        assert not any(l <= x <= r for l, r in ivs)
        return min(abs(x - z) for iv in ivs for z in iv)
    assert (distance(s/3, gen), distance(2*s/3, gen), distance(2*s/3, sm)) == (
        F(1, 384), F(25, 768), F(55, 384))
    p, s, d, v = F(1, 128), F(61, 128), F(60, 128), F(1, 2)
    assert any(l < d < r for l, r in smooth_kuz_hecke4_d_intervals(p, s, v))
    assert p + d + 2*(s-d) + v < 1 and p+s+v == F(63, 64) > F('0.9346')
    a, b = F(17, 64), F(7, 8)
    assert b4_cap(a, b) == F(1, 4) and 2*(a+b-1) - a == F(1, 64)
    assert b4_afe_exact(a, b) == 0
    g16 = grid(16)
    g32 = grid(32)
    assert g16[:4] == (52241, 52241, 51341, 0)
    assert g32[:4] == (841990, 842174, 827814, 23)
    assert g16[4]['legacy'] == [F(9, 8), 12, 66]
    assert g32[4]['legacy'] == [F(9, 8), 83, 556]
    assert g32[4]['without_W8'] == [F(9, 8), 94, 644]


if __name__ == '__main__':
    check()

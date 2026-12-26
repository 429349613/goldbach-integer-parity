"""SV-76 rational exponent model and finite-field counterexamples.

The exponent formula is an input to this check. There is no spectral theorem
or estimate on all (possibly degenerate) Newton faces in this module.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, pi

THETA_KS = F(7, 64)


def s2_exact(m1, m2, u1, r=2, smooth_h=False, theta=THETA_KS):
    assert r >= 2
    v1 = m1 - u1
    h = m1 + m2 - 1
    s_diag = (h + u1) / 2
    if smooth_h:
        s_k0 = min(h + (m2 - u1) / 2, (h + u1) / 2) if u1 < 1 - m1 else h + (m2 - u1) / 2
    else:
        s_k0 = m2 / 2
    q_e = 2 * u1
    k_e = m2 - v1
    if k_e < 0:
        s_off = max(s_diag, s_k0)  # no off-diagonal condition in this branch
    else:
        pen_s1 = F(r - 1, 2 * r) * max(F(0), F(1, 2) - q_e)
        pen_kr = F(1, 2 * r) * max(F(0), r * k_e - q_e)
        pen_n0 = max(F(0), h - u1)
        s_off = (h + (m2 + v1) / 2 - u1 - pen_s1 - pen_kr - pen_n0 - theta / r) / 2
    return min(s_diag, s_k0, s_off), (s_diag, s_k0, s_off)



def s3_exact(m1, m2, u1):
    h = m1 + m2 - 1
    assert u1 <= h
    return min((h + u1) / 2, (1 + 2*h - 2*u1 - max(F(0), F(1, 2)-2*u1)) / 4)


def check_s2():
    assert F(233, 192) == F(153, 128) + F(7, 384)
    # 2A. Exact symmetric winning witness m1=m2=29/48, u1=161/768, h=5/24
    m1, m2, u1 = F(29, 48), F(29, 48), F(161, 768)
    h = m1 + m2 - 1
    assert m1 + m2 == F(29, 24) > F(153, 128) and h == F(5, 24)
    s_arb, parts_arb = s2_exact(m1, m2, u1, 2, smooth_h=False)
    s_smo, parts_smo = s2_exact(m1, m2, u1, 2, smooth_h=True)
    assert parts_arb == (F(107, 512), F(29, 96), F(325, 1536))
    assert s_arb - h == F(1, 1536) and s_smo - h == F(1, 1536)


    named = {2: F(233, 192), 3: F(313, 256), 4: F(393, 320), 5: F(473, 384), 10: F(873, 704)}
    for r in range(2, 11):
        ceil_r = F(5, 4) - THETA_KS / (r + 1)
        assert ceil_r == F(80*(r+1)-7, 64*(r+1))
        if r in named:
            assert ceil_r == named[r]
        h_r = ceil_r - 1
        diff_r = F(r - 2, r) * h_r
        eps = F(1, 2000)
        m1_r, m2_r = (ceil_r + diff_r) / 2 - eps, (ceil_r - diff_r) / 2 - eps
        h_t = m1_r + m2_r - 1
        u1_t = h_t + eps / 2
        s_t, _ = s2_exact(m1_r, m2_r, u1_t, r, smooth_h=False)
        assert F(1, 2) < m2_r <= m1_r < F(3, 4) and s_t > h_t

    # 2C. Scope counterexample for arbitrary |eta_h|<=1 outside 2*m1+m2 < 2
    m1_b, m2_b = F(41, 50), F(39, 100)
    h_b = m1_b + m2_b - 1
    assert m1_b + m2_b < F(233, 192) and 2 * m1_b + m2_b > 2
    assert max(s2_exact(m1_b, m2_b, F(k, 200), 2, smooth_h=False)[0] for k in range(43, 100)) < h_b
    assert max(s2_exact(m2_b, m1_b, F(k, 200), 2, smooth_h=False)[0] for k in range(43, 78)) < h_b
    assert s2_exact(m1_b, m2_b, F(22, 100), 2, smooth_h=True)[0] > h_b


    assert (F(1, 3)-F(1, 4))/4 == F(1, 48)
    print("S2 model: symmetric margin 1/1536, r=2..10, normalization discrepancy 1/48")


def check_s3():
    cases = [
        ("TR sym",  F(2, 3), F(2, 3), F(1, 3), F(1, 4)),
        ("TR asym", F(2, 3), F(2, 3), F(1, 4), F(7, 24)),
        ("TL sym",  F(3, 4), F(2, 3), F(3, 8), F(13, 48)),
        ("TL swap", F(2, 3), F(3, 4), F(1, 3), F(7, 24)),
        ("BL sym",  F(3, 4), F(3, 4), F(3, 8), F(5, 16)),
        ("BL last", F(3, 4), F(3, 4), F(13, 32), F(19, 64)),
    ]
    for _, x, y, u, expected in cases:
        assert s3_exact(x, y, u) == expected < x+y-1
    assert s3_exact(F(13, 16), F(13, 16), F(13, 32)) == F(23, 64)
    # u=101, u'=102, H=101, t=2. Cancel the common amplitude in |I_-1|/|I_0|.
    a = 1 + F(102, 101)**2
    gap = ((1 - F(2, 101))**2 - F(2, 101)**2) / a
    ratios = tuple(exp(-pi * float(t*t*gap)) for t in (10, 1, F(1, 10), F(1, 100)))
    assert ratios[0] < 1e-64 < .22 < ratios[1] < .98 < ratios[2] < ratios[3] < 1
    print('S3 model:', [str(row[-1]) for row in cases], 'Gaussian ratios:', ratios)
    return ratios


def check_cycles():
    # 5A. Exact 4D Newton polytope Delta(f) for k=2: 7 facets, Ehrhart [1,9,40,124,306], 4!Vol = 15
    facets = [
        (1, 1, 1, 1), (1, 1, 1, -2), (1, 1, -2, 1), (1, 1, -2, -2),
        (1, -2, 1, 1), (-2, 1, 1, 1), (-2, -2, 1, 1),
    ]
    ehrhart = []
    for t in range(5):
        cnt = 0
        for x1 in range(-t, t + 1):
            for x2 in range(-t, t + 1):
                for y1 in range(-t, t + 1):
                    for y2 in range(-t, t + 1):
                        if all(u[0] * x1 + u[1] * x2 + u[2] * y1 + u[3] * y2 <= t for u in facets):
                            cnt += 1
        ehrhart.append(cnt)
    assert ehrhart == [1, 9, 40, 124, 306]
    diff = list(ehrhart)
    for _ in range(4):
        diff = [diff[i + 1] - diff[i] for i in range(len(diff) - 1)]
    assert diff[0] == 15


    for p in (5, 7, 11, 13, 17, 71):
        inv = [0] + [pow(x, -1, p) for x in range(1, p)]
        for beta, expected in ((2, 1-p*p), (1, p**3-2*p*p+1)):
            freq = Counter()
            for i, j in product(range(1, p), repeat=2):
                f1 = p-1 if (inv[i]-inv[j]) % p == 0 else -1
                f2 = p-1 if (inv[j]-beta*inv[i]) % p == 0 else -1
                freq[(i-j) % p] += f1*f2
            assert sum(freq.values()) == expected
            if beta == 1:
                # Twist (0,0,1,-1). All nonzero frequencies have equal counts,
                # so their roots of unity sum to -1 times a single count.
                assert freq[0] == (p-1)**3 and all(freq[t] == p-2 for t in range(1,p))
                twisted = freq[0] - freq[1]
                assert twisted == (p-1)**3 + 2 - p
                if p == 17:
                    assert expected == 4336 > 15*p*p == 4335
                if p == 71:
                    assert twisted == 342931 > 15*p*p == 75615
    print('Ehrhart', ehrhart, '4! volume 15. Resonant and twisted traces exceed 15p^2 at p=17,71.')


def check():
    check_s2()
    check_s3()
    check_cycles()


if __name__ == '__main__':
    check()

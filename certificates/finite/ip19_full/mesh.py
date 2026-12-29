"""Exact finite grid identities and ideal product weights, not prime estimates."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate

# X=q**n, h0=h=log(q), eta=1/250, zeta=1/200000, delta=1/20.
# Only small index differences are exponentiated. No loop has length n.
q, n = F(1025, 1024), 6*10**19
S, R = n//2-3, n//2+3
M, m0 = n-300, n-1410
J, W, D = M-R, M-5, M-m0
lo, hi = 204*n//1000, 246*n//1000
mid, radius = m0//3, n//200000
b, last = mid-radius, mid+radius


def geometry():
    assert n % 6 == m0 % 3 == 0 and 0 < q-1 < F(1, 1000)
    assert q**(M+5-n) <= F(3, 4) < q**(M+6-n)
    assert q**(m0-3-10-n) < F(1, 4) <= q**(m0-10-n)
    assert W == S+J+1 and 0 < S-J < D
    # N/X <= 1+h0 < q. Include the half-cell offsets of all factors,
    # and verify the two extra index sums M+1,M+2 as well.
    assert q**(2*(m0-5-n)-5) > F(1, 16)
    assert q**(2*(M+2-n)+3) < F(9, 16)
    assert 2*(S+1) < n and 2*(R-1) > n+1
    assert 5*(2*lo-1) > 2*(n+1)
    # K,H: lower two indices i,U-i and a third V or V'.
    low = J+1-D
    assert lo <= hi < low-hi <= S-lo < low and lo+low >= R
    assert low+R == m0+1 and J+R == M and W-D == m0-5
    # G: all slots short, all pairs long, including shifted bottom slots.
    assert lo < b and last+2*D < J and b+lo >= R
    assert M-1-b-lo <= J and 3*mid+D-1 == M-1
    print(f"n={n}, M={M}, m0={m0}, D={D}, S-J={S-J}")


def ideal_capacities():
    """Check n^2/(ijk) weights after removing the common exponential."""
    a, z = F(lo, n), F(hi, n)
    # A_eta = 2 log(z*(1/2-a)/(a*(1/2-z))) < 7/10 by exp's lower polynomial.
    r = F(7, 20)
    assert z*(F(1, 2)-a)/(a*(F(1, 2)-z)) < 1+r+r**2/2+r**3/6
    # K,H: i*(U-i) <= n^2/16; include the two-label perturbation below.
    rate = F(7, 5)*F(19, 20)
    assert F(16*(hi-lo+1), R+D) > rate*F(201, 200)
    # G: s=j+k=M-d-i. For j<k, six times the sharing fraction is
    # 6, 3, or 2 when neither, one, or both partners are >= b.
    # Use monotone endpoints over blocks of s, not a subsample.
    step = n//1000
    for left in range(R, M-b, step):
        right = min(M-1-b, left+step-1)
        top = (right-1)//2
        both = max(0, top-max(lo, b)+1)
        either = max(0, min(top, right-b)-lo+1)
        # Forbid all i through i+D in either partner slot.
        units = 6*((left-1)//2-lo+1)-3*either-both-12*(D+1)
        # i <= M-1-left and j*k <= right^2/4.
        assert F(4*n*n*units, 6*(M-1-left)*right**2) > F(7, 5)
    # Shifted anchors cost at most (i+D)/i times as much. For bottom
    # transfers allow six orders and three possible shifted slots. A shift
    # is determined by the index sum. For sum <= n, n^2/(ijk) >= 27/n.
    # Sum (2*radius+1-|u|) over first offsets u=-radius,...,radius.
    triples = 3*radius**2+3*radius+1
    assert q**D < 3
    bottom = F(6*3*D*(D+1)*n, 2*triples*27)*rate
    assert F(19, 20)*F(b+D, b)+3*bottom < 1  # B-1 >= 1/3
    assert q**(M-W) > 1


def profile(B):
    # Multiply all q^(-d) by the same integer. Start at z_d=1 and spend
    # exactly the total mass from the low end, down to z_d=1-B.
    base = [q.numerator**D]
    for d in range(1, D+1):
        base.append(base[-1]//q.numerator*q.denominator)
        assert base[d]*q.numerator == base[d-1]*q.denominator
    left = B.denominator*sum(base)
    f = []
    for x in base:
        take = min(left, B.numerator*x)
        f.append(B.denominator*x-take)
        left -= take
    assert not left and not sum(f)
    p = next(d for d in range(D+1) if f[d] > 0)
    assert all(x < 0 for x in f[:p]) and all(x > 0 for x in f[p:])
    assert all((B.denominator-B.numerator)*x <= y <= B.denominator*x
               for x, y in zip(base, f, strict=True))
    assert sum(y not in ((B.denominator-B.numerator)*x, B.denominator*x)
               for x, y in zip(base, f, strict=True)) == 1
    # Greedy pairing and an independent check of both marginals.
    need = list(map(abs, f))
    a, d = 0, p
    pairs = []
    while a < p and d <= D:
        t = min(need[a], need[d])
        assert t > 0 and a < d
        pairs.append((a, d, t))
        need[a] -= t
        need[d] -= t
        a += need[a] == 0
        d += need[d] == 0
    assert not any(need) and len(pairs) <= D
    replay = [0]*(D+1)
    for a, d, t in pairs:
        replay[a] -= t
        replay[d] += t
    assert f == replay
    return base, f, pairs, p


def edge_column(B, base, f, pairs):
    # A K diagonal gives a contiguous interval in each projection. Include
    # d=0. S-J high rows and columns each see the whole signed profile.
    rows, cols = Counter(), Counter()
    gross = Counter()
    for d, x in enumerate(f):
        u0 = J+1-d
        v0 = W-d-S
        assert u0 == v0 and W-d-u0 == S
        rows[u0] += x
        rows[S+1] -= x
        cols[v0] += x
        cols[W-d-u0+1] -= x
        gross[1 if x > 0 else -1] += (S-u0+1)*abs(x)
    # Independently compute the H amount from pairs crossing r.
    hrow = Counter()
    for a, d, t in pairs:
        assert R <= R+d-1-a <= R+D-1 and m0 < M-a <= M
        hrow[J-d+1] -= t
        hrow[J-a+1] += t
    # On U=J-r, the H partner R+r-a has sum M-a, 0 <= a <= r.
    # Splitting proportionally to q^(-a) costs at most B-1 per unit.
    used = supply = 0
    for r in range(D):
        supply += base[r]
        used -= f[r]
        assert 0 < used <= (B.numerator-B.denominator)*supply
        assert R+r <= R+D and J-r+R+r == M
    row = col = h = 0
    k = 0
    for i in range(J+1-D, S+2):
        row += rows[i]
        col += cols[i]
        h += hrow[i]
        assert row+h == 0 and row == col
        assert (row > 0 if i <= J else row == 0)
        k += col
    assert 0 < k <= B.denominator*base[0]*D*(D+1)//2
    assert k == gross[1]-gross[-1] == sum(d*x for d, x in enumerate(f))
    assert k == sum((d-a)*t for a, d, t in pairs)
    return cols, k


def correction(f):
    # A synthetic split into two sublabels per high column, in units of
    # 1/400. Only d=0 is unbalanced, and d=D repairs it on an H row.
    for v in range(J+1, S+1):
        assert J < W-v <= S and J+1-D <= W-D-v <= J
        err = min(-f[0], f[D])
        for sign in (-1, 1):
            neg = 200*f[0]+sign*err
            pos = 200*f[D]-sign*err
            assert 0 < -neg <= -201*f[0] and 0 < pos <= 201*f[D]
            assert neg+pos == 200*(f[0]+f[D])


def transfer(cols, k, pairs):
    # Three times the masses for one arbitrary bottom template. Integer
    # keys are absolute indices. A key (s,r) denotes v_s + r, keeping slots
    # separate until after cancellation, even for coincident bottom cells.
    diff = Counter({i: 3*t for i, t in cols.items()})
    shifts = [0]*(D+1)
    for a, d, t in pairs:
        step = d-a
        assert m0 <= M-d < M-a <= M and last <= J-d
        # Difference arrays for [v_s,J-d] and [v_s+step,J-a].
        for s in range(3):
            diff[s, 0] += t
            diff[J-d+1] -= t
            diff[s, step] -= t
            diff[J-a+1] += t
        shifts[0] += t
        shifts[step] -= t
    # Add two copies of the starting triple and subtract three families
    # of shifted triples. A single index r occupies [r,r+1).
    for s in range(3):
        diff[s, 0] += 2*k
        diff[s, 1] -= 2*k
    total = 0
    for r, y in enumerate(accumulate(shifts)):
        if not y:
            continue
        assert y > 0 and m0 <= m0+r < M and last+r <= J
        total += y
        for shifted in range(3):
            for s in range(3):
                offset = r if s == shifted else 0
                diff[s, offset] -= y
                diff[s, offset+1] += y
    assert total == k and 2*k-3*total == -k
    assert not any(diff.values())


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    geometry()
    ideal_capacities()
    for B in (F(4, 3), F(2), F(5)):
        base, f, pairs, p = profile(B)
        assert f[0] == (B.denominator-B.numerator)*q.numerator**D
        assert f[D] == B.denominator*q.denominator**D
        cols, k = edge_column(B, base, f, pairs)
        correction(f)
        transfer(cols, k, pairs)
        whole = k//(B.denominator*q.numerator**D)
        expected = {F(4, 3): (703, 98690), F(2): (412, 179717), F(5): (146, 261878)}
        assert (p, whole) == expected[B] and len(pairs) == 1110
        print(f"B={B}, first positive d={p}, pairs={len(pairs)}, floor(k/C*)={whole}")
    print("PASS: finite grid algebra, geometry and ideal weights only.")


if __name__ == "__main__":
    check()

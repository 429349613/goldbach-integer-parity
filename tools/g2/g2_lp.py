# g2_lp.py — 固定分母的 G2 线性规划。
# 变量：每个 p 的权 w(p)≥0（不再只改小因子权，R5 上也可改）。
# 约束（对真实世界 w≡1 的数据逐项匹配，容差 eps 相对 + a0 绝对）：
#   C1 总质量 Σw=π；C2 粗糙质量 Σ_{R5}w=S_true（使 G2 线性）；
#   C3 Type I：所有无平方 d≤√N，A_d(w)=Σ_{d|N−p}w 匹配真值（逐行有限检验）；
#   C4 素数侧小模：q≤29 的所有剩余类 a mod q，Σ_{p≡a}w 匹配；
#   C5 Σμ(N−p)w、Σλ(N−p)w 匹配（容差 0.002π）；
#   C6（可选，双线性/二次）：所有 q1<q2∈Q, q1q2≤N，A_{q1q2}(w) 匹配；
#   C7（可选）：Σ_{R5}w·ω_Q 本身不加约束——G2 是目标。
# 素数对：mode='zero'（Goldbach 对权 0，反例型）/'double'（权 2，ν⁻ 镜像）/'free'。
# 目标：min（或 max）G2 有号 = Σ_{R5}w(ω_Q−H)/S_true。
HELD_LP = [1000006, 3000002]
import numpy as np, math, json, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
from g2_scan import spf_sieve

def build(N, spf, isprime):
    ps = np.nonzero(isprime[3:N - 1])[0] + 3
    n = (N - ps).astype(np.int64); m = len(n)
    L = math.log(N); z = N ** 0.2; sq = math.sqrt(N)
    cur = n.copy(); Om = np.zeros(m, np.int32); last = np.zeros(m, np.int64); P1 = spf[n].astype(np.int64)
    sqf = np.ones(m, bool); fac = [[] for _ in range(m)]
    active = cur > 1
    while active.any():
        a = np.nonzero(active)[0]; p = spf[cur[a]].astype(np.int64)
        rep = p == last[a]; sqf[a[rep]] = False
        for i, pp in zip(a[~rep], p[~rep]): fac[i].append(int(pp))
        Om[a] += 1; last[a] = p; cur[a] //= p; active = cur > 1
    lam = np.where(Om % 2 == 0, 1.0, -1.0); mu = np.where(sqf, lam, 0.0)
    R5 = P1 > z
    Q = [q for q in range(int(z) + 1, int(sq) + 1) if isprime[q]]; Qset = set(Q)
    H = sum(1.0 / (q - 1) for q in Q)
    omQ = np.array([sum(1 for f in fs if f in Qset) for fs in fac])
    isP = Om == 1
    # C3: 无平方 d≤√N
    D = int(sq); rows = []; cols = []; dl = []
    for i, fs in enumerate(fac):
        ds = [1]
        for f in fs:
            if f > D: break
            ds += [d * f for d in ds if d * f <= D]
        for d in ds:
            if d > 1: rows.append(d); cols.append(i)
    rows = np.array(rows); cols = np.array(cols)
    ud, rinv = np.unique(rows, return_inverse=True)
    A3 = csr_matrix((np.ones(len(cols)), (rinv, cols)), shape=(len(ud), m))
    # C6: q1<q2∈Q, q1q2≤N
    pr = {}; pc = []; prr = []
    for i, fs in enumerate(fac):
        qq = [f for f in fs if f in Qset]
        for x in range(len(qq)):
            for y in range(x + 1, len(qq)):
                key = (qq[x], qq[y]); k = pr.setdefault(key, len(pr)); prr.append(k); pc.append(i)
    A6 = csr_matrix((np.ones(len(pc)), (prr, pc)), shape=(max(len(pr), 1), m))
    # C4
    blocks = []
    for q in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
        r = ps % q; blocks.append(csr_matrix((np.ones(m), (r, np.arange(m))), shape=(q, m)))
    A4 = vstack(blocks).tocsr()
    return dict(N=N, m=m, R5=R5, omQ=omQ, H=H, isP=isP, mu=mu, lam=lam, Om=Om, P1=P1, A3=A3, A4=A4, A6=A6,
                nQ=len(Q), n_d=len(ud), n_pairs=len(pr), z=z, sq=sq)

def solve(B, mode='zero', eps=0.02, a0=2.0, use_pairs=False, sense='min', eps_pairs=None, cap=None, ksig=None):
    m = B['m']; R5 = B['R5']; S_true = float(R5.sum()); one = np.ones(m)
    c = (R5 * (B['omQ'] - B['H'])) / S_true
    if sense == 'max': c = -c
    Aeq = [csr_matrix(one[None, :]), csr_matrix(R5.astype(float)[None, :])]; beq = [m, S_true]
    blocks = [(B['A3'], eps), (B['A4'], eps)]
    if use_pairs: blocks.append((B['A6'], eps if eps_pairs is None else eps_pairs))
    Aub = []; bub = []
    for A, e in blocks:
        t = A @ one; tol = e * t + a0 if ksig is None else ksig * np.sqrt(t) + a0   # ksig：按 Poisson 噪声尺度放宽
        Aub += [A, -A]; bub += [t + tol, -(t - tol)]
    for v in [B['mu'], B['lam']]:
        t = v.sum(); tol = 0.002 * m
        Aub += [csr_matrix(v[None, :]), csr_matrix(-v[None, :])]; bub += [[t + tol], [-(t - tol)]]
    Aub = vstack(Aub).tocsr(); bub = np.concatenate([np.atleast_1d(np.asarray(b, float)) for b in bub])
    Aeq = vstack(Aeq).tocsr(); beq = np.array(beq, float)
    lo = np.zeros(m); hi = np.full(m, np.inf if cap is None else float(cap))
    if mode == 'zero': hi[B['isP']] = 0.0
    elif mode == 'double': lo[B['isP']] = 2.0; hi[B['isP']] = 2.0
    t0 = time.time()
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=np.c_[lo, hi], method='highs')
    out = dict(mode=mode, eps=eps, a0=a0, pairs=use_pairs, sense=sense, cap=cap, ksig=ksig, status=int(res.status), msg=res.message[:80], sec=time.time() - t0)
    if res.status == 0:
        w = res.x; out['G2'] = float(((R5 * (B['omQ'] - B['H'])) * w).sum() / S_true)
        out['floor'] = 1 - B['H']
        out['r_w'] = float((w * B['isP']).sum())
        wr = w * R5
        out['mass_R5_by_Om'] = {int(k): float(wr[B['Om'] == k].sum() / S_true) for k in range(1, 6)}
        out['X_over_S'] = float((wr * (~B['isP']) * (B['omQ'] - 1)).sum() / S_true)
        out['w_max'] = float(w.max()); out['frac_zero'] = float((w < 1e-9).mean())
    return out

if __name__ == '__main__':
    CAPRUN = 'cap' in sys.argv; NOISE = 'noise' in sys.argv; args = [a for a in sys.argv[1:] if a not in ('cap', 'noise')]
    Ns = [int(a) for a in args] or HELD_LP
    for N in Ns: assert N in HELD_LP
    NMAX = max(Ns) + 2
    spf = spf_sieve(NMAX); isprime = (spf == np.arange(NMAX + 1)); isprime[:2] = False
    allres = {}
    for N in Ns:
        B = build(N, spf, isprime)
        info = dict(N=N, m=B['m'], H=B['H'], floor=1 - B['H'], n_d=B['n_d'], n_pairs=B['n_pairs'], S_true=int(B['R5'].sum()), G_all=int(B['isP'].sum()))
        print(json.dumps(info), flush=True)
        runs = []
        KW = [dict(mode='zero'), dict(mode='zero', use_pairs=True), dict(mode='zero', use_pairs=True, eps=0.005, a0=1.0),
              dict(mode='zero', sense='max'), dict(mode='free'), dict(mode='double'), dict(mode='double', sense='max'),
              dict(mode='double', use_pairs=True)]
        if CAPRUN:
            KW = [dict(mode='zero', cap=2), dict(mode='zero', cap=3), dict(mode='zero', cap=2, use_pairs=True),
                  dict(mode='zero', cap=2, sense='max'), dict(mode='double', cap=3)]
        if NOISE:
            KW = [dict(mode='zero', cap=2, ksig=3.0, a0=2.0), dict(mode='zero', cap=2, ksig=3.0, a0=2.0, use_pairs=True),
                  dict(mode='zero', ksig=1.0, a0=0.5, use_pairs=True)]
        for kw in KW:
            r = solve(B, **kw); runs.append(r); print(json.dumps(r), flush=True)
        allres[N] = dict(info=info, runs=runs)
        json.dump(allres[N], open(f'g2_lp_{N}{"_cap" if CAPRUN else ""}{"_noise" if NOISE else ""}.json', 'w'), indent=1)

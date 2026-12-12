# G2 finite scan.
# G2 统计量的精确定义、下限恒等式核验、N 缩放与分解。
# 定义（z=N^{1/5}，Q=素数 q∈(z,√N]，R5={p: P⁻(N−p)>z}，权 w(p)≥0）：
#   S_w=Σ_{p∈R5} w(p)；S_q(w)=Σ_{p∈R5, q|N−p} w(p)；Δ_q=S_q−S_w/(q−1)；H=Σ_{q∈Q}1/(q−1)
#   G2 有号 = Σ_qΔ_q/S_w = Σ_{R5} w·ω_Q(N−p)/S_w − H；G2 绝对 = Σ_q|Δ_q|/S_w
#   H_E = Σ_{q∈E}1/(q−1)，E={q: (q−1)S_q/S_w > 1+0.02}；H_E* 用 Buchstab 中心 ρ(t_q)=ω(5(1−t_q))/ω(5)
# 恒等式：S_w−Σ_qS_q = G_w − X_w，G_w=Σ w·1[N−p 素数>√N]，X_w=Σ_{R5 合数} w·(ω_Q−1)≥0（每个 R5 合数的最小素因子∈Q）
#   ⇒ 任何在 Goldbach 对上取 0 的权：G2 有号 = (1−H) + X_w/S_w ≥ 1−H。
# Fixed test cases.
HELD_OUT = [1000006, 3000002, 9699690, 10000004, 19399380, 30000002, 33554432, 38798760, 60000002]
import numpy as np, math, json, sys, time
SEED = 20261209

def spf_sieve(n):
    spf = np.zeros(n + 1, dtype=np.int32); spf[2::2] = 2
    for p in range(3, int(n ** 0.5) + 1, 2):
        if spf[p] == 0:
            sl = spf[p * p::2 * p]; sl[sl == 0] = p
    idx = np.nonzero(spf == 0)[0]; spf[idx] = idx.astype(np.int32); spf[0] = 0; spf[1] = 1
    return spf

def buchstab(umax=6.0, h=1e-4):
    # ω(u)=1/u on [1,2]; (uω)'=ω(u−1)
    n = int(round((umax - 1) / h)) + 1; u = 1 + h * np.arange(n); w = np.zeros(n)
    k2 = int(round(1 / h)); w[:k2 + 1] = 1 / u[:k2 + 1]
    F = u[k2] * w[k2]
    for i in range(k2 + 1, n):
        # trapezoid on ω(u−1)
        F += 0.5 * h * (w[i - k2 - 1] + w[i - k2]); w[i] = F / u[i]
    return lambda x: np.interp(x, u, w)

OMEGA = buchstab()

def analyse(N, spf, isprime):
    t0 = time.time()
    ps = np.nonzero(isprime[3:N - 1])[0] + 3
    n = (N - ps).astype(np.int64); m = len(n)
    L = math.log(N); z = N ** 0.2; sq = math.sqrt(N)
    cur = n.copy(); Om = np.zeros(m, np.int32); last = np.zeros(m, np.int64); P1 = spf[n].astype(np.int64)
    qsl = []; idl = []; active = cur > 1
    while active.any():
        a = np.nonzero(active)[0]; p = spf[cur[a]].astype(np.int64)
        new = p != last[a]; qsl.append(p[new]); idl.append(a[new])
        Om[a] += 1; last[a] = p; cur[a] //= p; active = cur > 1
    qs = np.concatenate(qsl); ids = np.concatenate(idl)
    lam = np.where(Om % 2 == 0, 1.0, -1.0)
    R5 = P1 > z
    inQ = (qs > z) & (qs <= sq)
    omQ = np.bincount(ids[inQ], minlength=m)          # ω_Q(N−p)
    Qall = np.array([q for q in range(int(z) + 1, int(sq) + 1) if isprime[q]], dtype=np.int64)
    H = float((1.0 / (Qall - 1)).sum())
    tq = np.log(Qall) / L; rho = OMEGA(5 * (1 - tq)) / OMEGA(5.0)
    D_drift_N = float(((rho - 1) / (Qall - 1)).sum())
    qpos = -np.ones(int(sq) + 2, np.int64); qpos[Qall] = np.arange(len(Qall))
    isP = (Om == 1); Gbig = isP & (n > sq)
    S_true = int(R5.sum())
    U = None
    weights = {'true': np.ones(m), 'nu': 1 + lam, 'numinus': 1 - lam}
    rng = np.random.default_rng(SEED); weights['Ar'] = 1 + rng.choice([-1., 1.], size=m)
    out = dict(N=N, pi=m, z=z, H=H, floor=1 - H, D_drift_N=D_drift_N, nQ=int(len(Qall)),
               S_true=S_true, G_true=int(Gbig.sum()), Om_counts_R5={int(k): int(((Om == k) & R5).sum()) for k in range(1, 6)})
    segs = [(0.2, 0.25), (0.25, 1 / 3), (1 / 3, 0.4), (0.4, 0.5 + 1e-9)]
    pminb = [(z, N ** 0.25), (N ** 0.25, N ** (1 / 3)), (N ** (1 / 3), sq), (sq, N)]
    for name, w in weights.items():
        wr = w * R5; Sw = float(wr.sum())
        Sq = np.bincount(qpos[qs[inQ]], weights=wr[ids[inQ]], minlength=len(Qall))
        Dq = Sq - Sw / (Qall - 1); Dqs = Sq - rho * Sw / (Qall - 1)
        beta = (Qall - 1) * Sq / Sw - 1; betas = (Qall - 1) * Sq / Sw - rho
        G_w = float((w * Gbig).sum()); X_w = float((wr * (~isP) * (omQ - 1)).sum())
        res = dict(S_w=Sw, S_w_over_Strue=Sw / S_true, G2_signed=float(Dq.sum() / Sw), G2_abs=float(np.abs(Dq).sum() / Sw),
                   G2star_signed=float(Dqs.sum() / Sw), G2star_abs=float(np.abs(Dqs).sum() / Sw),
                   H_E=float((1 / (Qall[beta > 0.02] - 1)).sum()), H_Estar=float((1 / (Qall[betas > 0.02] - 1)).sum()),
                   G_over_S=G_w / Sw, X_over_S=X_w / Sw,
                   identity_check=float((Sw - Sq.sum()) - (G_w - X_w)),
                   margin_floor_minus_G2=float((1 - H) - Dq.sum() / Sw))
        # 按 q 段分解 Σ_qΔ_q/S_w
        res['seg_G2'] = {f'{a:.3f}-{b:.3f}': float(Dq[(tq > a) & (tq <= b)].sum() / Sw) for a, b in segs}
        # 按 Ω 分解 Σ_{R5} w(ω_Q−H)/S_w
        res['Om_G2'] = {int(k): float((wr * (Om == k) * (omQ - H)).sum() / Sw) for k in range(1, 6)}
        # 按 P⁻ 所在带分解
        res['Pmin_G2'] = {f'({math.log(a)/L:.3f},{math.log(b)/L:.3f}]': float((wr * (P1 > a) * (P1 <= b) * (omQ - H)).sum() / Sw) for a, b in pminb}
        out[name] = res
    # 真值的 ω_Q 分布（R5 内）
    out['omQ_dist_true'] = {f'Om{k}': {int(j): int(((Om == k) & R5 & (omQ == j)).sum()) for j in range(0, 5)} for k in range(1, 5)}
    out['sec'] = time.time() - t0
    return out

if __name__ == '__main__':
    Ns = [int(a) for a in sys.argv[1:]] or HELD_OUT
    for N in Ns: assert N in HELD_OUT, 'only held-out N'
    NMAX = max(Ns) + 2
    spf = spf_sieve(NMAX); isprime = (spf == np.arange(NMAX + 1)); isprime[:2] = False
    allout = {}
    for N in Ns:
        o = analyse(N, spf, isprime); allout[N] = o
        json.dump(o, open(f'g2_scan_{N}.json', 'w'), indent=1)
        print(N, 'H=%.4f floor=%.4f' % (o['H'], o['floor']),
              ' '.join(f"{k}:G2={o[k]['G2_signed']:+.4f}/abs={o[k]['G2_abs']:.4f}/HE={o[k]['H_E']:.3f}/HE*={o[k]['H_Estar']:.3f}" for k in ['true', 'nu', 'numinus', 'Ar']),
              'G/S=%.4f X/S=%.4f id=%.2g sec=%.1f' % (o['true']['G_over_S'], o['true']['X_over_S'], o['true']['identity_check'], o['sec']), flush=True)

# 对手权的有限线性规划。
# 目的：给定偶数 N 和一个对素数权 w=(w_p)_{p<N} 的统计量 F，在"给定的有限约束"约束集 C 下求 F 的 min/max：
#   (a) C ∩ {Goldbach 权=0}（反例型对手）；(b) C ∩ {Goldbach 权=2}（ν⁻ 型镜像）；与真实世界 w≡1 的 F 比较，
#   按约束档逐级加（BASE→T1→BV→MU→BIL），给出判词：重述 / 给定的有限约束可区分（哪档）/ 看不见（及"被哪档钉住"）。
# 统计量协议（见 README）：stat(ctx) -> dict(name, c, M, e, e_scale, den, const, unit, note, extra)
#   F(w) = ( c·w + Σ_k |M_k w − e_k·s(w)| ) / (den·w) + const，s(w) = 1（'one'）/ Σw（'mass'）/ den·w（'den'）。
#   den 缺省时不除；比值型用 Charnes–Cooper 齐次化（y=w/(den·w)，精确，不需要固定分母）。
#   含 |·| 的统计量：min 用拆正负部（u≥±(Mw−e)）精确求；max 非凸，只给"按真实世界符号模式"的下界。
# 约束档（容差：相对 eps＋绝对 a0；或 --ksig 时 ksig·√t＋a0 的 Poisson 噪声尺度）：
#   BASE  w≥0，Σw=π（＋可选 w≤W）
#   T1    Type I：所有无平方 d≤D 的 A_d(w)=Σ_{d|N−p}w_p 逐行匹配真实世界（D=√N，或 --t1-level bv 时 √N/log²N）
#   BV    素数侧：q≤qbv 的全部剩余类 p≡a (mod q) 逐行匹配；外加 BV 的 L1 形式
#         Σ_{q≤√N, q∤N 奇素数} |A_q(w) − Σw/(q−1)| ≤ bv_slack·(真实世界同量)+a0
#   MU    |Σμ(N−p)w − 真值| ≤ mu_tol·π，Σλ 同
#   BIL   双线性：q1<q2 ∈ (N^{1/5},√N] 素数，A_{q1q2}(w) 逐行匹配
import numpy as np, math, json, sys, time, argparse
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix, vstack, hstack, identity

TIER_ORDER = ['BASE', 'T1', 'BV', 'MU', 'BIL']

def spf_sieve(n):
    spf = np.zeros(n + 1, dtype=np.int32); spf[2::2] = 2
    for p in range(3, int(n ** 0.5) + 1, 2):
        if spf[p] == 0:
            sl = spf[p * p::2 * p]; sl[sl == 0] = p
    idx = np.nonzero(spf == 0)[0]; spf[idx] = idx.astype(np.int32); spf[0] = 0; spf[1] = 1
    return spf

class Ctx:
    """N 的全部算术数据。p 取 3≤p≤N−2 的素数，n=N−p。"""
    def __init__(self, N, spf=None, seed=20261209):
        assert N % 2 == 0 and N >= 1000
        if spf is None or len(spf) < N + 1: spf = spf_sieve(N + 2)
        isprime = spf == np.arange(len(spf)); isprime[:2] = False
        self.N = N; self.isprime = isprime; self.spf = spf
        ps = np.nonzero(isprime[3:N - 1])[0] + 3
        n = (N - ps).astype(np.int64); m = len(n)
        self.ps, self.n, self.m, self.pi = ps, n, m, float(m)
        self.logN = math.log(N); self.sqrtN = math.sqrt(N)
        cur = n.copy(); Om = np.zeros(m, np.int32); last = np.zeros(m, np.int64)
        sqf = np.ones(m, bool); fac = [[] for _ in range(m)]
        active = cur > 1
        while active.any():
            a = np.nonzero(active)[0]; p = spf[cur[a]].astype(np.int64)
            rep = p == last[a]; sqf[a[rep]] = False
            for i, pp in zip(a[~rep], p[~rep]): fac[i].append(int(pp))
            Om[a] += 1; last[a] = p; cur[a] //= p; active = cur > 1
        self.fac, self.Om, self.sqf = fac, Om, sqf
        self.P1 = spf[n].astype(np.int64)                       # 最小素因子 P⁻(n)
        self.lam = np.where(Om % 2 == 0, 1.0, -1.0); self.mu = np.where(sqf, self.lam, 0.0)
        self.isG = Om == 1                                     # Goldbach 对：N−p 为素数
        self.G_true = int(self.isG.sum())
        # 无平方 d≤√N 的整除对（d|n），供 Type I / BV / 统计量共用
        D = int(self.sqrtN); dd = []; ii = []
        for i, fs in enumerate(fac):
            ds = [1]
            for f in fs:
                if f > D: break
                ds += [d * f for d in ds if d * f <= D]
            for d in ds[1:]: dd.append(d); ii.append(i)
        self.div_d = np.array(dd, np.int64); self.div_i = np.array(ii, np.int64)
        # 奇异级数与 U=𝔖N/log²N
        C2 = 0.6601618158468696; prod = 1.0
        for q in set(fac_of(N, spf)):
            if q > 2: prod *= (q - 1) / (q - 2)
        self.Sing = 2 * C2 * prod; self.U = self.Sing * N / self.logN ** 2
        self.rng = np.random.default_rng(seed)
        self._adv = None

    def primes_in(self, a, b):
        """素数 q，a<q≤b。"""
        lo = int(math.floor(a)) + 1; hi = int(math.floor(b))
        return [q for q in range(max(lo, 2), hi + 1) if self.isprime[q]]

    def rows_div(self, dlist, mask=None):
        """k×m 稀疏阵，第 j 行 = 1[d_j | n]·mask。d_j 须为无平方且 ≤√N。"""
        dl = np.asarray(dlist, np.int64); order = np.argsort(dl); ds = dl[order]
        pos = np.searchsorted(ds, self.div_d); pos[pos >= len(ds)] = 0
        ok = ds[pos] == self.div_d
        r = order[pos[ok]]; c = self.div_i[ok]
        if mask is not None:
            keep = np.asarray(mask, bool)[c]; r, c = r[keep], c[keep]
        return csr_matrix((np.ones(len(r)), (r, c)), shape=(len(dl), self.m))

    def omega_in(self, qs):
        S = set(qs); return np.array([sum(1 for f in fs if f in S) for fs in self.fac], float)

    def pair_rows(self, qs):
        """双线性：q1<q2∈qs 同时整除 n 的指示行。"""
        S = set(qs); key = {}; rr = []; cc = []
        for i, fs in enumerate(self.fac):
            qq = [f for f in fs if f in S]
            for x in range(len(qq)):
                for y in range(x + 1, len(qq)):
                    k = key.setdefault((qq[x], qq[y]), len(key)); rr.append(k); cc.append(i)
        return csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(max(len(key), 1), self.m)), list(key)

    def adversaries(self):
        """命名对手面板。"""
        if self._adv is not None: return self._adv
        N, lam, P1 = self.N, self.lam, self.P1
        adv = {'true': np.ones(self.m), 'nu': 1 + lam, 'nu_minus': 1 - lam,
               'nu_rough': 1 + lam * (P1 > N ** (1 / 3))}
        for k in (6, 8, 10): adv[f'nusharp_{k}'] = 1 + lam * (P1 > N ** (1 / k))
        xi = np.where(np.random.default_rng(20261209).random(self.m) < 0.5, -1.0, 1.0)
        adv['Ar_ctrl'] = 1 + xi * ((P1 > N ** 0.2) & (~self.isG))      # 对照：粗糙合数上独立 ±1，保留素数对
        self._adv = adv; return adv

def fac_of(N, spf):
    out = []; x = N
    while x > 1:
        p = int(spf[x]); out.append(p); x //= p
    return out

# ---------------- 约束档 ----------------
def tier_blocks(ctx, tiers, eps=0.02, a0=2.0, ksig=3.0, qbv=29, bv_slack=2.0, mu_tol=0.002, t1_level='sqrt'):
    one = np.ones(ctx.m); blocks = []
    def tolf(t): return (eps * np.abs(t) + a0) if ksig is None else (ksig * np.sqrt(np.abs(t)) + a0)
    def rows(tier, name, A):
        A = A.tocsr(); t = A @ one; blocks.append(dict(tier=tier, kind='rows', name=name, A=A, t=t, tol=tolf(t)))
    if 'T1' in tiers:
        D = ctx.sqrtN if t1_level == 'sqrt' else ctx.sqrtN / ctx.logN ** 2
        ds = np.unique(ctx.div_d[ctx.div_d <= D])
        rows('T1', f'A_d, 无平方 d≤{D:.0f}（{len(ds)} 行）', ctx.rows_div(ds))
    if 'BV' in tiers:
        rr = []; cc = []; k = 0
        for q in ctx.primes_in(2, qbv):
            r = ctx.ps % q
            for a in range(1, q):
                idx = np.nonzero(r == a)[0]; rr += [k] * len(idx); cc += list(idx); k += 1
        rows('BV', f'p≡a mod q, q≤{qbv} 全剩余类（{k} 行）', csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(k, ctx.m)))
        qs = [q for q in ctx.primes_in(2, ctx.sqrtN) if ctx.N % q != 0]
        M = ctx.rows_div(qs); e = np.array([1.0 / (q - 1) for q in qs])
        L1 = float(np.abs(M @ one - e * ctx.pi).sum())
        blocks.append(dict(tier='BV', kind='l1', name=f'BV-L1: Σ_q≤√N |A_q−Σw/(q−1)|（{len(qs)} 个 q），界={bv_slack}×真值{L1:.1f}+a0',
                           M=M, e=e, e_scale='mass', B=bv_slack * L1 + a0))
    if 'MU' in tiers:
        for nm, v in (('mu', ctx.mu), ('lam', ctx.lam)):
            blocks.append(dict(tier='MU', kind='rows', name=f'Σ{nm}(N−p)w（容差 {mu_tol}π）', A=csr_matrix(v[None, :]),
                               t=np.array([v.sum()]), tol=np.array([mu_tol * ctx.pi])))
    if 'BIL' in tiers:
        Q = ctx.primes_in(ctx.N ** 0.2, ctx.sqrtN); A6, keys = ctx.pair_rows(Q)
        rows('BIL', f'A_(q1q2), q1<q2∈(N^1/5,√N]（{len(keys)} 行）', A6)
    return blocks

def scal(kind, w, stat, pi_unused=None):
    if kind == 'one': return 1.0
    if kind == 'mass': return float(w.sum())
    if kind == 'den': return float(stat['den'] @ w)
    raise ValueError(kind)

def eval_F(stat, w):
    v = 0.0
    if stat.get('c') is not None: v += float(stat['c'] @ w)
    if stat.get('M') is not None:
        v += float(np.abs(stat['M'] @ w - stat['e'] * scal(stat.get('e_scale', 'one'), w, stat)).sum())
    if stat.get('den') is not None: v /= float(stat['den'] @ w)
    return v + stat.get('const', 0.0)

def block_violation(b, w):
    if b['kind'] == 'rows':
        dev = np.abs(b['A'] @ w - b['t']); r = dev / b['tol']
        return dict(max_ratio=float(r.max()), frac_viol=float((r > 1).mean()))
    s = float(w.sum()) if b['e_scale'] == 'mass' else 1.0
    L = float(np.abs(b['M'] @ w - b['e'] * s).sum())
    return dict(max_ratio=L / b['B'], frac_viol=float(L > b['B']))

# ---------------- LP（Charnes–Cooper 齐次化） ----------------
def solve_lp(ctx_m, ctx_pi, isG, stat, blocks, mode='zero', sense='min', cap=None, method='highs'):
    m = ctx_m; has_den = stat.get('den') is not None
    c = stat.get('c'); M = stat.get('M'); e = stat.get('e'); es = stat.get('e_scale', 'one')
    use_abs_obj = M is not None and sense == 'min'
    l1b = [b for b in blocks if b['kind'] == 'l1']; rowb = [b for b in blocks if b['kind'] == 'rows']
    ko = M.shape[0] if use_abs_obj else 0
    kv = [b['M'].shape[0] for b in l1b]; KV = sum(kv)
    nvar = m + ko + KV + 1; it = nvar - 1
    def kt(scale):   # 偏移项 e·s(w) 在 y 空间的 (τ 系数, 常数)
        if scale == 'one': return 1.0, 0.0
        if scale == 'mass': return ctx_pi, 0.0
        if scale == 'den': return 0.0, 1.0
    def H(Ay=None, Au=None, Av=None, tau=None, k=None):
        parts = [Ay if Ay is not None else csr_matrix((k, m)),
                 Au if Au is not None else csr_matrix((k, ko)),
                 Av if Av is not None else csr_matrix((k, KV)),
                 csr_matrix(np.asarray(tau, float).reshape(-1, 1)) if tau is not None else csr_matrix((k, 1))]
        return hstack(parts, format='csr')
    Aub = []; bub = []; Aeq = []; beq = []
    for b in rowb:
        k = b['A'].shape[0]
        Aub += [H(Ay=b['A'], tau=-(b['t'] + b['tol']), k=k), H(Ay=-b['A'], tau=(b['t'] - b['tol']), k=k)]
        bub += [np.zeros(k), np.zeros(k)]
    off = 0
    for b, kk in zip(l1b, kv):
        at, ac = kt(b['e_scale']); I = identity(kk, format='csr')
        Iv = hstack([csr_matrix((kk, off)), I, csr_matrix((kk, KV - off - kk))], format='csr')
        Aub += [H(Ay=b['M'], Av=-Iv, tau=-b['e'] * at, k=kk), H(Ay=-b['M'], Av=-Iv, tau=b['e'] * at, k=kk)]
        bub += [b['e'] * ac, -b['e'] * ac]
        sumv = csr_matrix(np.r_[np.zeros(off), np.ones(kk), np.zeros(KV - off - kk)][None, :])
        Aub.append(H(Av=sumv, tau=[-b['B']], k=1)); bub.append(np.zeros(1)); off += kk
    obj = np.zeros(nvar); sgn = 1.0 if sense == 'min' else -1.0
    if c is not None: obj[:m] += sgn * c
    if M is not None:
        at, ac = kt(es)
        if use_abs_obj:
            Iu = identity(ko, format='csr')
            Aub += [H(Ay=M, Au=-Iu, tau=-e * at, k=ko), H(Ay=-M, Au=-Iu, tau=e * at, k=ko)]
            bub += [e * ac, -e * ac]; obj[m:m + ko] = 1.0
        else:   # max：按真实世界符号模式 s 线性化（给 max 的下界）
            s = stat['_sign']; obj[:m] += sgn * (s @ M); obj[it] += sgn * (-(s @ e) * at)
    Aeq.append(H(Ay=csr_matrix(np.ones(m)[None, :]), tau=[-ctx_pi], k=1)); beq.append(np.zeros(1))
    lo = np.zeros(nvar); hi = np.full(nvar, np.inf)
    if has_den:
        Aeq.append(H(Ay=csr_matrix(stat['den'][None, :]), k=1)); beq.append(np.ones(1))
    else:
        lo[it] = hi[it] = 1.0
    Gi = np.nonzero(isG)[0]
    if mode == 'zero': hi[Gi] = 0.0
    elif mode == 'double':
        kg = len(Gi); Ag = csr_matrix((np.ones(kg), (np.arange(kg), Gi)), shape=(kg, m))
        Aeq.append(H(Ay=Ag, tau=np.full(kg, -2.0), k=kg)); beq.append(np.zeros(kg))
    if cap is not None:
        if has_den:
            Aub.append(H(Ay=identity(m, format='csr'), tau=np.full(m, -float(cap)), k=m)); bub.append(np.zeros(m))
        else:
            hi[:m] = np.minimum(hi[:m], float(cap));
            if mode == 'double': pass
    Aub = vstack(Aub, format='csr') if Aub else None; bub = np.concatenate(bub) if bub else None
    Aeq = vstack(Aeq, format='csr'); beq = np.concatenate(beq)
    t0 = time.time()
    res = linprog(obj, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=np.c_[lo, hi], method=method)
    out = dict(mode=mode, sense=sense, status=int(res.status), msg=str(res.message)[:90], sec=round(time.time() - t0, 2))
    if res.status == 0:
        x = res.x; tau = x[it]; w = x[:m] / tau if tau > 0 else x[:m]
        out['w'] = w; out['tau'] = float(tau)
        try:
            rc = np.asarray(res.lower.marginals) + np.asarray(res.upper.marginals)
            tau_ref = 1.0 / float(stat['den'].sum()) if has_den else 1.0          # 按真实世界分母换算
            out['sensG'] = (sgn * rc[:m][Gi] * tau_ref) if mode == 'zero' else None   # ∂F/∂w_p（p∈G），对偶线性化
        except Exception:
            out['sensG'] = None
    return out

def _job(args):
    (m, pi, isG, stat, blocks, mode, sense, cap, method, tag) = args
    r = solve_lp(m, pi, isG, stat, blocks, mode, sense, cap, method); r['tag'] = tag
    return r

# ---------------- 闸门 ----------------
def gate(ctx, stat, tiers=TIER_ORDER, cap=None, jobs=1, method='highs', ftol=1e-6, pin_frac=0.25, robust=2.0, **tk):
    tiers = [t for t in TIER_ORDER if t in tiers]
    if 'BASE' not in tiers: tiers = ['BASE'] + tiers
    allb = tier_blocks(ctx, tiers, **tk)
    adv = ctx.adversaries()
    F = {k: eval_F(stat, w) for k, w in adv.items()}; Ft = F['true']
    if stat.get('M') is not None:
        s_one = scal(stat.get('e_scale', 'one'), adv['true'], stat)
        stat['_sign'] = np.sign(stat['M'] @ adv['true'] - stat['e'] * s_one); stat['_sign'][stat['_sign'] == 0] = 1
    viol = {}
    for k, w in adv.items():
        per = {}
        for t in tiers:
            bs = [b for b in allb if b['tier'] == t]
            if t == 'BASE':
                per[t] = dict(max_ratio=abs(w.sum() / ctx.pi - 1), note='|Σw/π−1|'); continue
            vs = [block_violation(b, w) for b in bs]
            j = int(np.argmax([v['max_ratio'] for v in vs]))
            per[t] = dict(max_ratio=vs[j]['max_ratio'], frac_viol=max(v['frac_viol'] for v in vs), worst_block=bs[j]['name'],
                          blocks={b['name']: v for b, v in zip(bs, vs)})
        viol[k] = per
    # 作业：每档 (a) min/max；全档 (b) min/max
    js = []
    for i, t in enumerate(tiers):
        bl = [b for b in allb if TIER_ORDER.index(b['tier']) <= TIER_ORDER.index(t)]
        for sense in ('min', 'max'): js.append((ctx.m, ctx.pi, ctx.isG, stat, bl, 'zero', sense, cap, method, (t, 'zero', sense)))
    for sense in ('min', 'max'): js.append((ctx.m, ctx.pi, ctx.isG, stat, allb, 'double', sense, cap, method, (tiers[-1], 'double', sense)))
    t0 = time.time()
    if jobs > 1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=min(jobs, len(js))) as ex: res = list(ex.map(_job, js))
    else:
        res = [_job(a) for a in js]
    R = {}
    for r in res:
        if r['status'] == 0: r['F'] = eval_F(stat, r['w']); r['G_w'] = float(r['w'][ctx.isG].sum())
        R[r['tag']] = r
    def iv(t, mode):
        a, b = R[(t, mode, 'min')], R[(t, mode, 'max')]
        if a['status'] == 2 or b['status'] == 2: return None   # 不可行
        lo = a.get('F', -np.inf) if a['status'] == 0 else -np.inf
        hi = b.get('F', np.inf) if b['status'] == 0 else np.inf
        return [lo, hi]
    abs_max = stat.get('M') is not None
    ladder = []
    for t in tiers:
        I = iv(t, 'zero')
        cont = None if I is None else (I[0] - ftol <= Ft <= I[1] + ftol) if not abs_max else (I[0] - ftol <= Ft)
        ladder.append(dict(tier=t, I_a=I, contains_true=cont,
                           status=(R[(t, 'zero', 'min')]['status'], R[(t, 'zero', 'max')]['status']),
                           sec=(R[(t, 'zero', 'min')]['sec'], R[(t, 'zero', 'max')]['sec'])))
    Ib = iv(tiers[-1], 'double')
    cont_b = None if Ib is None else ((Ib[0] - ftol <= Ft <= Ib[1] + ftol) if not abs_max else (Ib[0] - ftol <= Ft))
    # 判词
    verdict = {}; base = ladder[0]
    first_ex = next((L for L in ladder if L['contains_true'] is False), None)
    first_inf = next((L for L in ladder if L['I_a'] is None), None)
    named = {k: F[k] - Ft for k in F if k not in ('true', 'Ar_ctrl')}
    scale = max(abs(v) for v in named.values()) if named else 1.0
    if base['contains_true'] is False:
        verdict['code'] = 'RESTATEMENT'
        verdict['text'] = ('重述：在当前 BASE 约束和数值容差下，统计量 F 的真值排除了零配对权重。'
                           '这只检验选定 N 的有限模型。')
    elif first_inf is not None and (first_ex is None or ladder.index(first_inf) <= ladder.index(first_ex)):
        verdict['code'] = 'CONSTRAINTS_INFEASIBLE'
        verdict['text'] = (f'约束集本身在 {first_inf["tier"]} 档对零 Goldbach 不可行——先查容差是否低于自然涨落'
                           '（看 Ar_ctrl 是否满足同档约束；换 --ksig 噪声尺度容差重跑）。')
    elif first_ex is not None:
        verdict['code'] = 'PROVEN_INFO_DISTINGUISHES'
        t = first_ex['tier']
        verdict['text'] = (f'给定的有限约束可区分：从 {t} 档起，零 Goldbach 世界的 F 区间不含真值。当前约束以真实值为中心，'
                           f'排除用到了 {t} 档。'
                           + ('须复核容差与统计量是否已有配对信息。'
                              if t in ('T1', 'BV') else f'用到 {t}：检查对偶证书里 {t} 行的权重。'))
    else:
        verdict['code'] = 'BLIND' if cont_b else 'MIRROR_ONLY'
        verdict['text'] = ('所用数值检验未排除零配对和镜像两类模型。' if cont_b else
                           '只排除镜像（Goldbach 权 2）世界，不排除零 Goldbach 世界。')
    # 钉住检测（F 被哪档决定）
    pin = None
    for L in ladder:
        if L['I_a'] is None or abs_max: continue
        width = L['I_a'][1] - L['I_a'][0]
        if L['contains_true'] and width <= pin_frac * scale: pin = dict(tier=L['tier'], width=width); break
    if abs_max:   # |·| 型只有 min；钉住看 min 是否贴近真值且命名对手远离
        pass
    # 命名对手"被 F 区分"：|ΔF| 超过噪声阈值 = max(3|ΔF(Ar_ctrl)|, 0.05×最大偏差)
    kth = max(3 * abs(F['Ar_ctrl'] - Ft), 0.05 * scale, ftol)
    killed = {k: v for k, v in named.items() if abs(v) > kth}
    # 最低违反档：ratio>1 为"违反"，ratio>robust（默认 2）为"稳健违反"（有限 N 噪声下仍可信）
    low1 = {k: next((t for t in tiers if t != 'BASE' and viol[k][t]['max_ratio'] > 1), None) for k in killed}
    lowest = {k: next((t for t in tiers if t != 'BASE' and viol[k][t]['max_ratio'] > robust), None) for k in killed}
    verdict['pinned_by'] = pin; verdict['kill_threshold'] = kth
    verdict['killed_named'] = {k: dict(dF=named[k], lowest_violated_tier=low1[k], lowest_robust_violated_tier=lowest[k]) for k in killed}
    if verdict['code'] in ('BLIND', 'MIRROR_ONLY'):
        if pin:
            verdict['code'] += '+PINNED_' + pin['tier']
            verdict['text'] += (f' F 被 {pin["tier"]} 档约束钉住（区间宽 {pin["width"]:.4g} ≤ {pin_frac}×命名对手最大偏差 {scale:.4g}），是该档的普通量。')
        if killed:
            verdict['text'] += f' F 区分出的对手（|ΔF|>{kth:.3g}）及其最低违反档：{low1}；最低稳健违反档（>{robust}×容差）：{lowest}。'
            if all(lowest[k] in ('T1', 'BV') for k in killed):
                verdict['text'] += ' 全部已稳健违反 T1/BV，而 LP 重优化的零 Goldbach 对手能复现真值 → 被普通 BV/Type I 看见（仅此不足以区分奇偶）。'
                verdict['code'] += '+VISIBLE_T1BV'
            elif all(lowest[k] is not None for k in killed):
                verdict['text'] += ' 全部已稳健违反某档给定约束 → 仅此不足以区分奇偶。'
                verdict['code'] += '+VISIBLE_' + '/'.join(sorted(set(lowest.values())))
    # 重述探测：BASE 对偶灵敏度 + 跨向量回归
    rd = {}
    for side in ('min', 'max'):
        r = R[(tiers[0], 'zero', side)]
        if r['status'] == 0 and r.get('sensG') is not None and len(r['sensG']):
            sg = r['sensG']; rd[f'BASE_{side}_dF_dwG'] = dict(min=float(sg.min()), median=float(np.median(sg)), max=float(sg.max()))
    if base['I_a'] is not None and not base['contains_true']:
        floor = base['I_a'][0] if Ft < base['I_a'][0] else base['I_a'][1]
        key = 'BASE_min_dF_dwG' if Ft < base['I_a'][0] else 'BASE_max_dF_dwG'
        if key in rd:
            slope = rd[key]['min'] if Ft < floor else rd[key]['max']
            if slope != 0:
                rd['implied_G_lower'] = float((Ft - floor) / slope)
                rd['implied_G_lower_text'] = (f'线性化：F 真值越过 BASE 边界 {floor:.6g} 需 Goldbach 权 ≥ (F_true−floor)/(∂F/∂w_G)'
                                              f' = {rd["implied_G_lower"]:.1f}（实际 G={ctx.G_true}）')
    pts = [(adv[k][ctx.isG].sum(), F[k]) for k in adv]      # 只用命名对手（LP 极端解会扭曲回归）
    x = np.array([(g - ctx.G_true) / max(ctx.G_true, 1) for g, _ in pts]); y = np.array([f - Ft for _, f in pts])
    if np.ptp(x) > 0:
        A = np.c_[x, np.ones_like(x)]; coef, *_ = np.linalg.lstsq(A, y, rcond=None)
        ss = ((y - A @ coef) ** 2).sum(); st = ((y - y.mean()) ** 2).sum()
        rd['regress_named_dF_on_dGrel'] = dict(slope=float(coef[0]), intercept=float(coef[1]), R2=float(1 - ss / st) if st > 0 else None, npts=len(pts))
    out = dict(N=ctx.N, m=ctx.m, U=ctx.U, G_true=ctx.G_true, stat=stat['name'], unit=stat.get('unit', ''), note=stat.get('note', ''),
               extra=stat.get('extra', {}), F_true=Ft, F_named=F, violations=viol, ladder=ladder, I_b=Ib, contains_true_b=cont_b,
               abs_type=abs_max, verdict=verdict, restatement_probe=rd, cap=cap, params=tk,
               blocks=[dict(tier=b['tier'], name=b['name']) for b in allb], lp_wall_sec=round(time.time() - t0, 1),
               lp_runs=[dict(tag=list(r['tag']), status=r['status'], sec=r['sec'], F=r.get('F'), G_w=r.get('G_w'),
                             w_max=float(r['w'].max()) if r['status'] == 0 else None) for r in res])
    return out

def report_text(o):
    L = [f"== adv-gate N={o['N']} 统计量: {o['stat']} {o['unit']}  (m={o['m']}, G_true={o['G_true']}, U={o['U']:.1f})",
         f"   {o['note']}", f"   F_true = {o['F_true']:.6g}"]
    L.append('   命名对手 F（及违反的档 max_ratio>1）:')
    for k, v in o['F_named'].items():
        vt = [f"{t}({d['max_ratio']:.3g}×,{d['worst_block'][:14]})" for t, d in o['violations'][k].items() if t != 'BASE' and d['max_ratio'] > 1]
        L.append(f"     {k:12s} F={v:+.6g}  ΔF={v - o['F_true']:+.4g}  违反={vt}  Σw/π−1={o['violations'][k]['BASE']['max_ratio']:.3g}")
    L.append('   约束阶梯 (a) Goldbach 权=0：')
    for d in o['ladder']:
        I = d['I_a']; s = '不可行' if I is None else (f"[{I[0]:.6g}, {I[1]:.6g}]" + (' (max 为符号模式下界)' if o['abs_type'] else ''))
        L.append(f"     {d['tier']:5s} I_a={s}  未排除真值={d['contains_true']}  status={d['status']} sec={d['sec']}")
    Ib = o['I_b']; L.append(f"   (b) 镜像 Goldbach 权=2（全档）: {'不可行' if Ib is None else f'[{Ib[0]:.6g}, {Ib[1]:.6g}]'}  未排除真值={o['contains_true_b']}")
    L.append(f"   判词: {o['verdict']['code']} — {o['verdict']['text']}")
    L.append(f"   重述探测: {json.dumps(o['restatement_probe'], ensure_ascii=False)}")
    return '\n'.join(L)

def load_stat(spec):
    # Resolve only the six bundled examples. For custom statistics call gate() directly.
    import stats_builtin as stats
    choices = {name: getattr(stats, name) for name in
               ('g2', 'calzado', 'bv_large', 'mu_sum', 'lam_twist_d1', 'gcount')}
    key = spec.removeprefix('stats_builtin.py:')
    if key not in choices:
        raise ValueError('Unknown statistic. Choose ' + ', '.join(choices))
    return choices[key]


def _strip(o):
    if isinstance(o, dict): return {k: _strip(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [_strip(v) for v in o]
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.bool_): return bool(o)
    if isinstance(o, float) and (math.isinf(o) or math.isnan(o)): return str(o)
    return o

def main():
    try: sys.stdout.reconfigure(encoding='utf-8')
    except Exception: pass
    ap = argparse.ArgumentParser(description='对手 LP 闸门')
    ap.add_argument('--N', type=int, required=True)
    ap.add_argument('--stat', required=True, help='内置统计量，例如 g2')
    ap.add_argument('--tiers', default='BASE,T1,BV,MU,BIL')
    ap.add_argument('--cap', type=float, default=None); ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--eps', type=float, default=0.02); ap.add_argument('--a0', type=float, default=2.0)
    ap.add_argument('--ksig', type=float, default=3.0, help='噪声尺度容差 ksig·√t+a0；<=0 时改用 eps·t+a0'); ap.add_argument('--qbv', type=int, default=29)
    ap.add_argument('--bv-slack', type=float, default=2.0); ap.add_argument('--mu-tol', type=float, default=0.002)
    ap.add_argument('--t1-level', default='sqrt', choices=['sqrt', 'bv'])
    ap.add_argument('--method', default='highs'); ap.add_argument('--out', default=None)
    a = ap.parse_args()
    t0 = time.time(); ctx = Ctx(a.N); stat = load_stat(a.stat)(ctx)
    print(f'[ctx {time.time() - t0:.1f}s]', flush=True)
    o = gate(ctx, stat, tiers=a.tiers.split(','), cap=a.cap, jobs=a.jobs, method=a.method, eps=a.eps, a0=a.a0, ksig=(a.ksig if a.ksig > 0 else None),
             qbv=a.qbv, bv_slack=a.bv_slack, mu_tol=a.mu_tol, t1_level=a.t1_level)
    print(report_text(o), flush=True)
    if a.out: json.dump(_strip(o), open(a.out, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)

if __name__ == '__main__':
    main()

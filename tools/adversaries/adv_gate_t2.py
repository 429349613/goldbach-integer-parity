# Type II 有限模型。
# 复用 adv_gate.py 的 Ctx / tier_blocks / solve_lp / eval_F，在外面加两档并用割平面求解。
#   T2s（"可证影子"）：β 光滑（k 落在二进区间 I_j 上的指示）、α 任意（每个 m 取最坏符号 ⇒ L1）：
#        对每个二进 m 带 (M,2M]⊂[2,√N]：Σ_{m~M} Σ_j | A_{m,j}(w) − 1[(m,N)=1]·w(J_{m,j})/φ(m) | ≤ slack×真值 + a0，
#        A_{m,j}(w)=Σ_{p: m|N−p, (N−p)/m∈I_j} w_p，J_{m,j}={p: N−p∈m·I_j}。依据：Bombieri–Vinogradov（Vaughan 恒等式＋大筛，
#        即素数的 Type II 估计）对 m≤√N/log^B、任意区间端点 y 成立 Σ_m max_y|π(y;m,N)−li(y)/φ(m)|≪N/log^A。这是 A_N={N−p}
#        上的一种 Type II 形约束：β 光滑时它退化成 Type I/BV。
#   T2g（"一般系数，假设性"）：α_m、β_k∈[−1,1] 任意，M∈[N^δ,√N] 二进带，k>N^δ（两个因子都 >N^δ，排除 k=1 的单点信息）：
#        | Σ_{m~M} Σ_{k>N^δ} α_m β_k ( w(N−mk) − 1_P(N−mk) ) | ≤ η·T_M + a0，T_M=#{(p,m,k): mk=N−p, m~M, k>N^δ}（|α|,|β|≤1 的平凡界）。
#        w(N−mk) 指素数 p=N−mk 处的对手权（N−mk 非素数时为 0，与真值同为 0）。这是双线性形式 Σα_mβ_kΛ(N−mk)：
#        对 A_N 的一般系数 Type II 在这里没有假定无条件节省（α=β=λ 时即带除数权的反射 Liouville 和），η<1 都是假设。
#        实现：割平面。对当前 LP 解 w*，交替符号最大化求 max|Σαβ X|（X_{mk}=w*_p−1），超过 η·T_M 就把该 (α,β) 的线性约束加入。
#        分离是启发式（cut-norm 是 NP 难），所以"无违反"只表示启发式没找到；报告同时给平凡上界。
import numpy as np, math, json, sys, time, argparse, os
from scipy.sparse import csr_matrix, coo_matrix
from adv_gate import Ctx, tier_blocks, solve_lp, eval_F, load_stat, _strip, block_violation, TIER_ORDER

T2_ORDER = TIER_ORDER + ['T2s', 'T2g']

def divisors_full(n, spf):
    ds = [1]
    while n > 1:
        p = int(spf[n]); e = 0
        while n % p == 0: n //= p; e += 1
        ds = [d * p ** j for d in ds for j in range(e + 1)]
    return ds

def phi(m, spf):
    r = m; x = m
    while x > 1:
        p = int(spf[x]); r = r // p * (p - 1)
        while x % p == 0: x //= p
    return r

class T2Data:
    """为 ctx 预计算全部因子分解三元组 (i, m, k)：m·k=n_i=N−p_i。"""
    def __init__(self, ctx, delta=0.1):
        self.ctx = ctx; self.delta = delta; N = ctx.N; spf = ctx.spf
        I = []; Mm = []; K = []
        for i, n in enumerate(ctx.n):
            n = int(n)
            if n < 4: continue
            for d in divisors_full(n, spf):
                if 1 < d <= ctx.sqrtN: I.append(i); Mm.append(d); K.append(n // d)
        self.I = np.array(I, np.int64); self.Mv = np.array(Mm, np.int64); self.Kv = np.array(K, np.int64)
        self.lamv = {}   # λ(x) 缓存
    def lam_of(self, xs):
        spf = self.ctx.spf; out = np.empty(len(xs))
        for j, x in enumerate(xs):
            x = int(x); c = 0
            while x > 1: x //= int(spf[x]); c += 1
            out[j] = -1.0 if c % 2 else 1.0
        return out
    def t2g_bands(self, eta, a0=2.0):
        """T2g 带：M=N^δ·2^j，(M,min(2M,√N)]，k>N^δ。返回 band 字典列表。"""
        ctx = self.ctx; lo = ctx.N ** self.delta; bands = []; M = lo
        while M < ctx.sqrtN:
            hi = min(2 * M, ctx.sqrtN)
            sel = (self.Mv > M) & (self.Mv <= hi) & (self.Kv > lo)
            if sel.sum() > 0:
                ti = self.I[sel]; tm = self.Mv[sel]; tk = self.Kv[sel]
                um, im = np.unique(tm, return_inverse=True); uk, ik = np.unique(tk, return_inverse=True)
                T = float(sel.sum())
                bands.append(dict(name=f'T2g M∈({M:.1f},{hi:.1f}]', M=(M, hi), ti=ti, im=im, ik=ik, um=um, uk=uk,
                                  T=T, tol=eta * T + a0, lam_m=self.lam_of(um), lam_k=self.lam_of(uk)))
            M = hi
        return bands
    def t2s_blocks(self, ctx, slack=2.0, a0=2.0):
        """T2s：每个二进 m 带一个 L1 块（α 任意 ⇒ L1；β=二进 k 区间指示），中心=BV 主项 w(J)/φ(m)。"""
        spf = ctx.spf; N = ctx.N; blocks = []; one = np.ones(ctx.m)
        ps_sorted = ctx.ps          # 升序
        M = 1.0
        while M < ctx.sqrtN:
            hi = min(2 * M, ctx.sqrtN)
            sel = (self.Mv > M) & (self.Mv <= hi)
            rr = []; cc = []; vv = []; key = {}
            ti = self.I[sel]; tm = self.Mv[sel]; tk = self.Kv[sel]
            jk = np.floor(np.log2(tk)).astype(np.int64)          # k∈[2^j,2^{j+1})
            for i, mm, j in zip(ti, tm, jk):
                r = key.setdefault((int(mm), int(j)), len(key)); rr.append(r); cc.append(int(i)); vv.append(1.0)
            # 主项行：−1[(m,N)=1]/φ(m) · 1[p∈J_{m,j}]，J_{m,j}={p: N−p ∈ [m2^j, m2^{j+1})}
            for (mm, j), r in key.items():
                if math.gcd(mm, N) != 1: continue
                a, b = N - mm * 2 ** (j + 1), N - mm * 2 ** j      # p∈(a, b]
                i0 = np.searchsorted(ps_sorted, a, side='right'); i1 = np.searchsorted(ps_sorted, b, side='right')
                f = 1.0 / phi(mm, spf)
                rr += [r] * (i1 - i0); cc += list(range(i0, i1)); vv += [-f] * (i1 - i0)
            if key:
                Mx = coo_matrix((vv, (rr, cc)), shape=(len(key), ctx.m)).tocsr()
                L1 = float(np.abs(Mx @ one).sum())
                blocks.append(dict(tier='T2s', kind='l1', name=f'T2s m∈({M:.0f},{hi:.0f}]（{len(key)} 行(m,I_j)），界={slack}×真值{L1:.1f}+a0',
                                   M=Mx, e=np.zeros(len(key)), e_scale='one', B=slack * L1 + a0))
            M = hi
        return blocks

def band_X(band, w):
    X = w[band['ti']] - 1.0
    return csr_matrix((X, (band['im'], band['ik'])), shape=(len(band['um']), len(band['uk'])))

def separate(band, w, starts=6, iters=30, rng=None):
    """交替符号最大化 max_{α,β∈{±1}} αᵀXβ（启发式下界）。返回 (值, α, β)。"""
    X = band_X(band, w); XT = X.T.tocsr(); nm, nk = X.shape
    rng = rng or np.random.default_rng(1)
    inits = [np.ones(nk), band['lam_k'].copy()] + [np.where(rng.random(nk) < .5, -1., 1.) for _ in range(max(0, starts - 2))]
    best = (-1.0, None, None)
    for b in inits:
        v_old = -np.inf
        for _ in range(iters):
            a = np.sign(X @ b); a[a == 0] = 1
            g = XT @ a; b = np.sign(g); b[b == 0] = 1
            v = float(np.abs(g).sum())
            if v <= v_old + 1e-12: break
            v_old = v
        if v_old > best[0]: best = (v_old, a.copy(), b.copy())
    # 也试 α=λ(m) 起步
    a = band['lam_m'].copy()
    for _ in range(iters):
        b = np.sign(XT @ a); b[b == 0] = 1; a = np.sign(X @ b); a[a == 0] = 1
    v = float(abs(a @ (X @ b)))
    if v > best[0]: best = (v, a, b)
    return best

def cut_row(band, a, b, m):
    coef = a[band['im']] * b[band['ik']]
    return np.bincount(band['ti'], weights=coef, minlength=m)

def trivial_ub(band, w):
    return float(np.abs(w[band['ti']] - 1.0).sum())

def l1_fixed(band, vec, side, m, tol, tag):
    """固定 α（side='a'，对 β 取上确界 ⇒ Σ_k|Σ_m α_m X_mk|）或固定 β（side='b' ⇒ Σ_m|Σ_k β_k X_mk|）的精确 L1 块，中心=真值。"""
    if side == 'a': rows, coef, nr = band['ik'], vec[band['im']], len(band['uk'])
    else:           rows, coef, nr = band['im'], vec[band['ik']], len(band['um'])
    keep = coef != 0
    Mx = coo_matrix((coef[keep], (rows[keep], band['ti'][keep])), shape=(nr, m)).tocsr()
    nz = np.unique(rows[keep]); Mx = Mx[nz]
    return dict(tier='T2g', kind='l1', name=tag, M=Mx, e=Mx @ np.ones(m), e_scale='one', B=tol)

class CutPool:
    """T2g 的外逼近：一组精确成员约束（固定 α 或固定 β 的 L1 块）。种子：β∈{1, λ, 1_素数}（固定 β、α 取上确界，辅助变量按 m 计，便宜）；可选 sparse：α=e_m（单行）。
    分离：交替符号最大化找 (α,β)，违反时加入该条 (α,β) 割与"固定 β"块。任何子集都是 T2g 的有效松弛 ⇒ 不可行即真不可行。"""
    def __init__(self, ctx, bands, sparse=False, seed_alpha=False):
        self.ctx = ctx; self.bands = bands; self.blocks = []; m = ctx.m; isp = ctx.isprime
        for bi, b in enumerate(bands):
            if seed_alpha:   # 固定 α 块的辅助变量按 k 计（数千），很慢，默认不加
                for nm, v in (('1', np.ones(len(b['um']))), ('λ', b['lam_m']), ('P', isp[b['um']].astype(float))):
                    if np.any(v): self.blocks.append(l1_fixed(b, v, 'a', m, b['tol'], f"{b['name']} α={nm}"))
            for nm, v in (('1', np.ones(len(b['uk']))), ('λ', b['lam_k']), ('P', isp[b['uk']].astype(float))):
                if np.any(v): self.blocks.append(l1_fixed(b, v, 'b', m, b['tol'], f"{b['name']} β={nm}"))
            if sparse:
                for j in range(len(b['um'])):
                    e = np.zeros(len(b['um'])); e[j] = 1.0
                    self.blocks.append(l1_fixed(b, e, 'a', m, b['tol'], f"{b['name']} α=e_{b['um'][j]}"))
        self.nseed = len(self.blocks)
    def block(self): return self.blocks
    def add_violated(self, w, thr=1.0 + 1e-6):
        added = 0; worst = 0.0; info = []
        for b in self.bands:
            v, a, bb = separate(b, w)
            r = v / b['tol']; worst = max(worst, r); info.append(round(r, 3))
            if r > thr:
                A = csr_matrix(cut_row(b, a, bb, self.ctx.m)[None, :])        # 单条 (α,β) 割（无辅助变量）
                self.blocks.append(dict(tier='T2g', kind='rows', name=f"{b['name']} cut", A=A, t=A @ np.ones(self.ctx.m), tol=np.array([b['tol']])))
                self.blocks.append(l1_fixed(b, bb, 'b', self.ctx.m, b['tol'], f"{b['name']} cut-β")); added += 2
        return added, worst, info

def solve_cuts(ctx, stat, blocks, mode, sense, pool=None, cap=None, max_iter=60, log=None):
    hist = []
    for it in range(max_iter):
        bl = blocks + (pool.block() if pool else [])
        r = solve_lp(ctx.m, ctx.pi, ctx.isG, stat, bl, mode, sense, cap)
        if r['status'] != 0 or pool is None:
            if r['status'] == 2 and log: log(f'      [{mode}/{sense}] it={it} 不可行（blocks={len(pool.blocks) if pool else 0}）')
            r['cut_iters'] = it; r['cut_hist'] = hist; return r
        added, worst, info = pool.add_violated(r['w'])
        hist.append(dict(it=it, F=eval_F(stat, r['w']), worst_ratio=worst, added=added, ncuts=len(pool.blocks), sec=r['sec']))
        if log: log(f'      [{mode}/{sense}] it={it} F={hist[-1]["F"]:.6g} worst={worst:.3g} +{added} blocks={len(pool.blocks)} ({r["sec"]}s)')
        if added == 0:
            r['cut_iters'] = it; r['cut_hist'] = hist; r['t2g_ratios'] = info; return r
    r['cut_iters'] = max_iter; r['cut_hist'] = hist; r['unconverged'] = True; return r

def gcount_stat(ctx):
    return dict(name='G_w/G_true', c=ctx.isG / max(ctx.G_true, 1), unit='（单位 G_true）')

def run(ctx, stat, eta, tiers, delta=0.1, slack=2.0, a0=2.0, double=True, minr=True, sparse=False, max_iter=40, g2=True, log=print, **tk):
    t0 = time.time(); td = T2Data(ctx, delta); log(f'[T2 三元组 {len(td.I)}，{time.time() - t0:.1f}s]')
    base_tiers = [t for t in TIER_ORDER if t in tiers]
    if 'BASE' not in base_tiers: base_tiers = ['BASE'] + base_tiers
    allb = tier_blocks(ctx, base_tiers, a0=a0, **tk)
    if 'T2s' in tiers: allb += td.t2s_blocks(ctx, slack=slack, a0=a0)
    bands = td.t2g_bands(eta, a0) if 'T2g' in tiers else []
    adv = ctx.adversaries(); Ft = eval_F(stat, adv['true'])
    # 命名对手对 T2 的违反
    vio = {}
    for k, w in adv.items():
        d = {}
        for b in allb:
            if b['tier'] == 'T2s':
                d.setdefault('T2s', 0.0); d['T2s'] = max(d['T2s'], block_violation(b, w)['max_ratio'])
        if bands:
            d['T2g'] = max(separate(bd, w)[0] / bd['tol'] for bd in bands)
        vio[k] = {kk: round(v, 3) for kk, v in d.items()}
    log('   命名对手 T2 违反比值（>1 违反）: ' + json.dumps(vio, ensure_ascii=False))
    log('   T2g 带: ' + '; '.join(f"{b['name']} T={b['T']:.0f} tol={b['tol']:.1f}" for b in bands))
    order = [t for t in T2_ORDER if t in tiers or t == 'BASE']
    pool = CutPool(ctx, bands, sparse=sparse) if bands else None
    ladder = []
    gst = gcount_stat(ctx)
    for t in order:
        bl = [b for b in allb if T2_ORDER.index(b['tier']) <= T2_ORDER.index(t)]
        p = pool if t == 'T2g' else None
        row = dict(tier=t)
        for sense in (('min', 'max') if g2 else ()):
            r = solve_cuts(ctx, stat, bl, 'zero', sense, p, log=log, max_iter=max_iter)
            row[sense] = None if r['status'] != 0 else eval_F(stat, r['w'])
            row[sense + '_status'] = r['status']; row[sense + '_iters'] = r.get('cut_iters')
            if r['status'] == 0:
                row[sense + '_wmax'] = float(r['w'].max())
                if bands: row[sense + '_T2g_ratio_final'] = max(separate(bd, r['w'])[0] / bd['tol'] for bd in bands)
                if bands and t == 'T2g': row[sense + '_T2g_trivial_ub_ratio'] = max(trivial_ub(bd, r['w']) / bd['tol'] for bd in bands)
        if minr:   # 不强制 Goldbach 权=0，直接求 min G_w
            r = solve_cuts(ctx, gst, bl, 'free', 'min', p, log=log, max_iter=max_iter)
            row['minr_iters'] = r.get('cut_iters'); row['minr_unconv'] = r.get('unconverged', False)
            if r['status'] == 0 and bands: row['minr_T2g_ratio_final'] = max(separate(bd, r['w'])[0] / bd['tol'] for bd in bands)
            row['minr'] = None if r['status'] != 0 else eval_F(gst, r['w']); row['minr_status'] = r['status']
        row['contains_true'] = (row.get('min') is not None and row['min'] - 1e-6 <= Ft <= row['max'] + 1e-6)
        ladder.append(row)
        log(f"   {t:4s} (a) G=0: [{row.get('min')}, {row.get('max')}] 未排除真值={row['contains_true']}  min r/G={row.get('minr')}  "
            f"wmax={row.get('min_wmax')}  T2g比值(min解)={row.get('min_T2g_ratio_final')}")
    out = dict(N=ctx.N, m=ctx.m, G_true=ctx.G_true, stat=stat['name'], F_true=Ft, eta=eta, delta=delta, slack=slack,
               T2g_bands=[dict(name=b['name'], T=b['T'], tol=b['tol']) for b in bands], named_T2_violation=vio,
               ladder=ladder, ncuts=len(pool.blocks) if pool else 0, nseed=pool.nseed if pool else 0, wall=round(time.time() - t0, 1))
    if double:
        r = {s: solve_cuts(ctx, stat, allb, 'double', s, pool, log=log) for s in ('min', 'max')}
        out['I_b'] = [eval_F(stat, r[s]['w']) if r[s]['status'] == 0 else None for s in ('min', 'max')]
        log(f"   (b) 镜像 G=2 全档: {out['I_b']}")
    return out

def main():
    try: sys.stdout.reconfigure(encoding='utf-8')
    except Exception: pass
    ap = argparse.ArgumentParser(description='adv-gate Type II 档（T2s 可证影子 / T2g 一般系数假设）')
    ap.add_argument('--N', type=int, required=True); ap.add_argument('--stat', default='stats_builtin.py:g2')
    ap.add_argument('--tiers', default='BASE,T1,BV,MU,BIL,T2s,T2g')
    ap.add_argument('--eta', type=float, default=None, help='T2g 相对容差；缺省 1/log²N')
    ap.add_argument('--eta-ctrl', type=float, default=None, help='按噪声对照校准：取 η 使 Ar_ctrl 的 T2g 违反比值 = 1/该值（如 1.05）')
    ap.add_argument('--delta', type=float, default=0.1); ap.add_argument('--t2s-slack', type=float, default=2.0)
    ap.add_argument('--a0', type=float, default=2.0); ap.add_argument('--ksig', type=float, default=3.0)
    ap.add_argument('--no-double', action='store_true'); ap.add_argument('--sparse', action='store_true', help='T2g 加 α=e_m 单行族'); ap.add_argument('--max-iter', type=int, default=40); ap.add_argument('--no-g2', action='store_true', help='只求 min r'); ap.add_argument('--no-minr', action='store_true')
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    ctx = Ctx(a.N); stat = load_stat(a.stat)(ctx)
    eta = a.eta if a.eta is not None else 1.0 / ctx.logN ** 2
    if a.eta_ctrl:
        td = T2Data(ctx, a.delta); bd = td.t2g_bands(1.0, 0.0); w = ctx.adversaries()['Ar_ctrl']
        eta = max(separate(b, w)[0] / b['T'] for b in bd) * a.eta_ctrl
        print(f'[η 按 Ar_ctrl 校准：η={eta:.5g}（1/log²N={1 / ctx.logN ** 2:.5g}，1/logN={1 / ctx.logN:.5g}）]', flush=True)
    print(f'== adv-gate T2  N={a.N} stat={stat["name"]} η={eta:.5g} δ={a.delta} tiers={a.tiers}', flush=True)
    o = run(ctx, stat, eta, a.tiers.split(','), delta=a.delta, slack=a.t2s_slack, a0=a.a0, double=not a.no_double,
            minr=not a.no_minr, sparse=a.sparse, max_iter=a.max_iter, g2=not a.no_g2, log=lambda s: print(s, flush=True), ksig=a.ksig)
    print(f'[wall {o["wall"]}s, cuts {o["ncuts"]}]')
    if a.out: json.dump(_strip(o), open(a.out, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)

if __name__ == '__main__':
    main()

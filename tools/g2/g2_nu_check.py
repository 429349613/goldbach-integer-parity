# g2_nu_check.py — 检查 ν=1+λ、ν⁻ 是否满足 g2_lp.py 的约束 C2–C6（N=1000006），看 w≤2＋C6 不可行是否由 C6（超 √N 水平数据）造成。
import numpy as np, json, sys
from g2_lp import build
from g2_scan import spf_sieve
N = 1000006
spf = spf_sieve(N + 2); isprime = (spf == np.arange(N + 3)); isprime[:2] = False
B = build(N, spf, isprime); m = B['m']; one = np.ones(m)
def viol(w, eps=0.02, a0=2.0):
    out = {}
    out['C2_S_ratio'] = float((w * B['R5']).sum() / B['R5'].sum())
    for nm in ['A3', 'A4', 'A6']:
        A = B[nm]; t = A @ one; d = np.abs(A @ w - t); tol = eps * t + a0
        r = d / tol; out[nm] = dict(n=int(len(t)), frac_viol=float((r > 1).mean()), max_ratio=float(r.max()),
                                     rel_L1=float(d.sum() / t.sum()))
    out['C5_mu'] = float((B['mu'] * (w - 1)).sum() / m); out['C5_lam'] = float((B['lam'] * (w - 1)).sum() / m)
    return out
rng = np.random.default_rng(20261209)
for name, w in [('nu', 1 + B['lam']), ('numinus', 1 - B['lam']), ('Ar', 1 + rng.choice([-1., 1.], size=m))]:
    print(name, json.dumps(viol(w)), flush=True)

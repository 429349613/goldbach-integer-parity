"""Run finite regression checks and return a nonzero status on any mismatch."""
import sys, json, time
import numpy as np
from adv_gate import Ctx, gate, report_text, _strip
import stats_builtin as SB

EXPECT = {
    'gcount': lambda o: o['verdict']['code'] == 'RESTATEMENT',
    'g2': lambda o: o['verdict']['code'] == 'RESTATEMENT' and abs(o['ladder'][0]['I_a'][0] - o['extra']['floor']) < 1e-6,
    'calzado': lambda o: o['verdict']['code'] == 'RESTATEMENT' and o['ladder'][0]['I_a'][0] >= o['extra']['floor'] - 1e-9,
    'lam_twist_d1': lambda o: o['verdict']['code'] == 'RESTATEMENT',
    'bv_large': lambda o: o['verdict']['code'].startswith('BLIND') and 'nu_rough' in o['verdict']['killed_named']
                          and o['verdict']['killed_named']['nu_rough']['lowest_robust_violated_tier'] in ('T1', 'BV'),
    'mu_sum': lambda o: o['verdict']['code'].startswith('BLIND'),
}

if __name__ == '__main__':
    try: sys.stdout.reconfigure(encoding='utf-8')
    except Exception: pass
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    only = [a[7:] for a in sys.argv[1:] if a.startswith('--only=')]
    Ns = [int(a) for a in args] or [100004]
    JOBS = next((int(a[7:]) for a in sys.argv[1:] if a.startswith('--jobs=')), 1)
    if len(only)>1 or (only and not set(only[0].split(',')) <= EXPECT.keys()):
        raise SystemExit('Expected a comma-separated subset of ' + ','.join(EXPECT))
    for N in Ns:
        t0 = time.time(); ctx = Ctx(N); print(f'[N={N} ctx {time.time() - t0:.1f}s, m={ctx.m}]', flush=True)
        summ = {}; full = {}
        for name, chk in EXPECT.items():
            if only and name not in only[0].split(','): continue
            t1 = time.time(); stat = getattr(SB, name)(ctx)
            o = gate(ctx, stat, jobs=JOBS, ksig=3.0, a0=2.0)
            ok = bool(chk(o)); o['regress_pass'] = ok
            print(report_text(o)); print(f'   >>> 回归 {name}: {"通过" if ok else "未通过"}  ({time.time() - t1:.0f}s)\n', flush=True)
            summ[name] = dict(code=o['verdict']['code'], F_true=o['F_true'], I_a=[d['I_a'] for d in o['ladder']],
                              I_b=o['I_b'], pass_=ok, sec=round(time.time() - t1))
            full[name] = o
        tag = '' if not only else '_' + only[0].replace(',', '+')
        json.dump(_strip(full), open(f'regress_{N}{tag}.json', 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
        print(json.dumps(_strip(summ), ensure_ascii=False))
        if not summ or not all(row['pass_'] for row in summ.values()):
            raise SystemExit(1)

# -*- coding: utf-8 -*-
"""Beurling 模型。删素数补合数（{0,1}）交换系统的数值检验。
用法: py -3.14 swap_bv_probe.py [N ...]
预先选取的 N: 1000006, 2000006。
变体:
  V0  重数 {0,2} 定向（基线，非 {0,1}）
  V1  朴素交换：每对删一端（按 Q 余类内交替），补 m=del+Q*t（|t| 最小，合数，N-m 合数且不在 S）
  V2  粗糙模仿交换：同 V1 但要求 N-m 无 <=z 的素因子（找不到则该对计入 fail，系统不再保证 r_S(N)=0）
指标（x=N）:
  rS     : r_S(N) 有序表示数（须为 0）
  pnt    : max_{x<=N} |pi_S(x)-pi(x)|，对照 sqrt(N)
  BVd(R) : sum_{2<=q<=R} max_{(a,q)=1} |Delta(q,a) - Delta_tot/phi(q)|，Delta=S-P 的带权计数差
  BVP(R) : 同式对 P 本身
  clsN(R): sum_{2<=q<=R,(q,N)=1} A(q,N)（补入元素落在 N mod q 类的个数）
  sgnN(R): sum_{2<=q<=R,(q,N)=1} [Delta(q,N mod q) - Delta_tot/phi(q)]（系统性带号偏差）
"""
import sys, math, random
import numpy as np

def sieve(n):
    s = np.ones(n+1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    return s

def spf_table(n):
    spf = np.zeros(n+1, dtype=np.int64)
    for i in range(2, n+1):
        if spf[i] == 0:
            spf[i::i][spf[i::i] == 0] = i
    return spf

def phi_table(n):
    ph = np.arange(n+1, dtype=np.int64)
    for i in range(2, n+1):
        if ph[i] == i:
            ph[i::i] -= ph[i::i] // i
    return ph

def build(N, isp, variant, Q=210, z=None, seed=1):
    rng = random.Random(seed)
    global FAIL
    primes = np.nonzero(isp[:N+1])[0]
    w = np.zeros(N+1, dtype=np.int64); w[primes] = 1
    pairs = [(int(p), N-int(p)) for p in primes if p < N//2 + 1 and isp[N-p] and p <= N-p]
    # 按小端模 Q 分组交替
    groups = {}
    for (p, q) in pairs:
        groups.setdefault(p % Q, []).append((p, q))
    dels = []
    for key in groups:
        for j, (p, q) in enumerate(sorted(groups[key])):
            if p == q:
                dels.append(p); continue
            dels.append(p if j % 2 == 0 else q)
    if variant == 'V0':
        # 删端重数 0，另一端重数 2
        for d in dels:
            w[d] = 0; w[N-d] = 2
        return w, [], dels
    for d in dels: w[d] = 0
    added = []
    spf = SPF
    def rough(n, zz):
        return n >= 2 and spf[n] > zz
    for d in dels:
        found = None
        for k in range(1, 4000):
            for t in (k, -k):
                m = d + Q*t
                if m < 2 or m > N-2: continue
                if isp[m] or w[m] != 0: continue          # m 合数且未用
                r = N - m
                if r < 2: continue
                if w[r] != 0: continue                     # N-m 不在 S（合数且未补）或是已删素数
                if isp[r] and w[r] == 0 and r not in DELSET: continue
                if z is not None and not rough(r, z): continue
                found = m; break
            if found: break
        if found is None:
            FAIL.append(d); continue
        w[found] = 1; added.append(found)
    return w, added, dels

def rS(w, N):
    idx = np.nonzero(w[:N])[0]
    return int(np.sum(w[idx] * w[N-idx]))

def bv(wt, R, N, PH, onlyN=False):
    idx = np.nonzero(wt)[0]; vals = wt[idx]
    tot = vals.sum(); out = 0.0
    for q in range(2, R+1):
        c = np.bincount(idx % q, weights=vals, minlength=q)
        red = np.array([math.gcd(a, q) == 1 for a in range(q)])
        dev = np.abs(c[red] - tot/PH[q]).max() if red.any() else 0
        out += dev
    return out

def signedN(d, R, N, PH):
    tot = d.sum(); s = 0.0
    idx = np.nonzero(d)[0]; vals = d[idx]
    for q in range(2, R+1):
        if math.gcd(q, N) != 1: continue
        s += vals[(N - idx) % q == 0].sum() - tot/PH[q]
    return s

def clsN(added, R, N):
    s = 0
    for q in range(2, R+1):
        if math.gcd(q, N) != 1: continue
        s += sum(1 for m in added if (N-m) % q == 0)
    return s

if __name__ == '__main__':
    Ns = [int(a) for a in sys.argv[1:]] or [1000006]
    M = max(Ns)
    ISP = sieve(M); SPF = spf_table(M); PH = phi_table(2000)
    for N in Ns:
        P = np.zeros(N+1, dtype=np.int64); P[np.nonzero(ISP[:N+1])[0]] = 1
        print('N=%d pi(N)=%d r(N)=%d sqrtN=%.0f N/log^2N=%.0f' % (N, P.sum(), rS(P, N), N**0.5, N/math.log(N)**2))
        Rs = [100, 300, 1000]
        bvP = {R: bv(P, R, N, PH) for R in Rs}
        print('  P   BV:', {R: round(bvP[R]) for R in Rs})
        for var, z in (('V0', None), ('V1', None), ('V2', 50), ('V2', 200), ('V2', 500)):
            DELSET = set()
            # 先取删除集（与构造内一致），再建系统
            _, _, dels0 = build(N, ISP, 'V0')
            DELSET = set(dels0); FAIL = []
            w, added, dels = build(N, ISP, var, z=z)
            d = w - P
            pnt = int(np.abs(np.cumsum(d)).max())
            line = '  %s z=%s rS=%d |D|=%d |A|=%d pnt=%d' % (var, z, rS(w, N), len(dels), len(added), pnt)
            line += ' BVd=' + str({R: round(bv(d, R, N, PH)) for R in Rs})
            line += ' fail=%d sgnN=%s' % (len(FAIL), {R: round(signedN(d, R, N, PH)) for R in (100, 1000)})
            line += ' BVS=' + str({R: round(bv(w, R, N, PH)) for R in Rs})
            if added: line += ' clsN=' + str({R: clsN(added, R, N) for R in (100, 1000)})
            print(line, flush=True)

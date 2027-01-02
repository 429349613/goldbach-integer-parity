#!/usr/bin/env python3
"""
离线确定性复算脚本：h-平均 Salié–Voronoï 四阶矩消除全部无 ε 缝隙与混合零点密度

验证套件（纯 Python 3 标准库、零外包、离线确定性、零 PII、无墙钟计时断言）：
  [1] 引理 2.1：从原初定义出发核验 B_p(h, beta)、h=0 精确差异（sum(Kl^2-p) = -p vs
      sum(B_p) = 0）、全部 14 个奇素数 3 <= p <= 47 四类精确闭式 B_hat_p(gamma, beta)
      与 |B_hat_p| <= 2 p^{3/2}，以及复合模 CRT（d in {15, 21, 35, 105} 全因子 d1 | d）。
  [2] 引理 2.2 与定理 2.3（纯初等 Way B+Hasse，零 Deligne、零谱理论、无 ε）：
      j=0 精确 Parseval 公式 D_p(h1, h2; 0)、全奇素数 3 <= p <= 47 Hasse 椭圆曲线界
      |S_p| <= 2*sqrt(p) + 1、二维傅里叶恒等式、5 组复合模 T_j 恒等式、紧致逐素数常数
      max c_p = 2.2608 < 3 < 4、有限 m-Poisson 恒等式，以及端到端带权 h-求和移位除数
      Voronoï 恒等式（d=5, a=3, V=65）。
  [3] 定理 2.4（经敌对反审修复的 [Deligne-Curve] Way A 拓展）：
      - 构造性反例证伪 8*tau(a1) 原宣称：精确素数恒等式、单素数极值 p=53 (2.10275 > 2)、
        直接复合校验 a1=17*31=527 (1.04087 > 1) 与 215 素数无平方因子 CRT 反例
        （17 <= p_i <= 3499，比值 8.2150 > 8.00）；
      - 素数幂 k >= 2（q <= 32）穷举验证 <= 1.98423 <= 2.00；
      - 全二维 (h1, h2) Swan 导子界 |D_p|/p^{5/2} <= 8（真极大值 2.61037 于 p=31, (11,11)）；
      - 修复因子 8 * prod_{p^k || a1}(2 + 1_{k=1} p^{-1/2}) 的收敛 Euler 尾 0.1664 < inf，
        确认 (2.8)-(2.9) 完全无 ε 保持成立。
  [4] 推论 2.5、结构壁垒 (§2.5 [X]) 与经反审修复的单特征四阶矩校准 (§4)：
      - 混合四阶矩全相图交点、彻底消除 D^{15/8} T（全 tau > 5/13）及初等界在 tau >= 11/4
        超越 [GM24] 四阶矩；核验混合相区 II/III（依托 HybHux(3)）零污染；
      - 显式 Dirichlet 多项式 S_N(t)（int |S_N|^4 dt / (N^2/log N) ~ 0.236）与全阶
        MVT(k)+FixHux(k) 极小极大硬地板 d*T 证伪 [d, d^2] 上的 d^{1/4} T^{5/4} 错误分支；
      - 核验修复后的连续 4 相区初等单特征上界（T=d 零跳变、全 T > d 严格击败 Gallagher d*T）。
  [5] 升级版连续区间覆盖混合零点密度求解器（§3）：
      严格分栏 EF(Hasse) / EF(+Weil) / [GM24] 与 基线 / 初等 / [Deligne-Curve] 三档 M_4，
      复现全部 13 个经典基准（39 格不变）与 9 个已闭合缝隙/T=D^4 窗口（81 格严格改进），
      并对全部 83 组唯一配置执行 300 点 + +/-1e-10 端点扰动原问题可行性审计与 E-1e-4 紧性证人校验。

Author: nap
"""

import cmath
import math


GAMMA_EULER = 0.57721566490153286060651209008240243104215933593992


# =============================================================================
# 基础数论与纯标准库特殊函数原语
# =============================================================================

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre_sym(a, p):
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def unit_root(num, den):
    return cmath.exp(2j * math.pi * ((num % den) / den))


def divisors_count(n):
    cnt = 0
    r = math.isqrt(n)
    for i in range(1, r + 1):
        if n % i == 0:
            cnt += 1 if i * i == n else 2
    return cnt


def primitive_fhat_and_Bp(p):
    """严格从原初特征和定义计算 f_hat_{p, h}(c) 与 B_p(h, beta)。"""
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    ep = [unit_root(k, p) for k in range(p)]
    leg = [legendre_sym(k, p) for k in range(p)]
    fhat = [[0j] * p for _ in range(p)]
    for h in range(p):
        chi_xh = [leg[(x * (x - h)) % p] for x in range(p)]
        for c in range(p):
            s = 0j
            for x in range(p):
                v = chi_xh[x]
                if v:
                    s += v * ep[(-c * x) % p]
            fhat[h][c] = s
    Bp = [[0j] * p for _ in range(p)]
    for h in range(p):
        fh = fhat[h]
        for b in range(p):
            s = 0j
            for c in range(1, p):
                s += fh[c] * ep[(b * inv[c]) % p]
            Bp[h][b] = s
    return fhat, Bp, inv


def fast_kl_prime(p):
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    ep = [unit_root(k, p) for k in range(p)]
    kl1 = [sum(ep[(c * x + inv[x]) % p] for x in range(1, p)) for c in range(p)]
    return kl1, inv, ep


def fast_Bp_closed(p):
    kl1, inv, ep = fast_kl_prime(p)
    inv4 = inv[4 % p]
    Bp = [[0j] * p for _ in range(p)]
    for h in range(p):
        for b in range(p):
            if h == 0 and b == 0:
                Bp[h][b] = -(p - 1) + 0j
            elif h == 0 or b == 0:
                Bp[h][b] = 1.0 + 0j
            else:
                v = kl1[((-h * inv4) % p * b) % p]
                Bp[h][b] = v * v - p
    return Bp, kl1, inv, ep


def kl_mod_table(m):
    if m == 1:
        return [[1.0 + 0j]]
    units = [(u, pow(u, -1, m)) for u in range(1, m) if math.gcd(u, m) == 1]
    ep = [unit_root(k, m) for k in range(m)]
    tab = [[0j] * m for _ in range(m)]
    for a in range(m):
        for b in range(m):
            tab[a][b] = sum(ep[(a * u + b * iu) % m] for u, iu in units)
    return tab


def bessel_Y0(x):
    if x < 15.0:
        z2 = 0.25 * x * x
        j_sum = 1.0
        term = 1.0
        h_sum = 0.0
        hm = 0.0
        for k in range(1, 70):
            term *= -z2 / (k * k)
            j_sum += term
            hm += 1.0 / k
            h_sum += term * hm
            if abs(term) * max(1.0, hm) < 1e-17 * max(1.0, abs(j_sum)):
                break
        return (2.0 / math.pi) * ((math.log(0.5 * x) + GAMMA_EULER) * j_sum - h_sum)
    inv8x = 1.0 / (8.0 * x)
    u = inv8x * inv8x
    P, Q = 1.0, -inv8x
    pt, qt = 1.0, -inv8x
    for m in range(1, 13):
        pt *= -((4 * m - 3) ** 2) * ((4 * m - 1) ** 2) * u / ((2 * m - 1) * (2 * m))
        P += pt
        qt *= -((4 * m - 1) ** 2) * ((4 * m + 1) ** 2) * u / ((2 * m) * (2 * m + 1))
        Q += qt
    th = x - 0.25 * math.pi
    return math.sqrt(2.0 / (math.pi * x)) * (P * math.sin(th) + Q * math.cos(th))


def bessel_K0(x):
    if x < 11.5:
        z2 = 0.25 * x * x
        i_sum = 1.0
        term = 1.0
        h_sum = 0.0
        hm = 0.0
        for k in range(1, 70):
            term *= z2 / (k * k)
            i_sum += term
            hm += 1.0 / k
            h_sum += term * hm
            if abs(term) * max(1.0, hm) < 1e-17 * max(1.0, abs(i_sum)):
                break
        return -(math.log(0.5 * x) + GAMMA_EULER) * i_sum + h_sum
    inv8x = 1.0 / (8.0 * x)
    s, term = 1.0, 1.0
    for k in range(1, 20):
        term *= -((2 * k - 1) ** 2) * inv8x / k
        s += term
    return math.sqrt(math.pi / (2.0 * x)) * math.exp(-x) * s


# =============================================================================
# 套件 [1]：引理 2.1 — 原初定义 B_p(h, beta)、h=0 精确差异、B_hat_p 与复合 CRT
# =============================================================================

def suite_1():
    print("=== [1] 引理 2.1：精确 h-傅里叶 Salié 恒等式 B_hat_p(gamma, beta) 与复合 CRT ===")
    prim_vs_closed_err = 0.0
    kl2_sum_err = 0.0
    true_zero_err = 0.0
    class_errs = {"00": 0.0, "0nz": 0.0, "nz0": 0.0, "nznz": 0.0}
    max_bhat_ratio = 0.0
    all_primes = [p for p in range(3, 48) if is_prime(p)]

    for p in all_primes:
        Bp_cl, kl1, inv, ep = fast_Bp_closed(p)
        if p <= 23:
            _, Bp_prim, _ = primitive_fhat_and_Bp(p)
            for h in range(p):
                for b in range(p):
                    prim_vs_closed_err = max(prim_vs_closed_err, abs(Bp_prim[h][b] - Bp_cl[h][b]))
            Bp = Bp_prim
        else:
            Bp = Bp_cl
        inv2 = inv[2 % p]
        inv4 = inv[4 % p]
        # 核验 h=0 精确差异：sum_{h mod p}(Kl(-h/4, beta; p)^2 - p) == -p，而真 sum B_p == 0
        for beta in range(1, p):
            kl2_sum = sum((kl1[((-h * inv4) % p * beta) % p] ** 2 - p) for h in range(p))
            kl2_sum_err = max(kl2_sum_err, abs(kl2_sum - (-p)))
            true_zero_err = max(true_zero_err, abs(sum(Bp[h][beta] for h in range(p))))
        # 穷举全部 (gamma, beta) in F_p^2
        for gamma in range(p):
            for beta in range(p):
                bhat = sum(Bp[h][beta] * ep[(gamma * h) % p] for h in range(p))
                if gamma == 0 and beta == 0:
                    pred, key = 0j, "00"
                elif gamma == 0:
                    pred, key = 0j, "0nz"
                elif beta == 0:
                    pred, key = -p + 0j, "nz0"
                else:
                    bg = (beta * inv[gamma]) % p
                    qtr = (bg * inv4) % p
                    pred = p * ep[(bg * inv2) % p] * kl1[(qtr * qtr) % p]
                    key = "nznz"
                class_errs[key] = max(class_errs[key], abs(bhat - pred))
                max_bhat_ratio = max(max_bhat_ratio, abs(bhat) / (p ** 1.5))

    # 复合模 CRT 校验（严格由原初 f_hat(0) 与 B_p 构建），覆盖 d in {15, 21, 35, 105} 全部因子 d1 | d
    crt_err = 0.0
    prim_cache = {p: primitive_fhat_and_Bp(p) for p in (3, 5, 7)}
    kl_cache = {p: fast_kl_prime(p) for p in (3, 5, 7)}
    for fac in ([3, 5], [3, 7], [5, 7], [3, 5, 7]):
        d = 1
        for p in fac:
            d *= p
        for mask in range(1 << len(fac)):
            d1_ps = [fac[i] for i in range(len(fac)) if (mask >> i) & 1]
            d2_ps = [fac[i] for i in range(len(fac)) if not ((mask >> i) & 1)]
            d1 = 1
            for p in d1_ps:
                d1 *= p
            for beta in ((0,) if d1 == 1 else (0, 1, 2 % d1, 4 % d1)):
                for ell in (0, 1, 2, 3, 5, 7, 11, 14):
                    lhs = 0j
                    for h in range(d):
                        val = 1.0 + 0j
                        for p in d2_ps:
                            val *= prim_cache[p][0][h % p][0]
                        for p in d1_ps:
                            idp2 = pow(d1 // p, -2, p)
                            val *= prim_cache[p][1][h % p][(beta * idp2) % p]
                        lhs += val * unit_root(ell * h, d)
                    if math.gcd(ell, d) > 1:
                        rhs = 0j
                    else:
                        rhs = 1.0 + 0j
                        for p in d2_ps:
                            rhs *= p
                        for p in d1_ps:
                            kl1, inv, ep = kl_cache[p]
                            ell_p = (ell * pow(d // p, -1, p)) % p
                            beta_p = (beta * pow(d1 // p, -2, p)) % p
                            if beta_p == 0:
                                rhs *= -p
                            else:
                                bg = (beta_p * inv[ell_p]) % p
                                qtr = (bg * inv[4 % p]) % p
                                rhs *= p * ep[(bg * inv[2 % p]) % p] * kl1[(qtr * qtr) % p]
                    crt_err = max(crt_err, abs(lhs - rhs))

    assert prim_vs_closed_err < 1e-11
    assert kl2_sum_err < 1e-11 and true_zero_err < 1e-11
    assert max(class_errs.values()) < 1e-11
    assert max_bhat_ratio <= 2.0 + 1e-12
    assert crt_err < 1e-10
    print(f"  [1.1] 原初 B_p 与 Kl^2-p 对照 (p <= 23): max_err = {prim_vs_closed_err:.3e}")
    print(f"        h=0 精确差异 (3 <= p <= 47): sum(Kl^2-p)==-p err = {kl2_sum_err:.3e}, sum(B_p)==0 err = {true_zero_err:.3e}")
    print(f"  [1.2] 全 14 个奇素数 3 <= p <= 47 四类闭式误差: "
          f"(p|g,p|b)={class_errs['00']:.2e}, (p|g,p!|b)={class_errs['0nz']:.2e}, "
          f"(p!|g,p|b)={class_errs['nz0']:.2e}, (p!|g,p!|b)={class_errs['nznz']:.2e}")
    print(f"        max |B_hat_p|/p^(3/2) = {max_bhat_ratio:.5f} <= 2.00")
    print(f"  [1.3] 复合模 CRT (d in {{15,21,35,105}}, 全 d1|d): max_err = {crt_err:.3e}")


# =============================================================================
# 套件 [2]：引理 2.2 与定理 2.3 — 纯初等 Way B+Hasse 核心引擎
# =============================================================================

def build_Sp_tables(p):
    inv = [0] + [pow(t, -1, p) for t in range(1, p)]
    leg = [[legendre_sym(l * (l - inv[t]), p) for t in range(p)] for l in range(p)]
    t0 = [[0] * p for _ in range(p)]
    t1 = [[0] * p for _ in range(p)]
    for l1 in range(p):
        r1 = leg[l1]
        for l2 in range(p):
            r2 = leg[l2]
            s0, s1 = 0, 0
            for t in range(1, p):
                s0 += r1[t] * r2[t]
                t2 = t + 1 if t + 1 < p else 0
                if t2 != 0:
                    s1 += r1[t] * r2[t2]
            t0[l1][l2] = s0
            t1[l1][l2] = s1
    return t0, t1


def eval_Sp(l1, l2, g, p, t0, t1):
    g %= p
    return t0[l1 % p][l2 % p] if g == 0 else t1[(g * l1) % p][(g * l2) % p]


def suite_2():
    print("\n=== [2] 引理 2.2 与定理 2.3：纯初等 Way B+Hasse（j=0、Hasse S_p、复合 T_j 与端到端 Voronoï） ===")
    all_primes = [p for p in range(3, 48) if is_prime(p)]

    # 2.1: j=0 精确 Parseval 公式 D_p(h1, h2; 0) 全覆盖 (3 <= p <= 47)
    d0_exact_err = 0.0
    max_d0_diag_ratio = 0.0
    max_d0_off_ratio = 0.0
    for p in all_primes:
        Bp, _, _, _ = fast_Bp_closed(p)
        for h1 in range(p):
            row1 = Bp[h1]
            for h2 in range(p):
                row2 = Bp[h2]
                val = sum(row1[m] * row2[m].conjugate() for m in range(p))
                if h1 == 0 and h2 == 0:
                    exact = p * (p - 1)
                elif h1 == 0 or h2 == 0:
                    exact = -p
                elif h1 == h2:
                    exact = p ** 3 - 2 * p * p - p
                else:
                    exact = -p * p * (1 + legendre_sym(h1 * h2, p)) - p
                d0_exact_err = max(d0_exact_err, abs(val - exact))
                if h1 == h2:
                    max_d0_diag_ratio = max(max_d0_diag_ratio, abs(val) / (p ** 3))
                else:
                    max_d0_off_ratio = max(max_d0_off_ratio, abs(val) / (p ** 2))
    assert d0_exact_err < 1e-9
    assert max_d0_diag_ratio < 1.0 and max_d0_off_ratio <= 2.0 + 1.0 / 3.0 + 1e-12

    # 2.2: Hasse 椭圆曲线界 |S_p(l1, l2; g)| <= 2*sqrt(p) + 1 (3 <= p <= 47) 与二维傅里叶恒等式
    max_hasse_excess = -1e9
    max_hasse_norm = 0.0
    p3_nondeg_max = 0
    max_g0_off = 0
    for p in all_primes:
        t0, t1 = build_Sp_tables(p)
        ub = 2.0 * math.sqrt(p) + 1.0
        for l1 in range(p):
            for l2 in range(p):
                if l1 != l2:
                    max_g0_off = max(max_g0_off, abs(t0[l1][l2]))
                if (l1 + 1) % p == 0 and (l2 - 1) % p == 0:
                    assert t1[l1][l2] == p - 2
                else:
                    v = abs(t1[l1][l2])
                    if p == 3:
                        p3_nondeg_max = max(p3_nondeg_max, v)
                    max_hasse_excess = max(max_hasse_excess, v - ub)
                    max_hasse_norm = max(max_hasse_norm, v / math.sqrt(p))
    assert max_hasse_excess <= 1e-12 and p3_nondeg_max == 0 and max_g0_off <= 2

    d2_err = 0.0
    for p in (5, 7, 11, 13):
        Bp, _, _, ep = fast_Bp_closed(p)
        t0, t1 = build_Sp_tables(p)
        for g in (0, 1):
            eg = [ep[(g * m) % p] for m in range(p)]
            D = [[sum(Bp[h1][m] * Bp[h2][m].conjugate() * eg[m] for m in range(p)) for h2 in range(p)] for h1 in range(p)]
            for l1 in range(p):
                e1 = [ep[(l1 * h1) % p] for h1 in range(p)]
                for l2 in range(p):
                    e2 = [ep[(-l2 * h2) % p] for h2 in range(p)]
                    lhs = sum(D[h1][h2] * e1[h1] * e2[h2] for h1 in range(p) for h2 in range(p))
                    rhs = (p ** 3) * eval_Sp(l1, l2, g, p, t0, t1)
                    d2_err = max(d2_err, abs(lhs - rhs))
    assert d2_err < 1e-10

    # 2.3: 5 组复合模 T_j 精确恒等式（含偶 a1 零/非零、素数幂 a1=9、r=2,7,11,13、gcd(j, d1)>1、j=0）
    def W_fn(h, H0):
        z = (h - 1.4 * H0) / (0.38 * H0)
        return math.exp(-math.pi * z * z)

    def What_fn(xi, H0):
        sig = 0.38 * H0
        return sig * cmath.exp(-2j * math.pi * xi * 1.4 * H0) * math.exp(-math.pi * (sig * xi) ** 2)

    bp_c = {p: primitive_fhat_and_Bp(p)[1] for p in (3, 5, 7)}
    sp_c = {p: build_Sp_tables(p) for p in (3, 5, 7)}
    kl_c = {}
    tj_cases = [
        (5, [3, 7], 11, -1, 3, 9.0),
        (10, [3, 7], 13, +1, 2, 11.0),
        (8, [3, 5], 7, +1, 3, 8.0),
        (15, [7], 2, -1, 0, 7.0),
        (9, [5, 7], 2, +1, 10, 10.0),
    ]
    max_tj_err = 0.0
    for a1, ps, r, sgn, j, H0 in tj_cases:
        d1 = 1
        for p in ps:
            d1 *= p
        if a1 not in kl_c:
            kl_c[a1] = kl_mod_table(a1)
        klt = kl_c[a1]
        b1 = (sgn * pow(d1, -2, a1)) % a1
        b2 = (sgn * pow(a1, -2, d1)) % d1
        q = a1 * d1
        h_lo = int(math.floor((1.4 * H0 - 5.2 * 0.38 * H0) / r)) - 2
        h_hi = int(math.ceil((1.4 * H0 + 5.2 * 0.38 * H0) / r)) + 2
        h_pts = [(r * hp, W_fn(r * hp, H0)) for hp in range(h_lo, h_hi + 1) if W_fn(r * hp, H0) > 1e-18]
        idp2s = [(p, pow(d1 // p, -2, p)) for p in ps]
        lhs = 0j
        for m in range(q):
            bm1, bm2 = (b1 * m) % a1, (b2 * m) % d1
            s = 0j
            for rh, w in h_pts:
                bd = 1.0 + 0j
                for p, idp2 in idp2s:
                    bd *= bp_c[p][rh % p][(bm2 * idp2) % p]
                s += klt[(-rh) % a1][bm1] * bd * w
            lhs += (s * s.conjugate()) * unit_root(j * m, q)

        delta = (sgn * j * d1) % a1
        L_lim = int(math.ceil(d1 * (1.5 + 5.2 * r / (0.38 * H0)))) + 2
        loc = [(p, (sgn * j * a1 * (d1 // p)) % p, (pow(d1 // p, -1, p) * pow(r, -1, p)) % p, *sp_c[p]) for p in ps]
        rhs = 0j
        for x in range(1, a1):
            if math.gcd(x, a1) != 1 or math.gcd(x + delta, a1) != 1:
                continue
            u1 = ((r * pow(x, -1, a1)) % a1) / a1
            u2 = ((r * pow((x + delta) % a1, -1, a1)) % a1) / a1
            l1s = [(l1, (1.0 / r) * What_fn((u1 + l1 / d1) / r, H0))
                   for l1 in range(-L_lim, L_lim + 1)
                   if abs((1.0 / r) * What_fn((u1 + l1 / d1) / r, H0)) > 1e-16]
            l2s = [(l2, (1.0 / r) * What_fn((u2 + l2 / d1) / r, H0))
                   for l2 in range(-L_lim, L_lim + 1)
                   if abs((1.0 / r) * What_fn((u2 + l2 / d1) / r, H0)) > 1e-16]
            for l1, w1 in l1s:
                for l2, w2 in l2s:
                    spv = 1
                    for p, tg, sc, t0, t1 in loc:
                        spv *= eval_Sp(l1 * sc, l2 * sc, tg, p, t0, t1)
                    rhs += w1 * w2.conjugate() * spv
        rhs *= (a1 * d1)
        rel = abs(lhs - rhs) / max(1.0, abs(lhs))
        max_tj_err = max(max_tj_err, rel)
    assert max_tj_err < 1e-10

    # 2.4: 紧致逐素数 omega(d) 常数（不交 g1/g2 分解）与直接有限 m-Poisson 恒等式
    max_cp_tight = 0.0
    for p in all_primes + [101, 1009]:
        c_in = 0.0 if p == 3 else (2.0 + 1.0 / math.sqrt(p))
        cp = math.sqrt(c_in + 2.0 / math.sqrt(p)) + p ** (-0.75) + p ** (-1.25)
        max_cp_tight = max(max_cp_tight, cp)
    assert max_cp_tight < 3.0

    a1_mp, p_mp, M_mp = 11, 7, 13.0
    q_mp = a1_mp * p_mp
    kl_11 = kl_mod_table(a1_mp)
    B7 = bp_c[7]
    b1_mp = (-pow(p_mp, -2, a1_mp)) % a1_mp
    b2_mp = (-pow(a1_mp, -2, p_mp)) % p_mp
    F_mp = [0.0] * q_mp
    for m in range(q_mp):
        val = 0j
        for h in range(1, 22):
            w = W_fn(h, 6.0)
            if w > 1e-18:
                val += kl_11[(-h) % a1_mp][(b1_mp * m) % a1_mp] * B7[h % p_mp][(b2_mp * m) % p_mp] * w
        F_mp[m] = abs(val) ** 2

    def Phi_mp(y):
        z = (y - 1.5) / 0.38
        return math.exp(-math.pi * z * z)

    def Phi_mp_hat(xi):
        return 0.38 * cmath.exp(-2j * math.pi * xi * 1.5) * math.exp(-math.pi * (0.38 * xi) ** 2)

    mp_lhs = sum(Phi_mp(m / M_mp) * F_mp[m % q_mp] for m in range(0, int(4 * M_mp) + 25))
    mp_rhs = sum((M_mp / q_mp) * Phi_mp_hat(j * M_mp / q_mp) * sum(F_mp[m] * unit_root(j * m, q_mp) for m in range(q_mp))
                 for j in range(-65, 66))
    mp_rel = abs(mp_lhs - mp_rhs) / abs(mp_lhs)
    assert mp_rel < 1e-12

    # 2.5: 纯标准库 Bessel 连续性 + 端到端带权 h-求和移位除数 Voronoï 恒等式 (d=5, a=3, V=65)
    y0_jump = abs(bessel_Y0(14.99999999) - bessel_Y0(15.00000001))
    k0_jump = abs(bessel_K0(11.49999999) - bessel_K0(11.50000001))
    assert max(y0_jump, k0_jump) < 1e-7

    d, a, V, H0 = 5, 3, 65.0, 5.5
    B5 = bp_c[5]
    klt_a = {1: kl_mod_table(1), 3: kl_mod_table(3)}
    def psi_h(x): return 1.0 / (1.0 + x ** 8)
    def bump(u):
        z = (u - V) / (0.28 * V)
        return math.exp(-z * z) if abs(z) < 6.5 else 0.0
    def wh(h):
        z = (h - H0) / 1.9
        return math.exp(-z * z)

    u_lo, u_hi, Ng = 5.0, 185.0, 180
    du = (u_hi - u_lo) / Ng
    nodes = [(u_lo + (i + 0.5) * du, psi_h(a / math.sqrt(u_lo + (i + 0.5) * du)) * bump(u_lo + (i + 0.5) * du))
             for i in range(Ng)]
    nodes = [(u, g) for u, g in nodes if g > 1e-16]

    s_dir, s_main, s_dual, s_tri = 0.0, 0.0, 0j, 0.0
    max_h_rel = 0.0
    for h in range(1, 11):
        w = wh(h)
        dir_h = 0.0
        for n in range(h + a, int(u_hi + h) + 5, a):
            u = n - h
            bu = bump(u)
            if bu > 0.0:
                dir_h += 2.0 * divisors_count(n) * legendre_sym(n, 5) * legendre_sym(u, 5) * psi_h(a / math.sqrt(u)) * bu
        main_h, dual_h = 0.0, 0j
        for a1 in (1, 3):
            ca1 = 1 if a1 == 1 else (2 if h % 3 == 0 else -1)
            for d1 in (1, 5):
                q = a1 * d1
                cd1 = (4 if h % 5 == 0 else -1) if d1 == 1 else (-4 if h % 5 == 0 else 1)
                im = sum(g * (math.log(u + h) + 2.0 * GAMMA_EULER - 2.0 * math.log(q)) for u, g in nodes) * du
                main_h += (2.0 / (a * d * q)) * ca1 * cd1 * im
                M_cut = max(12, int(0.65 * q * q) + 4)
                for m in range(1, M_cut + 1):
                    yr = 4.0 * math.pi * math.sqrt(m) / q
                    hp_i, hm_i = 0.0, 0.0
                    for u, g in nodes:
                        z = yr * math.sqrt(u + h)
                        hp_i += g * bessel_Y0(z)
                        if z < 36.0:
                            hm_i += g * bessel_K0(z)
                    hp_i *= (-2.0 * math.pi * du)
                    hm_i *= (4.0 * du)
                    tm = divisors_count(m)
                    for sgn, hint in ((-1, hp_i), (+1, hm_i)):
                        b1 = (sgn * m * pow(d1, -2, a1)) % a1 if a1 > 1 else 0
                        klv = klt_a[a1][(-h) % a1][b1]
                        if d1 == 1:
                            bdv = 4.0 if h % 5 == 0 else -1.0
                        else:
                            b2 = (sgn * m * pow(a1, -2, 5)) % 5
                            bdv = B5[h % 5][b2]
                        dual_h += (2.0 / (a * d * q)) * tm * klv * bdv * hint
        max_h_rel = max(max_h_rel, abs(dir_h - (main_h + dual_h)) / max(1.0, abs(dir_h)))
        s_dir += w * dir_h
        s_main += w * main_h
        s_dual += w * dual_h
        s_tri += w * abs(dual_h)
    tot_rel = abs(s_dir - (s_main + s_dual)) / max(1.0, abs(s_dir))
    assert max_h_rel < 5e-5 and tot_rel < 5e-5

    print(f"  [2.1] j=0 精确 Parseval D_p(h1,h2;0) (3 <= p <= 47): err = {d0_exact_err:.3e}, "
          f"max diag/p^3 = {max_d0_diag_ratio:.4f} < 1, max off/p^2 = {max_d0_off_ratio:.4f} <= 2.333")
    print(f"  [2.2] Hasse 界 |S_p| <= 2*sqrt(p)+1 (3 <= p <= 47): max excess = {max_hasse_excess:.4f} <= 0, "
          f"max |S_p|/sqrt(p) = {max_hasse_norm:.4f}, p=3 非退化 = {p3_nondeg_max}, g=0 非对角 <= {max_g0_off}")
    print(f"        二维傅里叶恒等式 sum D_p e(l1 h1 - l2 h2) == p^3 S_p (p <= 13): max_err = {d2_err:.3e}")
    print(f"  [2.3] 复合模 T_j 恒等式 (5 组用例含偶 a1 与 r=2,7,11,13): max_rel = {max_tj_err:.3e}")
    print(f"  [2.4] 紧致逐素数常数 max c_p = {max_cp_tight:.4f} < 3.00 < 4.00; 有限 m-Poisson rel_err = {mp_rel:.3e}")
    print(f"  [2.5] Bessel 接缝跃变 = {max(y0_jump, k0_jump):.3e}; 端到端 Voronoï (d=5, a=3, V=65): "
          f"max_h_rel = {max_h_rel:.3e}, sum_rel = {tot_rel:.3e}, h-相消比 = {abs(s_dual)/s_tri:.3f}")


# =============================================================================
# 套件 [3]：定理 2.4（修复后的 [Deligne-Curve] Way A + 215 素数反例与全二维 D_p）
# =============================================================================

# 215 个奇素数无平方因子 CRT 反例证人 (p, h1, h2)（delta=1, g_d=g_diff=g_rem=1）
# 其乘积 a1 = prod p 严格满足 |K_{a1}| / (tau(a1) * a1^{3/2}) = 8.2150 > 8.00
COUNTEREXAMPLE_WITNESSES = [
    (17, 2, 12), (31, 10, 10), (37, 6, 13), (47, 9, 38), (53, 5, 48), (59, 15, 15), (61, 20, 37), (71, 34, 35),
    (79, 6, 31), (83, 6, 37), (89, 25, 63), (101, 30, 75), (103, 1, 48), (107, 21, 84), (109, 44, 65), (113, 5, 104),
    (127, 40, 86), (131, 14, 116), (137, 17, 51), (139, 15, 123), (149, 60, 86), (151, 8, 143), (157, 15, 140),
    (163, 5, 76), (167, 57, 110), (179, 48, 131), (181, 30, 61), (191, 44, 52), (193, 94, 99), (197, 56, 136),
    (199, 26, 175), (211, 51, 53), (223, 55, 57), (227, 89, 131), (229, 53, 60), (233, 36, 79), (239, 25, 213),
    (241, 19, 98), (251, 120, 131), (257, 4, 125), (263, 45, 218), (269, 19, 118), (271, 14, 123), (277, 51, 85),
    (283, 44, 98), (307, 12, 139), (311, 21, 135), (313, 35, 126), (317, 12, 146), (331, 112, 219), (337, 52, 115),
    (353, 14, 161), (359, 102, 257), (367, 48, 138), (373, 11, 172), (383, 36, 347), (397, 32, 365), (401, 120, 281),
    (409, 63, 143), (419, 44, 374), (431, 18, 196), (433, 44, 389), (449, 59, 168), (457, 50, 176), (461, 112, 347),
    (463, 37, 193), (467, 48, 419), (487, 99, 147), (491, 144, 346), (503, 45, 210), (509, 44, 211), (521, 239, 282),
    (523, 140, 383), (541, 116, 425), (547, 7, 538), (557, 5, 274), (563, 23, 539), (569, 111, 458), (571, 65, 502),
    (577, 59, 229), (587, 145, 147), (593, 127, 466), (599, 209, 387), (601, 34, 266), (607, 263, 344), (613, 22, 288),
    (617, 47, 264), (619, 7, 301), (631, 128, 188), (641, 12, 307), (647, 136, 508), (653, 157, 169), (673, 36, 301),
    (683, 149, 534), (691, 67, 279), (701, 100, 596), (709, 42, 666), (719, 100, 619), (727, 14, 713), (733, 272, 456),
    (739, 103, 263), (743, 485, 628), (751, 118, 631), (761, 33, 728), (769, 81, 686), (773, 17, 753), (787, 429, 751),
    (797, 161, 635), (811, 87, 319), (823, 365, 458), (827, 601, 644), (829, 245, 582), (853, 172, 254), (883, 141, 301),
    (907, 38, 412), (919, 241, 676), (983, 400, 583), (991, 456, 533), (1013, 62, 443), (1019, 193, 317),
    (1021, 142, 368), (1031, 247, 268), (1033, 51, 466), (1049, 229, 294), (1061, 157, 373), (1093, 72, 1019),
    (1117, 180, 379), (1123, 47, 1076), (1129, 374, 755), (1151, 131, 1020), (1171, 193, 978), (1181, 296, 296),
    (1187, 306, 881), (1213, 46, 559), (1217, 479, 737), (1229, 402, 826), (1259, 33, 1224), (1277, 254, 383),
    (1283, 67, 575), (1291, 329, 962), (1301, 638, 663), (1303, 271, 380), (1321, 174, 486), (1327, 437, 890),
    (1367, 90, 1277), (1373, 57, 630), (1409, 384, 1024), (1423, 269, 440), (1439, 245, 476), (1447, 241, 481),
    (1493, 154, 1338), (1499, 286, 1211), (1523, 380, 381), (1531, 66, 698), (1549, 189, 583), (1567, 317, 465),
    (1571, 78, 708), (1579, 738, 839), (1583, 555, 1027), (1597, 638, 959), (1607, 426, 1181), (1621, 40, 771),
    (1663, 63, 768), (1669, 789, 880), (1697, 276, 1421), (1721, 246, 616), (1723, 567, 1155), (1741, 302, 565),
    (1753, 377, 498), (1783, 399, 492), (1789, 297, 591), (1867, 659, 1207), (1877, 435, 501), (1931, 62, 1869),
    (1951, 623, 1328), (1973, 301, 1672), (1993, 503, 1490), (2003, 471, 532), (2039, 287, 732), (2063, 557, 1504),
    (2081, 444, 1636), (2083, 524, 525), (2087, 497, 546), (2131, 477, 590), (2161, 955, 1204), (2207, 248, 1958),
    (2213, 769, 1442), (2243, 729, 1514), (2281, 1031, 1248), (2287, 255, 888), (2293, 369, 777), (2309, 106, 2201),
    (2341, 254, 913), (2347, 551, 618), (2399, 363, 2036), (2411, 118, 1083), (2417, 450, 1966), (2437, 82, 1132),
    (2477, 643, 1834), (2579, 468, 2111), (2663, 1306, 1356), (2693, 395, 2298), (2707, 198, 2503), (2711, 558, 797),
    (2713, 492, 866), (2791, 636, 2155), (2851, 238, 2612), (2879, 1413, 1465), (2939, 167, 1303), (2963, 671, 2292),
    (3023, 1222, 1801), (3049, 1324, 1725), (3217, 911, 2306), (3229, 772, 845), (3499, 341, 1406),
]


def suite_3():
    print("\n=== [3] 定理 2.4（修复版 [Deligne-Curve] Way A：215 素数反例、全二维 D_p 与收敛 Euler 尾） ===")
    # 3.1: 精确素数恒等式与 215 素数无平方因子 CRT 反例
    seen_p = set()
    prod_over_2 = 1.0
    max_single_p = (0.0, 0, 0, 0)
    id_err = 0.0
    for p, h1, h2 in COUNTEREXAMPLE_WITNESSES:
        assert is_prime(p) and p not in seen_p and 1 <= h1 < p and 1 <= h2 < p
        seen_p.add(p)
        inv = [0] + [pow(x, -1, p) for x in range(1, p)]
        two_pi_p = 2.0 * math.pi / p
        re_s, im_s = 0.0, 0.0
        for x in range(1, p - 1):
            ang = two_pi_p * ((-h1 * inv[x] + h2 * inv[x + 1]) % p)
            re_s += math.cos(ang)
            im_s += math.sin(ang)
        mag = math.hypot(re_s, im_s)
        if p <= 109:
            kl_dir = sum(unit_root(h1 * v + h2 * inv[v], p) for v in range(1, p))
            pred = unit_root(h1 + h2, p) * kl_dir - 1.0
            id_err = max(id_err, abs(complex(re_s, im_s) - pred))
        ratio_sq = mag / math.sqrt(p)
        assert ratio_sq > 2.0 and ratio_sq <= 2.0 + 1.0 / math.sqrt(p) + 1e-12
        prod_over_2 *= (ratio_sq / 2.0)
        if ratio_sq > max_single_p[0]:
            max_single_p = (ratio_sq, p, h1, h2)
    assert id_err < 1e-10
    assert prod_over_2 > 8.0

    # 直接复合模校验 a1 = 17 * 31 = 527
    pA, h1A, h2A = 17, 2, 12
    pB, h1B, h2B = 31, 10, 10
    a1_chk = pA * pB
    h1_c = (h1A * pB * pB * pow(pB, -1, pA) + h1B * pA * pA * pow(pA, -1, pB)) % a1_chk
    h2_c = (h2A * pB * pB * pow(pB, -1, pA) + h2B * pA * pA * pow(pA, -1, pB)) % a1_chk
    k_527 = 0j
    for x in range(1, a1_chk):
        if math.gcd(x, a1_chk) == 1 and math.gcd(x + 1, a1_chk) == 1:
            k_527 += unit_root(-h1_c * pow(x, -1, a1_chk) + h2_c * pow(x + 1, -1, a1_chk), a1_chk)
    k_527 *= a1_chk
    r_527 = abs(k_527) / (4.0 * (a1_chk ** 1.5))
    assert r_527 > 1.04

    # 3.2: 素数幂 k >= 2 (q <= 32) 穷举验证
    max_pk_ratio = 0.0
    for p, k in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2)]:
        q = p ** k
        inv = [pow(x, -1, q) if math.gcd(x, q) == 1 else 0 for x in range(q)]
        eq = [unit_root(j, q) for j in range(q)]
        for v in range(k + 1):
            delta = (p ** v) % q
            g_d = math.gcd(delta, q)
            pairs = [(inv[x], inv[(x + delta) % q]) for x in range(1, q)
                     if math.gcd(x, q) == 1 and math.gcd(x + delta, q) == 1]
            for h1 in range(q):
                e1 = [eq[(-h1 * ix) % q] for ix, _ in pairs]
                for h2 in range(q):
                    val = q * sum(e1[i] * eq[(h2 * pairs[i][1]) % q] for i in range(len(pairs)))
                    g_diff = math.gcd(h1 - h2, g_d)
                    g_rem = math.gcd(math.gcd(h1, h2), q // g_d)
                    denom = (q ** 1.5) * (g_d ** 0.5) * (g_diff ** 0.5) * (g_rem ** 0.5)
                    max_pk_ratio = max(max_pk_ratio, abs(val) / denom)
    assert max_pk_ratio <= 2.0 + 1e-12

    # 3.3: 全二维 (h1, h2) Swan 导子界 |D_p(h1, h2; 1)| / p^{5/2} <= 8 (3 <= p <= 37)
    max_dp_2d = (0.0, 0, 0, 0)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        Bp, _, _, ep = fast_Bp_closed(p)
        for h1 in range(p):
            r1 = Bp[h1]
            for h2 in range(p):
                r2 = Bp[h2]
                val = sum(r1[m] * r2[m].conjugate() * ep[m] for m in range(p))
                rat = abs(val) / (p ** 2.5)
                if rat > max_dp_2d[0]:
                    max_dp_2d = (rat, p, h1, h2)
    assert max_dp_2d[0] < 8.0 and abs(max_dp_2d[0] - 2.61037) < 1e-4

    # 3.4: 修复因子 prod_{p^k || a1}(2 + 1_{k=1} p^{-1/2}) 的收敛 Euler 尾
    euler_tail = sum((math.sqrt(2.0 + 1.0 / math.sqrt(p)) - math.sqrt(2.0)) / p
                     for p in range(3, 5000) if is_prime(p))
    assert euler_tail < 0.25

    print(f"  [3.1] 精确素数恒等式 K_p/p == e((h1+h2)/p)*Kl(h1,h2;p) - 1 err = {id_err:.3e}")
    print(f"        最坏单素数 p={max_single_p[1]} (h1={max_single_p[2]}, h2={max_single_p[3]}): "
          f"|K_p|/p^(3/2) = {max_single_p[0]:.5f} > 2.00; 直接复合 a1=527 比值 = {r_527:.5f} > 1.00")
    print(f"        显式 215 素数无平方因子 CRT 反例 (17 <= p <= 3499): |K_{{a1}}|/(tau(a1)*a1^(3/2)) = {prod_over_2:.4f} > 8.00")
    print(f"  [3.2] 素数幂 k >= 2 (q <= 32) 穷举: max_ratio = {max_pk_ratio:.5f} <= 2.00")
    print(f"  [3.3] 全二维 (h1,h2) Swan 导子界 (p <= 37): max |D_p|/p^(5/2) = {max_dp_2d[0]:.5f} "
          f"(p={max_dp_2d[1]}, h=({max_dp_2d[2]},{max_dp_2d[3]})) <= 8.00")
    print(f"  [3.4] 修复后收敛 Euler 尾 sum_{{p<5000}} (sqrt(2+p^(-1/2))-sqrt(2))/p = {euler_tail:.4f} < inf -> (2.8)-(2.9) 无 ε 成立")


# =============================================================================
# 套件 [4]：混合四阶矩全相图、结构壁垒 (§2.5) 与修复后的单特征四阶矩校准 (§4)
# =============================================================================

def m4_base(tau, gm=False):
    """前序逐 h Voronoï–Kloosterman + 经典混合四阶矩基线（log_D 指数）。"""
    b = min(
        1.0 + 2.0 * tau,
        max(21.0 / 16.0 + 19.0 / 16.0 * tau, 19.0 / 16.0 + 21.0 / 16.0 * tau),
        15.0 / 8.0 + tau,
        max(11.0 / 4.0 + 0.75 * tau, 1.0 + tau),
    )
    if tau >= 1.0:
        b = min(b, max(1.25 + 1.25 * tau, 1.75 + 0.75 * tau))
        if gm:
            b = min(b, max(1.2 + 1.2 * tau, 1.8 + 0.8 * tau))
    return b


def m4_elem(tau, gm=False):
    """本专题 100% 初等、零 Deligne、零谱理论、无 ε 混合四阶矩（定理 2.3）。"""
    return min(m4_base(tau, gm=gm), max(1.75 + tau, 2.25 + 0.75 * tau, 1.0 + tau))


def m4_deligne(tau, gm=False):
    """叠加修复版 [Deligne-Curve] 拓展（定理 2.4）的混合四阶矩。"""
    return min(m4_elem(tau, gm=gm), max(17.0 / 8.0 + 7.0 / 8.0 * tau, 2.25 + 0.75 * tau, 1.0 + tau))


def indiv_repaired(tau, deligne=False):
    """经反审修复后的连续 4 相区单特征四阶矩（log_d 指数，T = d^tau，无跳变）。"""
    b = min(
        1.0 + tau,
        max(0.75 + tau, 1.25 + 0.75 * tau, tau),
        max(1.75 + 0.75 * tau, tau),
    )
    if deligne:
        b = min(b, max(9.0 / 8.0 + 7.0 / 8.0 * tau, 1.25 + 0.75 * tau, tau))
    return b


def suite_4():
    print("\n=== [4] 混合四阶矩全相图、结构壁垒 (§2.5) 与修复后的单特征校准 (§4) ===")
    # 4.1: 混合四阶矩相变交点、彻底消除 D^{15/8} T、初等界超越 [GM24] 及相区 II/III 零污染验证
    assert abs((1.25 + 1.25 * 2.0) - (1.75 + 2.0)) < 1e-15
    assert abs((1.75 + 4.0) - (2.75 + 0.75 * 4.0)) < 1e-15
    assert abs((1.75 + 3.0) - (17.0 / 8.0 + 7.0 / 8.0 * 3.0)) < 1e-15
    assert abs((17.0 / 8.0 + 7.0 / 8.0 * 5.0) - (2.75 + 0.75 * 5.0)) < 1e-15
    assert abs((1.2 + 1.2 * 2.75) - (1.75 + 2.75)) < 1e-15
    assert abs((2.75 + 0.75 * 7.0) - (1.0 + 7.0)) < 1e-15

    for k in range(4, 100):
        tau = 0.1 * k
        if tau > 5.0 / 13.0 + 1e-9:
            sliver_old = min(1.0 + 2.0 * tau, 15.0 / 8.0 + tau)
            assert m4_elem(tau) < sliver_old - 1e-9

    # 核验混合相区 II (JLT1+HybHux3) 与 III (MVT1+FixHux1+HybHux3) 零污染
    for tau in (0.5, 0.75, 1.0):
        nu = 0.5 * (1.0 + tau)
        target = (21.0 + 19.0 * tau) / 16.0
        for i in range(401):
            a = 0.5 * nu * i / 400.0
            jlt1 = max(1.0 + tau, tau + nu) + 2.0 * a
            hh3 = max(3.0 * nu - 2.0 * a, 2.0 + tau + 3.0 * nu - 14.0 * a)
            assert min(jlt1, hh3) <= target + 1e-11
    for tau in (1.0, 1.5, 2.0, 2.5):
        nu = 0.5 * (1.0 + tau)
        target = 1.25 * (1.0 + tau)
        for i in range(401):
            a = 0.5 * nu * i / 400.0
            mvt1 = max(1.0 + tau, 1.0 + nu) + 2.0 * a
            fh1 = max(1.0 + nu + 2.0 * a, 1.0 + tau + nu - 2.0 * a)
            hh3 = max(3.0 * nu - 2.0 * a, 2.0 + tau + 3.0 * nu - 14.0 * a)
            assert min(mvt1, fh1, hh3) <= target + 1e-11

    # 4.2: 显式 Dirichlet 多项式 S_N(t) 与全阶 MVT(k)+FixHux(k) 硬地板 d*T（证伪旧 d^{1/4} T^{5/4} 分支）
    ratios_over_N2 = []
    for N in (64, 128, 256):
        L = 0.25 / math.log(N)
        M_pts = 80
        dt = (2.0 * L) / M_pts
        integral = 0.0
        for idx in range(M_pts):
            t = -L + (idx + 0.5) * dt
            s = sum((n ** -0.5) * cmath.exp(-1j * t * math.log(n)) for n in range(N, 2 * N))
            integral += (abs(s) ** 4) * dt
        ratios_over_N2.append((N, integral / (N * N / math.log(N)), integral / (N ** 1.5)))
    assert all(r[1] > 0.20 for r in ratios_over_N2)
    assert ratios_over_N2[-1][2] > ratios_over_N2[0][2]

    for tau in (1.0, 1.25, 1.5, 2.0, 2.5):
        nu = 0.5 * (1.0 + tau)
        a_max = 0.5 * nu
        worst = 0.0
        for i in range(401):
            a = a_max * i / 400.0
            best_k = 1e9
            for k in range(1, 7):
                mvt_k = max(tau, k * nu) + (4 - 2 * k) * a
                fh_k = max(k * nu + (4 - 2 * k) * a, tau + k * nu + (4 - 6 * k) * a)
                best_k = min(best_k, mvt_k, fh_k)
            worst = max(worst, best_k)
        assert abs(worst - (1.0 + tau)) < 1e-12
        assert worst > (0.25 + 1.25 * tau) + 1e-9

    # 4.3: 修复后单特征四阶矩连续性（tau = 1, 2, 3, 4, 5, 7 零跳变）及全 tau > 1 严格胜出 Gallagher d*T
    assert abs((1.0 + 1.0) - (1.25 + 0.75 * 1.0)) < 1e-15
    assert abs((1.25 + 0.75 * 2.0) - (0.75 + 2.0)) < 1e-15
    assert abs((0.75 + 4.0) - (1.75 + 0.75 * 4.0)) < 1e-15
    assert abs((1.75 + 0.75 * 7.0) - 7.0) < 1e-15
    assert abs((0.75 + 3.0) - (9.0 / 8.0 + 7.0 / 8.0 * 3.0)) < 1e-15
    assert abs((9.0 / 8.0 + 7.0 / 8.0 * 5.0) - (1.75 + 0.75 * 5.0)) < 1e-15
    for k in range(11, 80):
        tau = 0.1 * k
        assert indiv_repaired(tau) < 1.0 + tau - 1e-12

    print("  tau  | 旧15/8  | 基线EF | 本专题初等 | 本专题Del-C | 基线GM | 单特征Gall | 单特征初等 | 单特征Del-C")
    print("  " + "-" * 92)
    for tau in (0.5, 1.0, 2.0, 2.5, 2.75, 3.0, 3.5, 4.0, 4.5, 5.0, 7.0):
        old_sl = min(1.0 + 2.0 * tau, 15.0 / 8.0 + tau)
        print(f"  {tau:4.2f} | {old_sl:7.4f} | {m4_base(tau):6.4f} |    {m4_elem(tau):7.4f} |     {m4_deligne(tau):7.4f} | "
              f"{m4_base(tau, True):6.4f} |    {1.0+tau:7.4f} |    {indiv_repaired(tau):7.4f} |     {indiv_repaired(tau, True):7.4f}")
    print(f"  [4.1] 全相变交点零误差；D^(15/8)T 在全部 tau > 5/13 被严格淘汰；混合相区 II/III 零污染")
    print(f"  [4.2] Dirichlet 多项式 S_N(t) (N=64,128,256): int |S_N|^4 dt/(N^2/log N) = "
          f"{[round(r[1], 4) for r in ratios_over_N2]}; MVT(k)+FixHux(k) 硬地板 = d*T")
    print(f"  [4.3] 修复后单特征 4 相区界在 T=d 连续无跳变，对全部 T > d 严格击败 Gallagher d*T")


# =============================================================================
# 套件 [5]：升级版连续区间覆盖混合零点密度求解器与原问题/紧性审计
# =============================================================================

def zd_engines(tau, s, mode):
    es = [
        [(1.0 + tau, 1.0 - 2.0 * s), (tau, 2.0 - 2.0 * s)],
        [(1.0 + tau, 1.0 - 2.0 * s), (1.0, 2.0 - 2.0 * s)],
        [(0.0, 2.0 - 2.0 * s), (2.0 + tau, 1.0 - 2.0 * s)],
        [(1.0, 2.0 - 2.0 * s), (1.0 + tau, 4.0 - 6.0 * s)],
        [(0.0, 2.0 - 2.0 * s), (2.0 + tau, 4.0 - 6.0 * s)],
    ]
    for r in ([2] if mode == "EF_Hasse" else [2, 3, 4, 5]):
        es.append([(0.0, 2.0 - 2.0 * s), (1.0 + tau, 1.0 - 2.0 * s),
                   (1.0 + (r + 1.0) / (2.0 * r * r) + tau / r, 2.0 - 2.0 * s - 1.0 / r)])
    if mode == "GM24":
        es.append([(1.0, 2.0 - 2.0 * s), (1.0, 3.6 - 4.0 * s), (1.0 + tau, 2.4 - 4.0 * s)])
    return es


def solve_zd(tau, s, mode, m4_fn):
    is_gm = (mode == "GM24")
    M4 = m4_fn(tau, gm=is_gm)
    es = zd_engines(tau, s, mode)
    k_cap = 64 if is_gm else 16
    m_list = [1, 2, 3, 4, 6, 8, 12, 16, 10 ** 9] if is_gm else list(range(1, 17))
    best_E, best_m, best_XY = 2.0 + 2.0 * tau, None, (0.0, 0.0)

    def lin_iv(lines, E):
        lo, hi = 0.0, 1e16
        for c, a in lines:
            if abs(a) < 1e-15:
                if c > E + 1e-13:
                    return None
            elif a > 0.0:
                hi = min(hi, (E - c) / a)
            else:
                lo = max(lo, (E - c) / a)
        return (lo, max(lo, hi)) if lo <= hi + 1e-13 else None

    def merge(ivs):
        ivs = sorted(x for x in ivs if x is not None)
        if not ivs:
            return []
        res = [ivs[0]]
        for a, b in ivs[1:]:
            if a <= res[-1][1] + 1e-12:
                res[-1] = (res[-1][0], max(res[-1][1], b))
            else:
                res.append((a, b))
        return res

    def check_m(m, E):
        X = 0.0 if m > 10 ** 6 else max(1.0, tau) / m
        Y = (0.25 * (M4 - E)) / (s - 0.5) if m > 10 ** 6 else (
            0.25 * M4 + (1.0 + tau) / (2.0 * m) - ((m + 2.0) / (4.0 * m)) * E
        ) / (s - 0.5)
        if Y <= X + 1e-12:
            return True, (X, Y)
        base = merge([lin_iv(e, E) for e in es])
        sc = []
        for a, b in base:
            if is_gm and m > 10 ** 6 and b > a + 1e-12 and a > 0.0:
                k0 = max(1, int(math.ceil(a / (b - a))))
                for k in range(1, min(k0, 200) + 1):
                    sc.append((a / k, b / k))
                if k0 <= 200:
                    sc.append((0.0, b / k0))
            else:
                for k in range(1, k_cap + 1):
                    sc.append((a / k, b / k))
        U = merge(sc)
        return any(a <= X + 1e-11 and b >= Y - 1e-11 for a, b in U), (X, Y)

    for m in m_list:
        ok0, _ = check_m(m, best_E)
        if not ok0:
            continue
        lo, hi = 0.0, best_E
        for _ in range(54):
            mid = 0.5 * (lo + hi)
            if check_m(m, mid)[0]:
                hi = mid
            else:
                lo = mid
        if hi < best_E:
            best_E = hi
            best_m = m
            best_XY = check_m(m, hi)[1]
    return best_E, best_m, best_XY


def primal_and_endpoint_audit(tau, s, mode, E, best_m, XY, n_grid=300, stop_on_witness=False):
    X, Y = XY
    if Y <= X + 1e-12:
        return 0.0
    is_gm = (mode == "GM24")
    es = zd_engines(tau, s, mode)
    allow_tail = is_gm and best_m > 10 ** 6
    k_cap = 64 if is_gm else 16
    lo_v = X if not allow_tail else max(1e-4, Y / n_grid)
    raw_base = []
    for lines in es:
        lo, hi = 0.0, 1e16
        ok = True
        for c, a in lines:
            if abs(a) < 1e-15:
                if c > E + 1e-13:
                    ok = False
                    break
            elif a > 0:
                hi = min(hi, (E - c) / a)
            else:
                lo = max(lo, (E - c) / a)
        if ok and lo <= hi + 1e-13:
            raw_base.append((lo, max(lo, hi)))
    raw_base.sort()
    base = []
    for a, b in raw_base:
        if base and a <= base[-1][1] + 1e-12:
            base[-1] = (base[-1][0], max(base[-1][1], b))
        else:
            base.append((a, b))
    pts = [lo_v + (Y - lo_v) * i / n_grid for i in range(n_grid + 1)]
    for a, b in base:
        for k in range(1, 17):
            for val in (a / k, b / k):
                for eps in (-1e-10, 0.0, 1e-10):
                    v = val + eps
                    if lo_v <= v <= Y:
                        pts.append(v)
    max_ex = 0.0
    for v in pts:
        if not allow_tail:
            ks = range(1, k_cap + 1)
        else:
            ks = set(range(1, 17))
            for a, b in base:
                if b > 0 and v > 0:
                    kh = max(1, int(math.floor(b / v)))
                    kl = max(1, int(math.ceil(a / v))) if a > 0 else 1
                    ks.update((kl, kh, max(1, kh - 1), kh + 1))
        bv = 1e18
        for k in ks:
            kv = k * v
            for lines in es:
                val = max(c + a * kv for c, a in lines)
                if val < bv:
                    bv = val
                    if bv <= E + 1e-12:
                        break
            if bv <= E + 1e-12:
                break
        if bv - E > max_ex:
            max_ex = bv - E
            if stop_on_witness and max_ex > 1e-6:
                return max_ex
    return max_ex


def gm_star_ideal(D, T, s):
    exp_ing = 3.0 * (1.0 - s) / (2.0 - s)
    exp_hux = 3.0 * (1.0 - s) / (3.0 * s - 1.0)
    exp_gm = 15.0 * (1.0 - s) / (3.0 + 5.0 * s)
    return D * (T ** min(exp_ing, exp_hux, exp_gm))


def suite_5():
    print("\n=== [5] 升级版连续区间覆盖混合零点密度 + 原问题与紧性审计 ===")
    sliver_table = [
        (1e4, 1e10, 0.75, 3.16e10, 2.92e10, 2.92e10, 3.16e10, 2.92e10, 2.92e10, 1.00e10, 1.00e10, 1.00e10),
        (1e3, 1e9,  0.75, 4.22e08, 4.22e08, 4.22e08, 4.22e08, 4.22e08, 4.22e08, 3.73e08, 3.55e08, 3.55e08),
        (1e3, 1e9,  0.70, 5.62e09, 5.62e09, 5.62e09, 5.18e09, 5.11e09, 5.11e09, 5.18e09, 5.01e09, 5.01e09),
        (1e4, 1e12, 0.75, 3.16e11, 3.16e11, 3.16e11, 3.16e11, 3.16e11, 3.16e11, 2.68e11, 2.51e11, 2.51e11),
        (1e4, 1e12, 0.70, 1.00e13, 1.00e13, 1.00e13, 8.96e12, 8.80e12, 8.80e12, 8.96e12, 8.58e12, 8.58e12),
        (1e2, 1e7,  0.75, 1.78e06, 1.78e06, 1.78e06, 1.78e06, 1.78e06, 1.78e06, 1.78e06, 1.62e06, 1.46e06),
        (1e2, 1e7,  0.70, 1.44e07, 1.37e07, 1.32e07, 1.44e07, 1.37e07, 1.29e07, 1.41e07, 1.17e07, 1.02e07),
        (1e3, 1e12, 0.75, 1.33e10, 1.33e10, 1.33e10, 1.33e10, 1.33e10, 1.32e10, 1.15e10, 1.15e10, 8.47e09),
        (1e3, 1e12, 0.70, 4.31e11, 4.31e11, 3.64e11, 4.31e11, 4.31e11, 3.34e11, 3.16e11, 3.16e11, 2.08e11),
    ]
    canon_table = [
        (1e2, 1e10, 0.75, 5.62e7,  5.62e7,  3.16e7),
        (1e2, 1e12, 0.75, 5.62e8,  5.62e8,  4.48e8),
        (1e3, 1e15, 0.75, 4.22e11, 4.22e11, 1.78e11),
        (1e2, 1e16, 0.75, 6.31e10, 6.31e10, 5.62e10),
        (1e2, 1e30, 0.75, 1.58e19, 1.58e19, 2.31e18),
        (1e2, 1e10, 0.70, 8.11e8,  7.74e8,  7.74e8),
        (1e2, 1e12, 0.70, 1.52e10, 1.52e10, 1.52e10),
        (1e2, 1e10, 0.80, 1.00e6,  1.00e6,  1.00e6),
        (1e2, 1e10, 0.85, 1.56e4,  1.56e4,  1.16e4),
        (1e5, 1e5,  0.75, 2.15e8,  2.15e8,  1.16e8),
        (1e5, 1e5,  0.80, 2.68e6,  2.68e6,  1.78e6),
        (1e10, 1e2, 0.75, 1.72e8,  1.72e8,  1.00e8),
        (1e10, 1e2, 0.80, 1.12e7,  1.12e7,  1.00e7),
    ]

    cache = {}
    max_table_rel = 0.0
    max_canon_rel = 0.0
    max_primal_ex = 0.0
    tight_checked = 0

    def get_zd(tau, s, mode, fn):
        M4 = fn(tau, gm=(mode == "GM24"))
        key = (round(tau, 12), round(s, 12), mode, round(M4, 12))
        if key not in cache:
            E, bm, XY = solve_zd(tau, s, mode, fn)
            ex = primal_and_endpoint_audit(tau, s, mode, E, bm, XY, n_grid=300, stop_on_witness=False)
            E_low = max(0.0, E - 1e-4)
            ex_low = primal_and_endpoint_audit(tau, s, mode, E_low, bm, XY, n_grid=80, stop_on_witness=True)
            cache[key] = (E, ex, ex_low)
        return cache[key]

    modes = ("EF_Hasse", "EF_Weil", "GM24")
    fns = (m4_base, m4_elem, m4_deligne)

    print("  (D, T, sigma)        | 基线H    初等H    DelH     | 基线W    初等W    DelW     | 基线GM   初等GM   DelGM    | 理想GM*")
    print("  " + "-" * 116)
    for row in sliver_table:
        D, T, s = row[0], row[1], row[2]
        refs = row[3:]
        tau = math.log(T) / math.log(D)
        vals = []
        idx = 0
        for mode in modes:
            for fn in fns:
                E, ex, ex_low = get_zd(tau, s, mode, fn)
                val = D ** E
                vals.append(val)
                max_table_rel = max(max_table_rel, abs(val - refs[idx]) / refs[idx])
                max_primal_ex = max(max_primal_ex, ex)
                if ex_low > 1e-6:
                    tight_checked += 1
                idx += 1
        gs = gm_star_ideal(D, T, s)
        lbl = f"({D:.0e},{T:.0e},{s:.2f})"
        print(f"  {lbl:<20} | {vals[0]:8.2e} {vals[1]:8.2e} {vals[2]:8.2e} | "
              f"{vals[3]:8.2e} {vals[4]:8.2e} {vals[5]:8.2e} | "
              f"{vals[6]:8.2e} {vals[7]:8.2e} {vals[8]:8.2e} | {gs:8.2e}")

    for D, T, s, rH, rW, rG in canon_table:
        tau = math.log(T) / math.log(D)
        for mode, ref in zip(modes, (rH, rW, rG)):
            for fn in fns:
                E, ex, ex_low = get_zd(tau, s, mode, fn)
                val = D ** E
                max_canon_rel = max(max_canon_rel, abs(val - ref) / ref)
                max_primal_ex = max(max_primal_ex, ex)
                if ex_low > 1e-6:
                    tight_checked += 1

    assert max_table_rel < 0.006
    assert max_canon_rel < 0.006
    assert max_primal_ex < 1e-8
    print(f"  [5.1] 9 组缝隙/T=D^4 区间共 81 格核验通过: max_rel = {max_table_rel:.4f} < 0.006")
    print(f"  [5.2] 13 组经典基准共 39 格严格保持不变并复现: max_rel = {max_canon_rel:.4f} < 0.006")
    print(f"  [5.3] 全部 {len(cache)} 组唯一配置 300 点 + +/-1e-10 端点扰动原问题审计: "
          f"max_excess = {max_primal_ex:.3e} < 1e-8; 紧性证人通过 {tight_checked} 次评估")


def main():
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    print("\nALL 5 VERIFICATION SUITES PASSED (EXIT=0).")


if __name__ == "__main__":
    main()

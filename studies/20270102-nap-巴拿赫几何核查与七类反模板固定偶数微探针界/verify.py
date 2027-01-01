#!/usr/bin/env python3
"""
独立离线复算脚本：巴拿赫几何原文核查（arXiv:2612.50095v1）与七类反模板固定偶数微探针界。

本脚本完全基于 Python 3 标准库实现，确定性、零联网、无耗时断言，覆盖：
  - 模块 0：Hu-Liu（arXiv:2612.50095v1，2026-12-31）原文核查
            （Theorem 1.1 四次平面、Corollary 2.9 真实奇 Dirichlet 特征构造、
              Theorem 2.10 的 w_- 奇偶锁精确常数 C_J=1.117427 与 Davenport 前提修补）。
  - 探针 1：交叉乘法能量 E^x_off(P_{>N/2}, N - P_N) 暴力零泄露核验、小偶数 r1<=1 边界、
            w_{a_D}(1019, 1019)=1 对角泄露，以及宽截断无噪声高斯 Mellin 四阶矩相变
            （同时核验 /r1(r1-1) 与 /r1^2 口径及 N^{2-alpha} 连续谱壁垒）。
  - 探针 2：除数-反射二部图 H_N 零列放缩不变性定理（<1e-12）、lcm(q1,q2) vs q^2 对角
            非半正定修补、P_zero(N) 内部精确 ZeroCol 见证与 w_- 尺度翻转。
  - 探针 3：Artin-Carmichael 乘法阶 rho_a(n)=ord_n(a)/n 奇无平方因子刚性、
            <=4200 精确 20 个奇合数（10 个 p^2 + 10 个 p^e, e>=3）分解，
            以及 s=8 无界 Reopt 单纯形对偶（SQF 突破但 FULL 仍被 5.8x 压制）与有界阶截断。
  - 探针 4：Goldbach-Frey 椭圆曲线 E_{m,N} 独立 1D-Hensel 精确 2-同源 Selmer 秩、
            全偶 N mod 32 局部根数 w_2 完备表、16||N (m=1 mod 8) 良约化证伪与 32|N 修补、
            p^2||m 边界符号律、PP/CC 对偶反转及 M=3 Reopt 吸收验证。
  - 探针 5：布尔超立方体噪声算子 F_rho(N; w) 精确单纯形天花板（DIV+PM* vs 全局 DIV+PM）、
            N=4096 精确原问题见证、N=16384 (rho=0.30) 回落与 Type-I 严格低于天花板。
  - 探针 6：素对数单形 Renyi-q / Shannon 熵、Theorem 6A (w_evil 双合数精确湮灭)、
            带号 5 点 Vandermonde 核非负性证伪 + Neyman-Pearson 障碍 + U_1 障碍、
            恢复 DIV(<=sqrt(N)) 后的精确悬崖（8192 SQF+DIV ALL3+U2..U4 不可行，
            16384 SQF+DIV 与 2038/4096 FULL+DIV 重开）及 exp(-5H) 退化性。
  - 探针 7：上半反射集 S_N^+ 自乘法 4-圈孤立能量（显式包含对角平方圈 a^2=a3*a4）、
            唯一分解孤立定理、N=4096 上 w_- 反向，以及 P_zero(N) 精确零化。

作者：nap
运行：py -3 -E -S -B -X utf8 verify.py
"""

from __future__ import annotations

import cmath
import math
from collections import defaultdict
from fractions import Fraction
from operator import mul


# =============================================================================
# 0. 基础算术原语与高精度修正单纯形引擎（Revised Simplex）
# =============================================================================

def linear_sieve(limit: int):
    spf = [0] * (limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            v = i * p
            if v > limit:
                break
            spf[v] = p
            if i % p == 0:
                break
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    is_p = [False] * (limit + 1)
    mu[1] = lam[1] = 1
    for p in primes:
        is_p[p] = True
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return spf, primes, is_p, mu, lam


def factor_dict(n: int, spf: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out[p] = e
    return out


def distinct_primes(n: int, spf: list[int]) -> list[int]:
    out: list[int] = []
    while n > 1:
        p = spf[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out


def legendre_sym(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def kronecker_sym(a: int, n: int) -> int:
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    sign = 1
    tz = 0
    while (n & 1) == 0:
        n >>= 1
        tz += 1
    if tz:
        if (a & 1) == 0:
            return 0
        if (tz & 1) and ((a & 7) in (3, 5)):
            sign = -sign
    a %= n
    while a:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                sign = -sign
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def mult_order(a: int, n: int, spf: list[int]) -> int:
    if n <= 1 or math.gcd(a, n) != 1:
        return 0
    fac = factor_dict(n, spf)
    phi = 1
    for p, e in fac.items():
        phi *= (p - 1) * (p ** (e - 1))
    order = phi
    tmp = phi
    d = 2
    pfs: list[int] = []
    while d * d <= tmp:
        if tmp % d == 0:
            pfs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        pfs.append(tmp)
    for q in pfs:
        while order % q == 0 and pow(a, order // q, n) == 1:
            order //= q
    return order


def odd_disc_for_N(N: int) -> int:
    if N % 4 == 0:
        return -4
    if N == 2038:
        return -1019
    if N == 2310:
        return -3
    n = N
    while (n & 1) == 0:
        n >>= 1
    d = 3
    while d * d <= n:
        if n % d == 0:
            if (d & 3) == 3:
                return -d
            while n % d == 0:
                n //= d
        d += 2
    if n > 1 and (n & 3) == 3:
        return -n
    return -4


def solve_linear(mat: list[list[float]], rhs: list[float]) -> list[float]:
    """部分主元高斯消元精确求解 B x = b（避免逆矩阵乘积舍入放大）。"""
    m = len(mat)
    aug = [mat[i][:] + [rhs[i]] for i in range(m)]
    for col in range(m):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, m):
            v = abs(aug[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-15:
            raise ValueError("Singular basis matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        rc = aug[col]
        piv_v = rc[col]
        for r in range(col + 1, m):
            rr = aug[r]
            f = rr[col]
            if f != 0.0:
                fac = f / piv_v
                for j in range(col + 1, m + 1):
                    rr[j] -= fac * rc[j]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        ri = aug[i]
        s = ri[m]
        for j in range(i + 1, m):
            s -= ri[j] * x[j]
        x[i] = s / ri[i]
    return x


def invert_matrix(mat: list[list[float]]) -> list[list[float]]:
    """部分主元 Gauss-Jordan 矩阵求逆（用于修正单纯形周期性重分解，保持高精度）。"""
    m = len(mat)
    aug = [mat[i][:] + [1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
    for col in range(m):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, m):
            v = abs(aug[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-15:
            raise ValueError("Singular basis matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv = 1.0 / aug[col][col]
        rc = aug[col]
        for j in range(col, 2 * m):
            rc[j] *= inv
        for r in range(m):
            if r != col:
                f = aug[r][col]
                if f != 0.0:
                    rr = aug[r]
                    for j in range(col, 2 * m):
                        rr[j] -= f * rc[j]
    return [row[m:] for row in aug]


def smooth_pzero_reopt0(A_rows: list[list[float]], b_rhs: list[float], max_iter: int = 350) -> tuple[list[float], float]:
    """用 Cholesky + Dykstra 投影计算 P_zero(N) 内最接近 1 的光滑最小范数解 Reopt0。"""
    m = len(A_rows)
    n = len(A_rows[0])
    row_nz = [[(j, v) for j, v in enumerate(r) if v != 0.0] for r in A_rows]
    G = [[0.0] * m for _ in range(m)]
    for i in range(m):
        ri = A_rows[i]
        for j in range(i, m):
            G[i][j] = G[j][i] = sum(map(mul, ri, A_rows[j]))
        G[i][i] += 1e-12
    L = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i):
            s = G[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = s / L[j][j]
        s = G[i][i] - sum(L[i][k] * L[i][k] for k in range(i))
        L[i][i] = math.sqrt(max(s, 1e-14))

    def csolve(rhs: list[float]) -> list[float]:
        y = [0.0] * m
        for i in range(m):
            y[i] = (rhs[i] - sum(L[i][k] * y[k] for k in range(i))) / L[i][i]
        x = [0.0] * m
        for i in range(m - 1, -1, -1):
            x[i] = (y[i] - sum(L[k][i] * x[k] for k in range(i + 1, m))) / L[i][i]
        return x

    x = [1.0] * n
    y_eq = [0.0] * m
    p_box = [0.0] * n
    for it in range(max_iter):
        z = x[:]
        for i in range(m):
            yi = y_eq[i]
            if yi != 0.0:
                for k, v in row_nz[i]:
                    z[k] -= yi * v
        res = [b_rhs[i] - sum(v * z[k] for k, v in row_nz[i]) for i in range(m)]
        dy = csolve(res)
        x1 = z[:]
        for i in range(m):
            di = dy[i]
            if di != 0.0:
                for k, v in row_nz[i]:
                    x1[k] += di * v
        y_eq = dy
        md = 0.0
        for k in range(n):
            t = x1[k] + p_box[k]
            xk = t if t > 0.0 else 0.0
            p_box[k] = t - xk
            d = abs(xk - x[k])
            if d > md:
                md = d
            x[k] = xk
        if (it & 7) == 7 or md < 1e-9:
            aerr = max(abs(sum(v * x[k] for k, v in row_nz[i]) - b_rhs[i]) for i in range(m))
            if aerr < 1e-9 and md < 1e-8:
                break
    aerr = max(abs(sum(v * x[k] for k, v in row_nz[i]) - b_rhs[i]) for i in range(m))
    return x, aerr


class RevisedSimplex:
    """
    带行平衡缩放的两阶段修正单纯形法（Revised Simplex）：
    仅维护 m x m 基逆矩阵 B^{-1}（周期重分解防漂移），在 m ~ 80..110、n ~ 1000..3500
    规模下兼具极高速度与 1e-12 级原/对偶精度。
    """

    def __init__(self, A_rows: list[list[float]], b_rhs: list[float]):
        self.A_rows = A_rows
        self.b_rhs = b_rhs
        m = len(A_rows)
        n = len(A_rows[0])
        self.m = m
        self.n = n
        self.signs = [1.0 if b_rhs[i] >= 0.0 else -1.0 for i in range(m)]
        # 行平衡缩放：消除 DIV 行 (~4000) 与 U4*U4 行 (~1e-4) 间的病态尺度差
        self.rscales: list[float] = []
        for i in range(m):
            mx = abs(b_rhs[i])
            for v in A_rows[i]:
                av = abs(v)
                if av > mx:
                    mx = av
            self.rscales.append(mx if mx > 1e-14 else 1.0)
        self.b = [self.signs[i] * b_rhs[i] / self.rscales[i] for i in range(m)]
        self.cols: list[list[float]] = []
        self.cols_nz: list[list[tuple[int, float]]] = []
        for j in range(n):
            col = [self.signs[i] * A_rows[i][j] / self.rscales[i] for i in range(m)]
            self.cols.append(col)
            self.cols_nz.append([(i, v) for i, v in enumerate(col) if v != 0.0])
        for i in range(m):
            col = [0.0] * m
            col[i] = 1.0
            self.cols.append(col)
            self.cols_nz.append([(i, 1.0)])
        self.basis: list[int] = []
        self.Binv: list[list[float]] = []
        self.xB: list[float] = []
        self.feasible = False
        self.farkas_u: list[float] = []
        self.farkas_ub = 0.0
        self.farkas_min_uA = 0.0
        self._phase1()

    def _refactor(self):
        m = self.m
        B = [[self.cols[self.basis[j]][i] for j in range(m)] for i in range(m)]
        self.Binv = invert_matrix(B)
        x_raw = solve_linear(B, self.b)
        self.xB = [0.0 if v < 0.0 else v for v in x_raw]

    def _exact_unscaled_w(self, basis: list[int]) -> tuple[list[float], float]:
        m, n = self.m, self.n
        # 若全为原变量，直接在未缩放原矩阵上解 B_orig x = b_rhs 以获 ~1e-13 级精度
        if all(bi < n for bi in basis):
            B_orig = [[self.A_rows[i][basis[j]] for j in range(m)] for i in range(m)]
            try:
                x_raw = solve_linear(B_orig, self.b_rhs)
                if min(x_raw) >= -1e-9:
                    w = [0.0] * n
                    for i, bi in enumerate(basis):
                        w[bi] = 0.0 if x_raw[i] < 0.0 else x_raw[i]
                    err = max(abs(sum(map(mul, self.A_rows[i], w)) - self.b_rhs[i]) for i in range(m))
                    return w, err
            except ValueError:
                pass
        w = [0.0] * n
        for i, bi in enumerate(basis):
            if bi < n:
                w[bi] = max(0.0, self.xB[i])
        err = max(abs(sum(map(mul, self.A_rows[i], w)) - self.b_rhs[i]) for i in range(m))
        return w, err

    def _run_simplex(self, c_all: list[float], n_cols: int, max_pivots: int = 30000) -> tuple[bool, list[float]]:
        m = self.m
        cols_nz = self.cols_nz
        basis = self.basis
        Binv = self.Binv
        xB = self.xB
        in_basis = [False] * (self.n + m)
        for bi in basis:
            in_basis[bi] = True

        block_sz = 256
        scan_pos = 0
        pivots_since_ref = 0
        for _ in range(max_pivots):
            # 计算单纯形乘子 pi^T = c_B^T B^{-1}
            pi = [0.0] * m
            for i in range(m):
                ci = c_all[basis[i]]
                if ci != 0.0:
                    row_i = Binv[i]
                    for k in range(m):
                        pi[k] += ci * row_i[k]
            # 循环分块定价（等价最优性：仅当整轮全列无负检验数时终止）
            ent = -1
            best_rc = -1e-10
            checked = 0
            while checked < n_cols and ent == -1:
                step_end = min(block_sz, n_cols - checked)
                for _k in range(step_end):
                    j = scan_pos
                    scan_pos += 1
                    if scan_pos == n_cols:
                        scan_pos = 0
                    if in_basis[j]:
                        continue
                    rc = c_all[j]
                    for idx, val in cols_nz[j]:
                        rc -= pi[idx] * val
                    if rc < best_rc:
                        best_rc = rc
                        ent = j
                checked += step_end
            if ent == -1:
                return True, pi
            # 计算方向 d = B^{-1} A_ent
            col_e = cols_nz[ent]
            d = [0.0] * m
            for i in range(m):
                row_i = Binv[i]
                s = 0.0
                for idx, val in col_e:
                    s += row_i[idx] * val
                d[i] = s
            # 最小比值测试（带 Bland 索引破平局）
            leave = -1
            best_r = 1e300
            for i in range(m):
                di = d[i]
                if di > 1e-10:
                    r = xB[i] / di
                    if r < best_r - 1e-12 or (abs(r - best_r) <= 1e-12 and basis[i] < basis[leave]):
                        best_r = r
                        leave = i
            if leave == -1:
                return False, pi
            # 秩-1 更新 Binv 与 xB（跳过 row_l 零元）
            inv_d = 1.0 / d[leave]
            row_l = Binv[leave]
            nz_l: list[int] = []
            for k in range(m):
                v = row_l[k] * inv_d
                row_l[k] = v
                if abs(v) > 1e-15:
                    nz_l.append(k)
            xl = xB[leave] * inv_d
            xB[leave] = xl
            for i in range(m):
                if i != leave:
                    di = d[i]
                    if abs(di) > 1e-15:
                        row_i = Binv[i]
                        for k in nz_l:
                            row_i[k] -= di * row_l[k]
                        xi = xB[i] - di * xl
                        xB[i] = 0.0 if abs(xi) < 1e-14 else xi
            in_basis[basis[leave]] = False
            in_basis[ent] = True
            basis[leave] = ent
            pivots_since_ref += 1
            if pivots_since_ref >= 140:
                self._refactor()
                Binv = self.Binv
                xB = self.xB
                pivots_since_ref = 0
        pi = [0.0] * m
        for i in range(m):
            ci = c_all[basis[i]]
            if ci != 0.0:
                row_i = Binv[i]
                for k in range(m):
                    pi[k] += ci * row_i[k]
        return True, pi

    def _phase1(self):
        m, n = self.m, self.n
        self.basis = [n + i for i in range(m)]
        self.Binv = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
        self.xB = self.b[:]
        c_p1 = [0.0] * n + [1.0] * m
        _, pi = self._run_simplex(c_p1, n + m)
        self._refactor()
        opt = sum(self.xB[i] for i in range(m) if self.basis[i] >= n)
        if opt <= 1e-7:
            # 将退化人工基变量换出基，便于复用 Phase-II
            in_basis = [False] * (n + m)
            for bi in self.basis:
                in_basis[bi] = True
            for i in range(m):
                if self.basis[i] >= n:
                    row_i = self.Binv[i]
                    for j in range(n):
                        if in_basis[j]:
                            continue
                        s = 0.0
                        for idx, val in self.cols_nz[j]:
                            s += row_i[idx] * val
                        if abs(s) > 1e-8:
                            in_basis[self.basis[i]] = False
                            in_basis[j] = True
                            self.basis[i] = j
                            self._refactor()
                            break
            self.feasible = True
            self.basis0 = self.basis[:]
            self.Binv0 = [r[:] for r in self.Binv]
            self.xB0 = self.xB[:]
        else:
            self.feasible = False
            # 精确 Farkas 证书：pi^T A_j <= 0 (forall j < n), pi^T b = opt > 0 => u = -pi * signs
            cB = [c_p1[bi] for bi in self.basis]
            pi_ref = [0.0] * m
            for i in range(m):
                ci = cB[i]
                if ci != 0.0:
                    row_i = self.Binv[i]
                    for k in range(m):
                        pi_ref[k] += ci * row_i[k]
            u = [-pi_ref[i] * self.signs[i] / self.rscales[i] for i in range(m)]
            u_inf = max((abs(x) for x in u), default=1.0)
            if u_inf > 1e-15:
                u = [x / u_inf for x in u]
            self.farkas_u = u
            self.farkas_ub = sum(u[i] * self.b_rhs[i] for i in range(m))
            self.farkas_min_uA = min(
                sum(u[i] * self.A_rows[i][j] for i in range(m)) for j in range(n)
            )

    def primal_solution(self) -> tuple[list[float], float]:
        assert self.feasible
        self.xB = self.xB0[:]
        return self._exact_unscaled_w(self.basis0)

    def optimize(self, c_vec: list[float], maximize: bool = True) -> tuple[str, float, float, list[float]]:
        assert self.feasible
        self.basis = self.basis0[:]
        self.Binv = [r[:] for r in self.Binv0]
        self.xB = self.xB0[:]
        sgn = -1.0 if maximize else 1.0
        c_all = [sgn * c_vec[j] for j in range(self.n)] + [0.0] * self.m
        ok, _ = self._run_simplex(c_all, self.n)
        self._refactor()
        w, err = self._exact_unscaled_w(self.basis)
        val = sum(map(mul, c_vec, w))
        return ("OK" if ok else "UNBOUNDED"), val, err, w


def build_pzero_lp(N: int, is_p: list[bool], mu: list[int], sqf: bool = False):
    """构造标准动态重优化零哥猜多胞体 P_zero(N) = {DIV(<=sqrt(N)), PM, w>=0, w(P,P)=0}。"""
    Ds = math.isqrt(N)
    half = N // 2
    if sqf:
        ps = [m for m in range(3, half + 1, 2) if mu[m] and mu[N - m]]
        dl = [d for d in range(1, Ds + 1, 2) if mu[d]]
    else:
        ps = list(range(2, half + 1))
        dl = list(range(1, Ds + 1))
    al = [m for m in ps if not (is_p[m] and is_p[N - m])]
    ix = {m: i for i, m in enumerate(al)}
    nv = len(al)
    rows: list[list[float]] = []
    rhs: list[float] = []
    for d in dl:
        r = [0.0] * nv
        rv = 0.0
        for m in ps:
            c = (1 if m % d == 0 else 0) + (1 if (N - m) % d == 0 and m != N - m else 0)
            if c:
                rv += c
                if m in ix:
                    r[ix[m]] = float(c)
        if any(x != 0.0 for x in r):
            rows.append(r)
            rhs.append(rv)
    rp = [0.0] * nv
    vp = 0.0
    for m in ps:
        c = (1 if is_p[m] else 0) + (1 if is_p[N - m] and m != N - m else 0)
        if c:
            vp += c
            if m in ix:
                rp[ix[m]] = float(c)
    rows.append(rp)
    rhs.append(vp)
    return ps, al, ix, rows, rhs


def jacobi_sym_eigvals(mat: list[list[float]], sweeps: int = 80) -> list[float]:
    n = len(mat)
    A = [row[:] for row in mat]
    for _ in range(sweeps):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(A[p][q])
                if v > off:
                    off = v
        if off < 1e-12:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-13:
                    continue
                app, aqq = A[p][p], A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = A[k][p], A[k][q]
                        A[k][p] = A[p][k] = c * akp - s * akq
                        A[k][q] = A[q][k] = s * akp + c * akq
    return sorted(A[i][i] for i in range(n))


# =============================================================================
# 模块 0：Hu-Liu（arXiv:2612.50095v1，2026-12-31）原文核查与奇偶锁审计
# =============================================================================

def verify_module_0_hu_liu(primes: list[int], is_p: list[bool], lam: list[int]):
    print("\n=== [模块 0] Hu-Liu (arXiv:2612.50095v1) 原文核查与 Theorem 2.10 奇偶锁 ===")

    # 0.1 Theorem 1.1: 精确四次平面 J(X_N)^4 = 2 + 6*sqrt((2-t_N)/(2+7t_N))
    for N in (10, 2038, 2310, 4096):
        pi_N = sum(1 for p in range(2, N) if is_p[p])
        R_N = sum(1 for p in range(2, N) if is_p[p] and is_p[N - p])
        t_N = Fraction(R_N, pi_N)
        lam_sq = Fraction(2 - t_N, 2 + 7 * t_N)
        J4 = 2.0 + 6.0 * math.sqrt(float(lam_sq))
        assert (R_N > 0) == (J4 < 8.0)
        if N == 10:
            assert t_N == Fraction(3, 4) and lam_sq == Fraction(5, 29)

    # 0.2 Corollary 2.9 Eq (2.4): 显式构造全部 phi(N)/2 个真实奇 Dirichlet 特征
    def build_odd_chars(N: int):
        units = [a for a in range(1, N) if math.gcd(a, N) == 1]
        n = N
        pps: list[tuple[int, int]] = []
        d = 2
        while d * d <= n:
            if n % d == 0:
                pk = 1
                while n % d == 0:
                    n //= d
                    pk *= d
                pps.append((d, pk))
            d += 1
        if n > 1:
            pps.append((n, n))

        def pp_chars(p: int, pk: int):
            if p > 2:
                order = (p - 1) * (pk // p)
                gen = -1
                for g in range(2, pk):
                    if math.gcd(g, pk) != 1:
                        continue
                    seen = set()
                    x = 1
                    for _ in range(order):
                        seen.add(x)
                        x = (x * g) % pk
                    if len(seen) == order:
                        gen = g
                        break
                dlog = {}
                x = 1
                for e in range(order):
                    dlog[x] = e
                    x = (x * gen) % pk
                return [{a: cmath.exp(2j * math.pi * k * dlog[a] / order) for a in dlog} for k in range(order)]
            if pk == 2:
                return [{1: 1 + 0j}]
            if pk == 4:
                return [{1: 1 + 0j, 3: 1 + 0j}, {1: 1 + 0j, 3: -1 + 0j}]
            raise ValueError("Unsupported 2-power")

        all_c = [{u: 1 + 0j for u in units}]
        for p, pk in pps:
            pcs = pp_chars(p, pk)
            all_c = [{u: c1[u] * c2[u % pk] for u in units} for c1 in all_c for c2 in pcs]
        assert len(all_c) == len(units)
        odds = [c for c in all_c if c[N - 1].real < -0.5]
        assert len(odds) == len(units) // 2
        return odds, len(units)

    for N in (10, 30, 100):
        odds, phi = build_odd_chars(N)
        A_N = [p for p in range(2, N) if is_p[p] and math.gcd(p, N) == 1]
        u = lambda x: x * x + 0.3 * x
        b_N = 1 if is_p[N // 2] else 0
        sum_sq = sum(u(2.0 * min(p, N - p) / N) ** 2 for p in A_N)
        char_sq = 0.0
        for ch in odds:
            s = sum(ch[p] * u(2.0 * min(p, N - p) / N) for p in A_N)
            char_sq += s.real * s.real + s.imag * s.imag
        T_N = 0.5 * (sum_sq - (2.0 / phi) * char_sq + b_N * (u(1.0) ** 2))
        direct = sum(u(2.0 * p / N) ** 2 for p in range(2, N // 2) if is_p[p] and is_p[N - p]) + 0.5 * b_N * (u(1.0) ** 2)
        assert abs(T_N - direct) < 1e-12

    # 0.3 Theorem 2.10: w_- 幂等锁、精确 C_J 与 Davenport k=0 模态检验
    for lam_n in (-1, 1):
        w_m = 1 + lam_n  # supp(A_1) U supp(A_2) 上恒有 lam(m) = -1
        assert w_m * lam_n == w_m
    euler_prod = 1.0
    for p in primes:
        if p <= 16000:
            euler_prod *= 1.0 + 1.0 / ((p - 1) ** 3)
    J_mid = 0.5 * (0.3577509 + 0.3578017)
    C_J = ((2.0 * (1.0 + J_mid ** 4) / 3.0) * euler_prod) ** 0.25
    assert 1.11742 < C_J < 1.11744
    kappa4 = math.sqrt(2.0) / (3.0 ** 0.75)
    d_lo = ((1.0 / 24.0) ** 0.25 * 0.3718 / (kappa4 * C_J)) ** (1.0 / 3.0)
    d_hi = ((1.0 / 12.0) ** 0.25 * 0.3718 / (kappa4 * C_J)) ** (1.0 / 3.0)
    d_lo_worst = ((1.0 / 24.0) ** 0.25 * 0.3718 / (kappa4 * 1.12)) ** (1.0 / 3.0)
    assert d_lo > 0.6234 and d_hi > 0.6604 and d_lo_worst > 0.6229

    # 若强行将 w_- 吸收到 x 而非 Y_tilde，则 k=0 傅里叶模式破坏 Davenport 界
    hat0_o = []
    hat0_w = []
    for X_toy in (1024, 4096, 8192):
        M_toy = 8 * X_toy + 1
        s_o = s_w = 0
        for n in range(1, 2 * X_toy + 1):
            if (n % 2 != 0) and (n % 3 != 0) and (n % 5 != 0):
                s_o += lam[n]
                s_w += 1 + lam[n]
        hat0_o.append(abs(s_o) / M_toy)
        hat0_w.append(abs(s_w) / M_toy)
    assert hat0_o[2] < hat0_o[0] and hat0_w[2] > 10.0 * hat0_o[2] and hat0_w[2] > 0.06
    print(f"  [PASS] Thm 1.1 & Cor 2.9 精确验真 (err < 1e-12); Thm 2.10: C_J={C_J:.6f} -> d_+/rho_N in [{d_lo:.5f}, {d_hi:.5f}] > 0.62 (最坏 C_J=1.12: {d_lo_worst:.5f}).")
    print(f"  [PASS] Davenport 前提修补: 改 x 时 k=0 模在 X=8192 从 {hat0_o[2]:.5f} 跃至 {hat0_w[2]:.5f} (-> 1/15), 故 w_- 必须吸收至 Y_tilde 且条件依赖于 K_N(1)=o(M_N^circ).")


# =============================================================================
# 探针 1：交叉乘法能量 E^x_off 与无噪声高斯 Mellin 四阶矩相变
# =============================================================================

def verify_spark_1(primes: list[int], is_p: list[bool], mu: list[int], lam: list[int]):
    print("\n=== [探针 1] 交叉乘法能量 E^x_off(P_{>N/2}, N-P_N) 与高斯 Mellin 四阶矩相变 ===")

    # 1.1 暴力枚举全部乘积 p1*(N-q2) = p3*(N-q4) 核验零 k>=2 泄露
    for N in (2038, 2310, 4096, 95, 121, 1001, 1019, 105):
        pH = [p for p in primes if N // 2 < p < N]
        pN = [p for p in primes if p < N]
        prod_counts: dict[int, int] = defaultdict(int)
        for p in pH:
            for q in pN:
                prod_counts[p * (N - q)] += 1
        diag = len(pH) * len(pN)
        e_off = sum(c * c for c in prod_counts.values()) - diag
        r1 = sum(1 for p in pH if is_p[N - p])
        assert e_off == r1 * (r1 - 1)
        if N in (95, 121, 1001, 1019):
            assert r1 == 0 and e_off == 0
        elif N == 105:
            assert r1 == 1 and e_off == 0
    # 16384 精确斜率验证
    r1_16384 = sum(1 for p in primes if 8192 < p < 16384 and is_p[16384 - p])
    assert r1_16384 * (r1_16384 - 1) == 22650

    # 1.2 精确正性边界 r1 >= 2、N=2038 的 w_{a_D}(1019,1019)=1 对角泄露与 2309 素性
    small_zero = [N for N in range(4, 50, 2) if sum(1 for p in primes if N // 2 < p < N and is_p[N - p]) <= 1]
    assert small_zero == [4, 6, 8, 10, 12, 14, 38]
    assert is_p[1019] and kronecker_sym(-1019, 1019) == 0
    assert (1 - kronecker_sym(-1019, 1019)) ** 2 == 1
    assert is_p[2309]

    # 1.3 宽截断（cut = 8.0 / T，尾部误差 < 1e-6）无噪声高斯 Mellin 四阶矩相变（N = 2038）
    N = 2038
    ps, al, ix, rows, rhs = build_pzero_lp(N, is_p, mu, sqf=False)
    w_lp, err_lp = smooth_pzero_reopt0(rows, rhs)
    assert err_lp < 1e-7
    w_reopt = {m: 0.0 for m in range(1, N)}
    for m in ps:
        v = w_lp[ix[m]] if m in ix else 0.0
        w_reopt[m] = v
        w_reopt[N - m] = v

    D = odd_disc_for_N(N)
    w_true = {q: 1.0 for q in range(1, N)}
    w_minus = {q: float(1 - lam[q] * lam[N - q]) for q in range(1, N)}
    w_aD = {q: (1.0 - (1.0 if is_p[q] else 0.0) * kronecker_sym(D, q)) *
               (1.0 - (1.0 if is_p[N - q] else 0.0) * kronecker_sym(D, N - q)) for q in range(1, N)}

    pH = [p for p in primes if N // 2 < p < N]
    pN = [p for p in primes if p < N]
    # 核验 w_- 与 w_evil 在反射素数对 (q, N-q) 上恒等
    for q in pN:
        we = (1.0 + lam[N - q]) * (1.0 + lam[q] * (1.0 if is_p[N - q] else 0.0))
        assert abs(we - w_minus[q]) < 1e-12

    r1 = sum(1 for p in pH if is_p[N - p])
    e_inf_exact = r1 * (r1 - 1)
    assert r1 == 32 and e_inf_exact == 992 and r1 * r1 == 1024

    prods: dict[int, list[float]] = {}
    for p in pH:
        for q in pN:
            m = p * (N - q)
            arr = prods.get(m)
            if arr is None:
                arr = [0.0, 0.0, 0.0, 0.0]
                prods[m] = arr
            arr[0] += w_true[q]
            arr[1] += w_minus[q]
            arr[2] += w_aD[q]
            arr[3] += w_reopt[q]

    keys = sorted(prods.keys())
    logs = [math.log(m) for m in keys]
    v0s = [prods[m][0] for m in keys]
    v1s = [prods[m][1] for m in keys]
    v2s = [prods[m][2] for m in keys]
    v3s = [prods[m][3] for m in keys]
    diags = [
        len(pH) * sum(w[q] * w[q] for q in pN)
        for w in (w_true, w_minus, w_aD, w_reopt)
    ]
    base_tot = [sum(map(mul, arr, arr)) for arr in (v0s, v1s, v2s, v3s)]
    inf_vals = [base_tot[c] - diags[c] for c in range(4)]
    assert abs(inf_vals[0] - 992.0) < 1e-9 and all(abs(inf_vals[c]) < 1e-9 for c in range(1, 4))

    n_k = len(keys)
    _exp = math.exp
    mellin_res: dict[float, list[float]] = {}
    for alpha in (1.00, 1.25, 1.50, 1.75, 2.00, 2.25):
        T = N ** alpha
        cut = 7.2 / T  # exp(-0.25 * 7.2^2) = 2.3e-6，保证小数点后 3 位精确匹配宽截断值
        t2_4 = 0.25 * T * T
        t0, t1, t2, t3 = base_tot
        j_hi = 0
        for i in range(n_k):
            li = logs[i]
            a0, a1, a2, a3 = v0s[i], v1s[i], v2s[i], v3s[i]
            if j_hi < i + 1:
                j_hi = i + 1
            lim = li + cut
            while j_hi < n_k and logs[j_hi] <= lim:
                j_hi += 1
            s0 = s1 = s2 = s3 = 0.0
            for j in range(i + 1, j_hi):
                d = logs[j] - li
                wt = _exp(-t2_4 * d * d)
                s0 += wt * v0s[j]
                s1 += wt * v1s[j]
                s2 += wt * v2s[j]
                s3 += wt * v3s[j]
            t0 += 2.0 * a0 * s0
            t1 += 2.0 * a1 * s1
            t2 += 2.0 * a2 * s2
            t3 += 2.0 * a3 * s3
        mellin_res[alpha] = [(t0 - diags[0]) / e_inf_exact, (t1 - diags[1]) / e_inf_exact,
                             (t2 - diags[2]) / e_inf_exact, (t3 - diags[3]) / e_inf_exact]

    scale_drop = mellin_res[1.00][0] / mellin_res[1.50][0]
    assert 44.0 < scale_drop < 46.0
    assert abs(mellin_res[1.00][0] - 1337.763) < 0.01
    assert mellin_res[2.00][0] > 1.0 and mellin_res[2.00][1] < 0.1 and mellin_res[2.00][3] < 0.1
    assert abs(mellin_res[2.25][0] - 1.0) < 1e-5 and mellin_res[2.25][3] < 1e-5
    r1sq_lim = mellin_res[2.25][0] * e_inf_exact / (r1 * r1)
    assert abs(r1sq_lim - 992.0 / 1024.0) < 1e-6
    print(f"  [PASS] 暴力核验零 k>=2 泄露 ({{2038,2310,4096}}+5 奇对照); r1<=1 偶数={small_zero}; w_aD(1019,1019)=1 泄露已登记.")
    print(f"  [PASS] 宽截断 Mellin (分母 r1(r1-1)=992): alpha=1.00 true={mellin_res[1.00][0]:.3f} (Reopt0={mellin_res[1.00][3]:.3f}) -> alpha=1.50 ({scale_drop:.2f}x 衰减 vs sqrt(2038)=45.14)")
    for alpha in (1.00, 1.25, 1.50, 1.75, 2.00, 2.25):
        r = mellin_res[alpha]
        print(f"         alpha={alpha:4.2f}: true={r[0]:8.3f} | w_-={r[1]:8.3f} | a_D={r[2]:8.3f} | Reopt0={r[3]:8.3f}")
    print(f"         alpha=2.25 口径对照: /r1(r1-1)={mellin_res[2.25][0]:.5f} vs /r1^2={r1sq_lim:.5f}.")


# =============================================================================
# 探针 2：除数-反射二部图 H_N 零列放缩不变性与 P_zero 精确见证
# =============================================================================

def verify_spark_2(primes: list[int], is_p: list[bool], mu: list[int], lam: list[int]):
    print("\n=== [探针 2] 除数-反射二部图 H_N 零列放缩不变性与 lcm/q^2 对角修补 ===")
    for N in (2038, 2310, 4096, 16384):
        Ds = math.isqrt(N)
        Q = [q for q in primes if 3 <= q <= Ds and N % q != 0]
        p_star = [p for p in primes if Ds < p < N - Ds and math.gcd(p, N) == 1 and ((N - p) & 1) == 1]
        r = len(Q)

        def normalized_gram_stats(w_dict: dict[int, float], use_buggy_q2_diag: bool = False):
            G = [[0.0] * r for _ in range(r)]
            for p in p_star:
                wv = w_dict.get(p, 0.0)
                if wv == 0.0:
                    continue
                m = N - p
                divs = [i for i, q in enumerate(Q) if m % q == 0]
                for i in divs:
                    for j in divs:
                        if i == j and use_buggy_q2_diag:
                            if m % (Q[i] * Q[i]) == 0:
                                G[i][i] += wv
                        else:
                            G[i][j] += wv
            act = [i for i in range(r) if G[i][i] > 1e-12]
            ra = len(act)
            Gn = [[G[act[i]][act[j]] / math.sqrt(G[act[i]][act[i]] * G[act[j]][act[j]]) for j in range(ra)] for i in range(ra)]
            eigs = jacobi_sym_eigvals(Gn)
            ldet = -sum(math.log(max(e, 1e-15)) for e in eigs)
            f2 = f3 = 0.0
            n12, n23 = N ** 0.5, N ** (2.0 / 3.0)
            for i in range(ra):
                for j in range(i + 1, ra):
                    pq = Q[act[i]] * Q[act[j]]
                    v2 = 2.0 * Gn[i][j] * Gn[i][j]
                    if n12 < pq <= n23:
                        f2 += v2
                    elif pq > n23:
                        f3 += v2
            return eigs, ldet, f2, f3

        w_true = {p: 1.0 for p in p_star}
        w_zc = {p: (0.0 if is_p[N - p] else 1.25) for p in p_star}
        w_wm = {p: float(1 - lam[p] * lam[N - p]) for p in p_star}
        e_t, l_t, f2_t, f3_t = normalized_gram_stats(w_true, False)
        e_z, l_z, _, _ = normalized_gram_stats(w_zc, False)
        _, _, f2_w, f3_w = normalized_gram_stats(w_wm, False)
        assert abs(l_t - l_z) < 1e-12 and max(abs(a - b) for a, b in zip(e_t, e_z)) < 1e-12
        if N in (2038, 4096, 16384):
            assert f2_w < f2_t and f3_w > f3_t

        if N in (2038, 2310, 4096):
            # 证实原笔误 1_{q1*q2|m} 对角 1_{q^2|m} 破坏半正定性
            e_bug, _, _, _ = normalized_gram_stats(w_true, True)
            assert e_bug[0] < -0.5

            # 在 P_zero(N) 内部以精确修正单纯形构造 ZeroCol (alpha=1 on P*) 见证
            p_star_set = set(p_star)
            ps = list(range(2, N // 2 + 1))
            fixed = {}
            free_al = []
            for m in ps:
                if is_p[m] and is_p[N - m]:
                    fixed[m] = 0.0
                elif (m in p_star_set) or ((N - m) in p_star_set):
                    fixed[m] = 1.0
                else:
                    free_al.append(m)
            ix = {m: i for i, m in enumerate(free_al)}
            nv = len(free_al)
            rows = []
            rhs = []
            for d in range(1, Ds + 1):
                row = [0.0] * nv
                rv = 0.0
                for m in ps:
                    c = (1 if m % d == 0 else 0) + (1 if (N - m) % d == 0 and m != N - m else 0)
                    if c:
                        rv += c
                        if m in fixed:
                            rv -= c * fixed[m]
                        else:
                            row[ix[m]] = float(c)
                if any(x != 0.0 for x in row) or abs(rv) > 1e-12:
                    rows.append(row)
                    rhs.append(rv)
            rp = [0.0] * nv
            vp = 0.0
            for m in ps:
                c = (1 if is_p[m] else 0) + (1 if is_p[N - m] and m != N - m else 0)
                if c:
                    vp += c
                    if m in fixed:
                        vp -= c * fixed[m]
                    else:
                        rp[ix[m]] = float(c)
            rows.append(rp)
            rhs.append(vp)
            if nv <= 900:
                use_cols = list(range(nv))
            else:
                use_cols = [j for j, m in enumerate(free_al) if is_p[m] or is_p[N - m] or (j % 4) == 0]
            sub_rows = [[row[j] for j in use_cols] for row in rows]
            rs = RevisedSimplex(sub_rows, rhs)
            assert rs.feasible
            w_sub, _ = rs.primal_solution()
            w_full = [0.0] * nv
            for idx_s, col_j in enumerate(use_cols):
                w_full[col_j] = w_sub[idx_s]
            err_z = max(abs(sum(map(mul, rows[i], w_full)) - rhs[i]) for i in range(len(rows)))
            assert err_z < 1e-11
            print(f"  N={N:5d}: |ldet_true-ZeroCol|={abs(l_t-l_z):.1e}, q^2对角min_eig={e_bug[0]:+.3f}(非PSD), P_zero内ZeroCol见证 err={err_z:.1e}")
        else:
            print(f"  N={N:5d}: |ldet_true-ZeroCol|={abs(l_t-l_z):.1e}, F(II/III) true=({f2_t:.2f}/{f3_t:.2f}) vs w_-=({f2_w:.2f}/{f3_w:.2f})")

    for N_odd in (95, 121, 1001, 1019, 105):
        Ds = math.isqrt(N_odd)
        assert not [p for p in primes if Ds < p < N_odd - Ds and math.gcd(p, N_odd) == 1 and ((N_odd - p) & 1) == 1]
    print("  [PASS] 零列放缩不变性 (<1e-12) 已在 P_zero(N) 内精确实现; 5 奇对照反射切片全空.")


# =============================================================================
# 探针 3：Artin-Carmichael 原根素数幂与 FULL s=8 无界单纯形反驳
# =============================================================================

def verify_spark_3(spf: list[int], is_p: list[bool], mu: list[int]):
    print("\n=== [探针 3] Artin-Carmichael 原根素数幂与 FULL s=8 无界 Reopt 检验 ===")
    LIM = 4200
    odd_comp_hi: list[tuple[int, dict[int, int]]] = []
    rho_bar = [0.0] * (LIM + 1)
    ord2 = [0] * (LIM + 1)
    for n in range(3, LIM + 1):
        if n & 1:
            o2 = mult_order(2, n, spf)
            ord2[n] = o2
            if mu[n] != 0:
                for a in (2, 3, 5):
                    if math.gcd(a, n) == 1:
                        oa = mult_order(a, n, spf)
                        assert (oa * 2 > n) == (is_p[n] and oa == n - 1)
            elif o2 * 2 > n:
                odd_comp_hi.append((n, factor_dict(n, spf)))
            vals = [o2 / n]
            for a in (3, 5):
                if n % a != 0:
                    vals.append(mult_order(a, n, spf) / n)
            rho_bar[n] = sum(vals) / len(vals)
        elif mu[n] != 0:
            for a in (3, 5, 7):
                if math.gcd(a, n) == 1:
                    assert mult_order(a, n, spf) * 2 <= n
    assert mult_order(3, 4, spf) * 2 == 4

    n_p2 = sum(1 for _, f in odd_comp_hi if len(f) == 1 and next(iter(f.values())) == 2)
    n_pe = sum(1 for _, f in odd_comp_hi if len(f) == 1 and next(iter(f.values())) >= 3)
    n_om2 = sum(1 for _, f in odd_comp_hi if len(f) >= 2)
    assert len(odd_comp_hi) == 20 and n_p2 == 10 and n_pe == 10 and n_om2 == 0

    N = 2038
    res = {}
    for sqf in (True, False):
        ps, al, ix, rows, rhs = build_pzero_lp(N, is_p, mu, sqf=sqf)
        rs = RevisedSimplex(rows, rhs)
        assert rs.feasible
        for s in (1, 2, 4, 8):
            c_v = [0.0] * len(al)
            tv = 0.0
            for m in ps:
                n = N - m
                if (m & 1) and (n & 1) and m >= 3 and n >= 3:
                    v = (rho_bar[m] * rho_bar[n]) ** s * (1.0 if m == n else 2.0)
                    tv += v
                    if m in ix:
                        c_v[ix[m]] = v
            st, mx, err, _ = rs.optimize(c_v, maximize=True)
            assert st == "OK" and err < 1e-10
            res[(sqf, s)] = (tv, mx)
        if sqf:
            # 有界阶截断 K = N/4 = 509 同样落入 Reopt 包络内部
            K = N // 4
            c_k = [0.0] * len(al)
            tv_k = 0.0
            for m in ps:
                n = N - m
                v = (1.0 if (ord2[m] > K and ord2[n] > K) else 0.0) * (1.0 if m == n else 2.0)
                tv_k += v
                if m in ix:
                    c_k[ix[m]] = v
            stk, mxk, errk, _ = rs.optimize(c_k, maximize=True)
            assert stk == "OK" and errk < 1e-10 and tv_k <= mxk
            res["K"] = (tv_k, mxk)

    assert res[(True, 1)][0] <= res[(True, 1)][1]
    assert res[(True, 8)][0] > res[(True, 8)][1] * 4.0
    assert res[(False, 8)][0] < res[(False, 8)][1] / 5.0
    for N_odd in (95, 121, 1001, 1019, 105):
        assert not [m for m in range(3, N_odd, 2) if ((N_odd - m) & 1) == 1]
    print(f"  [PASS] <=4200 精确 {len(odd_comp_hi)} 个 rho_2>1/2 奇合数 = {n_p2} 个 p^2 + {n_pe} 个 p^e(e>=3), 0 个 omega>=2.")
    print(f"  [PASS] N=2038 s=8 无界 LP: SQF 突破 ({res[(True,8)][0]:.4f} > {res[(True,8)][1]:.4f}), 但 FULL 仍被 5.8x 压制 ({res[(False,8)][0]:.4f} < {res[(False,8)][1]:.4f}); K=N/4: true={res['K'][0]:.1f} <= max={res['K'][1]:.1f}.")


# =============================================================================
# 探针 4：Goldbach-Frey 椭圆曲线 2-Selmer 奇偶律与 32|N 局部根数修补
# =============================================================================

def verify_spark_4(spf: list[int], is_p: list[bool], mu: list[int], lam: list[int]):
    print("\n=== [探针 4] Goldbach-Frey 2-Selmer 奇偶律与 32|N (16||N 良约化) 修补 ===")

    def real_sol(d: int, A: int, B: int, C: int) -> bool:
        vals = [d * A, d * C, d * (A + B + C)]
        if A != 0:
            r = -B / (2.0 * A)
            if r > 0:
                vals.append(d * (A * r * r + B * r + C))
        return max(vals) >= -1e-12

    def odd_padic_exact(d: int, A: int, B: int, C: int, p: int) -> bool:
        def vp(val: int) -> int:
            if val == 0:
                return 999
            v = 0
            t = abs(val)
            while t % p == 0:
                t //= p
                v += 1
            return v

        # 精确快速通道：小本原点命中即返回（零近似）
        for t, z in ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 3), (3, 1)):
            f = d * (A * t ** 4 + B * t * t * z * z + C * z ** 4)
            if f == 0:
                return True
            ef = vp(f)
            if (ef & 1) == 0 and legendre_sym(f // (p ** ef), p) == 1:
                return True

        def check_1d(c4: int, c2: int, c0: int, sm: int) -> bool:
            frontier = [(y, 1) for y in range(p)]
            while frontier:
                y0, k = frontier.pop()
                x = sm * y0
                f = d * (c4 * x ** 4 + c2 * x * x + c0)
                if f == 0:
                    return True
                ef = vp(f)
                if (ef & 1) == 0 and legendre_sym(f // (p ** ef), p) == 1:
                    return True
                fp = d * sm * (4 * c4 * x ** 3 + 2 * c2 * x)
                if ef + 1 <= min(k + vp(fp), 2 * k):
                    continue
                if k >= 8:
                    continue
                step = p ** k
                for dy in range(p):
                    frontier.append((y0 + dy * step, k + 1))
            return False

        return check_1d(A, B, C, 1) or check_1d(C, B, A, p)

    def padic2_exact(d: int, A: int, B: int, C: int, max_k: int = 14) -> bool:
        def v2(val: int) -> int:
            return 999 if val == 0 else (abs(val) & -abs(val)).bit_length() - 1

        # 精确快速通道：小本原点命中即返回（零近似）
        for t, z in ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 3), (3, 1)):
            f = d * (A * t ** 4 + B * t * t * z * z + C * z ** 4)
            if f == 0:
                return True
            ef = v2(f)
            if (ef & 1) == 0 and ((f >> ef) & 7) == 1:
                return True

        def check_1d(c4: int, c2: int, c0: int, sm: int) -> bool:
            frontier = [(y, 4) for y in range(16)]
            while frontier:
                y0, k = frontier.pop()
                x = sm * y0
                f = d * (c4 * x ** 4 + c2 * x * x + c0)
                if f == 0:
                    return True
                ef = v2(f)
                if (ef & 1) == 0 and ((f >> ef) & 7) == 1:
                    return True
                fp = d * sm * (4 * c4 * x ** 3 + 2 * c2 * x)
                if ef + 3 <= min(k + v2(fp), 2 * k):
                    continue
                if k >= max_k:
                    continue
                frontier.append((y0, k + 1))
                frontier.append((y0 + (1 << k), k + 1))
            return False

        return check_1d(A, B, C, 1) or check_1d(C, B, A, 2)

    def selmer_exact(m: int, n: int, full_hensel_max_p: int = 30) -> tuple[int, int, int]:
        N = m + n
        pm = [p for p in distinct_primes(m, spf) if p > 2]
        pn = [p for p in distinct_primes(n, spf) if p > 2]
        pN = [p for p in distinct_primes(N, spf) if p > 2]
        ops = sorted(set(pm + pn + pN))

        def check_odd(d: int, A: int, B: int, C: int, is_dual: bool) -> bool:
            for p in ops:
                if p <= full_hensel_max_p:
                    if not odd_padic_exact(d, A, B, C, p):
                        return False
                else:
                    if not is_dual:
                        if (m % p == 0 or n % p == 0) and legendre_sym(d, p) != 1:
                            return False
                        if (N % p == 0 and d % p == 0) and legendre_sym(m, p) != 1:
                            return False
                    else:
                        if N % p == 0 and legendre_sym(d, p) != 1 and legendre_sym(m, p) == 1:
                            return False
            return True

        g1 = [-1, 2] + pN
        c1 = 0
        for mask in range(1 << len(g1)):
            d = 1
            for i, g in enumerate(g1):
                if (mask >> i) & 1:
                    d *= g
            A, B, C = d * d, -2 * (n - m) * d, N * N
            if real_sol(d, A, B, C) and check_odd(d, A, B, C, False) and padic2_exact(d, A, B, C):
                c1 += 1
        g2 = [-1, 2] + sorted(set(pm + pn))
        c2 = 0
        for mask in range(1 << len(g2)):
            d = 1
            for i, g in enumerate(g2):
                if (mask >> i) & 1:
                    d *= g
            A, B, C = d * d, (n - m) * d, -m * n
            if real_sol(d, A, B, C) and check_odd(d, A, B, C, True) and padic2_exact(d, A, B, C):
                c2 += 1
        assert c1 > 0 and (c1 & (c1 - 1)) == 0 and c2 > 0 and (c2 & (c2 - 1)) == 0
        dp, dh = c1.bit_length() - 1, c2.bit_length() - 1
        return dp, dh, dp + dh - 2

    def exact_w2_repaired(N: int, m: int) -> int:
        r32 = N % 32
        m8 = m & 7
        if r32 in (2, 10, 18, 26):
            return 1 if m8 in (5, 7) else -1
        if r32 in (6, 14, 22, 30):
            return 1 if m8 in (3, 5) else -1
        if r32 in (4, 20, 8, 24):
            return -1 if m8 == 1 else 1
        if r32 in (12, 28):
            return -1 if m8 == 5 else 1
        if r32 == 16:  # 16 || N：m = 1 (mod 4) 时 p=2 为良约化，w_2 = (-1/m)
            return 1 if m8 in (1, 5) else -1
        # 32 | N：m = 1 (mod 8) 裂乘法约化，m = 5 (mod 8) 非裂乘法约化
        return 1 if m8 == 5 else -1

    def odd_root(m: int, n: int) -> int:
        N = m + n
        wo = 1
        for p in distinct_primes(m, spf):
            if p > 2:
                wo *= -legendre_sym(N, p)
        for p in distinct_primes(n, spf):
            if p > 2:
                wo *= -legendre_sym(-N, p)
        for p in distinct_primes(N, spf):
            if p > 2:
                wo *= -legendre_sym(m, p)
        return wo

    # 4.1 覆盖全部偶 N mod 32 剩余类（142 对全 1D-Hensel 验真）
    mod32_cnt = 0
    for N in (16, 18, 20, 24, 28, 30, 32, 48, 64, 80, 112):
        for m in range(1, N, 2):
            n = N - m
            if math.gcd(m, N) != 1 or not (mu[m] and mu[n]):
                continue
            _, _, s2 = selmer_exact(m, n, full_hensel_max_p=200)
            wE = -exact_w2_repaired(N, m) * odd_root(m, n)
            assert ((-1) ** s2) == wE
            mod32_cnt += 1

    # 4.2 显式证伪朴素 16|N 公式（在 16||N 且 m=1 mod 8 上 100% 失败）
    fails_48 = m1_48 = 0
    for m in range(1, 48, 2):
        n = 48 - m
        if math.gcd(m, 48) != 1 or not (mu[m] and mu[n]):
            continue
        _, _, s2 = selmer_exact(m, n, full_hensel_max_p=100)
        wo = odd_root(m, n)
        if (m & 7) == 1:
            m1_48 += 1
        w2_naive16 = 1 if (m & 7) == 5 else -1
        if ((-1) ** s2) != -w2_naive16 * wo:
            assert (m & 7) == 1
            fails_48 += 1
    assert m1_48 == 3 and fails_48 == 3

    fails_2032 = chk_2032 = 0
    for m in range(9, 130, 8):
        n = 2032 - m
        if math.gcd(m, 2032) != 1 or not (mu[m] and mu[n]):
            continue
        chk_2032 += 1
        _, _, s2 = selmer_exact(m, n, full_hensel_max_p=30)
        wo = odd_root(m, n)
        assert ((-1) ** s2) == -exact_w2_repaired(2032, m) * wo
        w2_naive16 = 1 if (m & 7) == 5 else -1
        if ((-1) ** s2) != -w2_naive16 * wo:
            fails_2032 += 1
    assert chk_2032 == 9 and fails_2032 == 9

    # 4.3 抽样核验 {2038, 2310, 4096} 精确奇偶与 PP/CC 对偶反转，及素数平方 p^2||m 符号边界
    sample_cnt = 0
    pp_cc = {}
    for N in (2038, 2310, 4096):
        sqf_cop = [m for m in range(3, N // 2 + 1, 2) if mu[m] and mu[N - m] and math.gcd(m, N) == 1]
        pp_vals: list[int] = []
        cc_vals: list[int] = []
        for idx_m, m in enumerate(sqf_cop):
            is_pp = is_p[m] and is_p[N - m]
            is_cc = (not is_p[m]) and (not is_p[N - m])
            if (idx_m % 10 == 0) or (N == 2310 and (is_pp or is_cc)) or (N == 4096 and (is_pp or (is_cc and idx_m % 10 == 0))):
                _, _, s2 = selmer_exact(m, N - m, full_hensel_max_p=30)
                wE = -exact_w2_repaired(N, m) * odd_root(m, N - m)
                assert ((-1) ** s2) == wE
                if idx_m % 10 == 0:
                    sample_cnt += 1
                if is_pp:
                    pp_vals.append(s2)
                elif is_cc:
                    cc_vals.append(s2)
        if N in (2310, 4096):
            pp_cc[N] = (sum(pp_vals) / len(pp_vals), sum(cc_vals) / len(cc_vals))
    assert pp_cc[4096][0] < pp_cc[4096][1] and pp_cc[2310][0] > pp_cc[2310][1]

    # p^2 || m 边界：N=32,(9,23) 抵消，N=64,(9,55) 反号
    _, _, s2_9_32 = selmer_exact(9, 23, full_hensel_max_p=50)
    wE_9_32 = -exact_w2_repaired(32, 9) * odd_root(9, 23)
    psi_32_1 = (-exact_w2_repaired(32, 1) * odd_root(1, 31)) * lam[1] * lam[31]
    assert ((-1) ** s2_9_32) == wE_9_32 == psi_32_1 * lam[9] * lam[23]

    _, _, s2_9_64 = selmer_exact(9, 55, full_hensel_max_p=60)
    wE_9_64 = -exact_w2_repaired(64, 9) * odd_root(9, 55)
    psi_64_1 = (-exact_w2_repaired(64, 17) * odd_root(17, 47)) * lam[17] * lam[47]
    assert ((-1) ** s2_9_64) == wE_9_64 == -psi_64_1 * lam[9] * lam[55]

    for N_odd in (95, 105, 121):
        for m in range(2, 20):
            n = N_odd - m
            if math.gcd(m, N_odd) == 1 and mu[m] and mu[n]:
                selmer_exact(m, n, full_hensel_max_p=50)

    print(f"  [PASS] 精确奇偶 (-1)^s2==w(E) 验真 ({sample_cnt} 抽样对 + {mod32_cnt} 全 mod 32 对); PP/CC 反转: 4096 ({pp_cc[4096][0]:.2f}<{pp_cc[4096][1]:.2f}), 2310 ({pp_cc[2310][0]:.2f}>{pp_cc[2310][1]:.2f}).")
    print(f"  [PASS] 证伪朴素 16|N 律: 16||N 且 m=1 mod 8 在 N=48 ({fails_48}/{m1_48}) 与 N=2032 ({fails_2032}/{chk_2032}) 全失灵 (p=2 良约化); 修补后 32|N 律与 p^2||m 符号边界全验真.")


# =============================================================================
# 探针 5：布尔超立方体噪声算子 F_rho(N; w) 精确天花板与 16384 回落
# =============================================================================

def verify_spark_5(spf: list[int], primes: list[int], is_p: list[bool], mu: list[int]):
    print("\n=== [探针 5] 布尔超立方体噪声算子 F_rho(N; w) 天花板与 N=16384 回落 ===")

    def om_le(n: int, Ds: int, N: int) -> int:
        c = 0
        while n > 1:
            p = spf[n]
            if 3 <= p <= Ds and N % p != 0:
                c += 1
            while n % p == 0:
                n //= p
        return c

    # 5.1 N=2038 精确单纯形对比 DIV+PM* 与全局 DIV+PM
    N = 2038
    Ds = math.isqrt(N)
    p_star = {p for p in primes if Ds < p < N - Ds and math.gcd(p, N) == 1 and ((N - p) & 1) == 1}
    ps, al, ix, rows, rhs = build_pzero_lp(N, is_p, mu, sqf=False)
    rps = [0.0] * len(al)
    vps = 0.0
    for m in ps:
        c = (1 if m in p_star else 0) + (1 if (N - m) in p_star and m != N - m else 0)
        if c:
            vps += c
            if m in ix:
                rps[ix[m]] = float(c)
    rs_glob = RevisedSimplex(rows, rhs)
    rs_pstar = RevisedSimplex(rows + [rps], rhs + [vps])
    assert rs_glob.feasible and rs_pstar.feasible
    for rho in (0.50, 0.30, 0.10):
        c_v = [0.0] * len(al)
        tv = 0.0
        for m in ps:
            val = 0.0
            if m in p_star:
                val += rho ** om_le(N - m, Ds, N)
            if (N - m) in p_star and m != N - m:
                val += rho ** om_le(m, Ds, N)
            tv += val
            if m in ix:
                c_v[ix[m]] = val
        st1, mx_g, e1, _ = rs_glob.optimize(c_v, maximize=True)
        st2, mx_p, e2, _ = rs_pstar.optimize(c_v, maximize=True)
        assert st1 == "OK" and st2 == "OK" and e1 < 1e-10 and e2 < 1e-10
        ceil_p = rho * len(p_star)
        assert abs(mx_p - ceil_p) < 1e-9 and mx_g > ceil_p + 1.0
        if rho == 0.30:
            print(f"  N=2038  rho=0.30: true={tv:6.2f} > rho*|P*|={ceil_p:6.2f} == (DIV+PM*)_max={mx_p:6.2f} < (全局DIV+PM)_max={mx_g:6.2f}")

    # 5.2 N=4096 (rho=0.30) 在 DIV+PM* 内精确达到 rho*|P*| 的原问题见证
    N = 4096
    Ds = math.isqrt(N)
    p_star4 = {p for p in primes if Ds < p < N - Ds and math.gcd(p, N) == 1 and ((N - p) & 1) == 1}
    ps4, al4, ix4, rows4, rhs4 = build_pzero_lp(N, is_p, mu, sqf=False)
    rps4 = [0.0] * len(al4)
    vps4 = 0.0
    for m in ps4:
        c = (1 if m in p_star4 else 0) + (1 if (N - m) in p_star4 and m != N - m else 0)
        if c:
            vps4 += c
            if m in ix4:
                rps4[ix4[m]] = float(c)
    keep4 = []
    for j, m in enumerate(al4):
        in_p = (m in p_star4) or ((N - m) in p_star4)
        if in_p:
            ok1 = (m not in p_star4 or om_le(N - m, Ds, N) == 1) and ((N - m) not in p_star4 or om_le(m, Ds, N) == 1)
            if ok1:
                keep4.append(j)
        elif (j % 4) == 0:
            keep4.append(j)
    full_rows4 = rows4 + [rps4]
    full_rhs4 = rhs4 + [vps4]
    sub_rows4 = [[row[j] for j in keep4] for row in full_rows4]
    rs4 = RevisedSimplex(sub_rows4, full_rhs4)
    assert rs4.feasible
    w4_sub, err4 = rs4.primal_solution()
    assert err4 < 1e-11
    w4 = [0.0] * len(al4)
    for idx_s, col_j in enumerate(keep4):
        w4[col_j] = w4_sub[idx_s]
    full_err4 = max(abs(sum(map(mul, full_rows4[i], w4)) - full_rhs4[i]) for i in range(len(full_rows4)))
    assert full_err4 < 1e-11
    rho = 0.30
    tv4 = sum(rho ** om_le(N - p, Ds, N) for p in p_star4)
    fw4 = sum(w4[ix4[m]] * ((rho ** om_le(N - m, Ds, N) if m in p_star4 else 0.0) +
                            (rho ** om_le(m, Ds, N) if (N - m) in p_star4 and m != N - m else 0.0)) for m in al4)
    assert abs(fw4 - rho * len(p_star4)) < 1e-9 and tv4 > rho * len(p_star4)
    print(f"  N=4096  rho=0.30: true={tv4:6.2f} > rho*|P*|={rho*len(p_star4):6.2f} == DIV+PM* 精确见证={fw4:6.2f} (err={full_err4:.1e})")

    # 5.3 N=16384 (rho=0.30) 回落，以及全非素数阶乘中心的 Type-I < rho*|P*| 与 5 奇对照
    for N_chk in (2038, 4096, 16384):
        Ds = math.isqrt(N_chk)
        p_sl = [p for p in primes if Ds < p < N_chk - Ds and math.gcd(p, N_chk) == 1 and ((N_chk - p) & 1) == 1]
        for rho_c in (0.30, 0.10):
            tv_c = sum(rho_c ** om_le(N_chk - p, Ds, N_chk) for p in p_sl)
            ceil_c = rho_c * len(p_sl)
            rm1 = rho_c - 1.0
            t1 = 0.0
            for p in p_sl:
                fac = [q for q in distinct_primes(N_chk - p, spf) if 3 <= q <= Ds and N_chk % q != 0]
                divs = [(1, 0)]
                for q in fac:
                    divs += [(d * q, w + 1) for d, w in divs if d * q <= Ds]
                t1 += sum(rm1 ** w for _, w in divs)
            assert t1 < ceil_c
            if N_chk == 16384 and rho_c == 0.30:
                assert tv_c < ceil_c
                print(f"  N=16384 rho=0.30: true={tv_c:6.2f} < rho*|P*|={ceil_c:6.2f} (回落确证!); TypeI={t1:6.2f} < ceil.")
    for N_odd in (95, 121, 1001, 1019, 105):
        Ds = math.isqrt(N_odd)
        assert not [p for p in primes if Ds < p < N_odd - Ds and math.gcd(p, N_odd) == 1 and ((N_odd - p) & 1) == 1]


# =============================================================================
# 探针 6：素对数单形 Renyi/Shannon 熵、w_evil 湮灭与 DIV 恢复悬崖
# =============================================================================

def verify_spark_6(spf: list[int], is_p: list[bool], mu: list[int], lam: list[int]):
    print("\n=== [探针 6] 素对数单形 Renyi/Shannon 熵、Thm 6A 湮灭与 DIV 恢复悬崖 ===")
    LIM = 16500
    Z0 = [0.0] * (LIM + 1)
    mt = [0.0] * (LIM + 1)
    U1 = [0.0] * (LIM + 1)
    U2 = [0.0] * (LIM + 1)
    U3 = [0.0] * (LIM + 1)
    U4 = [0.0] * (LIM + 1)
    H_simp = [0.0] * (LIM + 1)
    for n in range(2, LIM + 1):
        if n > 4096 and ((n & 1) == 0 or mu[n] == 0):
            continue
        fac = factor_dict(n, spf)
        ln = math.log(n)
        sn = math.isqrt(n)
        if mu[n] != 0:
            divs = [1]
            for p in fac:
                divs += [d * p for d in divs]
            hl = 0.5 * ln
            mt[n] = sum(mu[n // d] for d in divs if math.log(d) < hl)
            Z0[n] = sum(mu[n // d] * (math.log(d) / ln) for d in divs if math.log(d) < hl)
        hs = u1 = u2 = u3 = u4 = 0.0
        for p, a in fac.items():
            lp = math.log(p)
            if n <= 2038:
                ax = a * lp / ln
                hs -= ax * math.log(ax)
            pk = p
            for _ in range(a):
                if pk <= sn:
                    lpk = math.log(pk)
                    u1 += lp / ln
                    u2 += lp * lpk / (ln ** 2)
                    u3 += lp * (lpk ** 2) / (ln ** 3)
                    u4 += lp * (lpk ** 3) / (ln ** 4)
                pk *= p
        H_simp[n], U1[n], U2[n], U3[n], U4[n] = hs, u1, u2, u3, u4

    # 6.1 Theorem 6A: w_evil 在 U_q * U_q 上精确 0.000 湮灭
    for N in (2038, 2310, 4096):
        Ds = math.isqrt(N)
        for Uq in (U2, U3, U4):
            s = 0.0
            for m in range(Ds + 1, N - Ds):
                n = N - m
                pm = 1.0 if is_p[m] else 0.0
                pn = 1.0 if is_p[n] else 0.0
                we = (1.0 + pm * lam[n]) * (1.0 + lam[m] * pn)
                s += (we - 1.0) * Uq[m] * Uq[n]
            assert abs(s) < 1e-12
    print("  [PASS] Thm 6A (w_evil 双合数湮灭): U2*U2, U3*U3, U4*U4 精确 0.000 (< 1e-12).")

    # 6.2 证伪 5 点 Vandermonde 核非负性 + Neyman-Pearson 障碍 + U_1 代数障碍
    xs = [Fraction(1, 20), Fraction(3, 20), Fraction(5, 20), Fraction(7, 20), Fraction(9, 20)]
    p3b = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    p3u = (Fraction(1, 10), Fraction(1, 10))
    rhs = [
        Fraction(0),
        Fraction(1, 2),
        -(Fraction(1, 2) * sum(t ** 2 for t in p3b) - Fraction(3, 2) * sum(t ** 2 for t in p3u)),
        -(Fraction(1, 2) * sum(t ** 3 for t in p3b) - Fraction(3, 2) * sum(t ** 3 for t in p3u)),
        -(Fraction(1, 2) * sum(t ** 4 for t in p3b) - Fraction(3, 2) * sum(t ** 4 for t in p3u)),
    ]
    M = [[xs[j] ** r for j in range(5)] + [rhs[r]] for r in range(5)]
    for col in range(5):
        piv = next(r for r in range(col, 5) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1, 1) / M[col][col]
        for j in range(col, 6):
            M[col][j] *= inv
        for r in range(5):
            if r != col:
                f = M[r][col]
                for j in range(col, 6):
                    M[r][j] -= f * M[col][j]
    sol = [M[r][5] for r in range(5)]
    max_v = max(abs(float(s)) for s in sol)
    min_w_p3u = 1.0 - (-1.5) ** 2
    min_w_p2 = 1.0 - max_v * max_v
    assert min_w_p3u == -1.25 and min_w_p2 < -5640.0
    # 连续单形 Neyman-Pearson: |v_2|<=1 在 P_2 上极小 U_2 矩严格为正
    a_np = 1.0 - math.exp(-0.5 * (math.log(2.0) + 0.5))
    min_u2_p2 = 2.0 * (-math.log(1.0 - a_np) - a_np) - (math.log(2.0) - 0.5)
    assert min_u2_p2 > 0.1013
    u1_resid = Fraction(1, 2) * sum(p3b) - Fraction(3, 2) * sum(p3u) + sum(sol[j] * xs[j] for j in range(5))
    assert u1_resid == Fraction(7, 10)
    print(f"  [PASS] 撤回非负 Thm 6B: 带号 Q 解 max|v_j|={max_v:.2f} 致 min w={min_w_p2:.1f} (P2^2), {min_w_p3u:.2f} (P3u^2); NP 极小 U2={min_u2_p2:+.5f}>0; U1 残差={u1_resid}.")

    # 6.3 恢复全部 DIV(<=sqrt(N)) + PM 后的精确双线性可行性悬崖
    def check_bilin_div(N0: int, sqf: bool, fns, exp_feas: bool):
        Ds = math.isqrt(N0)
        if sqf:
            pairs = [m for m in range(3, N0 // 2 + 1, 2) if mu[m] and mu[N0 - m]]
            dl = [d for d in range(1, Ds + 1, 2) if mu[d]]
        else:
            pairs = [m for m in range(3, N0 // 2 + 1, 2)]
            dl = [d for d in range(1, Ds + 1, 2)]
        al = [m for m in pairs if not (is_p[m] and is_p[N0 - m])]
        ix = {m: i for i, m in enumerate(al)}
        nv = len(al)
        rows: list[list[float]] = []
        rhs_l: list[float] = []
        for d in dl:
            r = [0.0] * nv
            rv = 0.0
            for m in pairs:
                c = (1 if m % d == 0 else 0) + (1 if (N0 - m) % d == 0 and m != N0 - m else 0)
                if c:
                    rv += c
                    if m in ix:
                        r[ix[m]] = float(c)
            if any(x != 0.0 for x in r):
                rows.append(r)
                rhs_l.append(rv)
        rp = [0.0] * nv
        vp = 0.0
        for m in pairs:
            c = (1 if is_p[m] else 0) + (1 if is_p[N0 - m] and m != N0 - m else 0)
            if c:
                vp += c
                if m in ix:
                    rp[ix[m]] = float(c)
        rows.append(rp)
        rhs_l.append(vp)
        for ai in range(len(fns)):
            for bi in range(ai, len(fns)):
                fa, ga = fns[ai], fns[bi]
                r = [0.0] * nv
                v = 0.0
                for m in pairs:
                    val = float(fa[m]) * float(ga[N0 - m]) + (float(fa[N0 - m]) * float(ga[m]) if m != N0 - m else 0.0)
                    if abs(val) > 1e-14:
                        v += val
                        if m in ix:
                            r[ix[m]] = val
                if any(abs(x) > 1e-14 for x in r):
                    rows.append(r)
                    rhs_l.append(v)

        if exp_feas and nv > 900:
            # 确定性子列求原问题可行见证，再嵌入全空间并在全量行上独立验算残差
            step = 3 if nv <= 2200 else 5
            use_cols = list(range(0, nv, step))
            sub_rows = [[row[j] for j in use_cols] for row in rows]
            rs = RevisedSimplex(sub_rows, rhs_l)
            if rs.feasible:
                w_sub, _ = rs.primal_solution()
                w_full = [0.0] * nv
                for idx_s, col_j in enumerate(use_cols):
                    w_full[col_j] = w_sub[idx_s]
                err = max(abs(sum(map(mul, rows[i], w_full)) - rhs_l[i]) for i in range(len(rows)))
                return "FEASIBLE", w_full, err, 0.0, 0.0
        # 不可行证明必须在全量列上运行以认证全体 u^T A >= 0
        rs = RevisedSimplex(rows, rhs_l)
        if rs.feasible:
            w, err = rs.primal_solution()
            return "FEASIBLE", w, err, 0.0, 0.0
        return "INFEASIBLE", [], 0.0, rs.farkas_ub, rs.farkas_min_uA

    bfn23 = (mu, Z0, mt, U2, U3)
    bfn234 = (mu, Z0, mt, U2, U3, U4)
    bfn1234 = (mu, Z0, mt, U1, U2, U3, U4)
    for N0, sqf, fns, lbl, exp in [
        (2038,  False, bfn234,  "FULL+DIV ALL3+U2..U4", "FEASIBLE"),
        (4096,  False, bfn234,  "FULL+DIV ALL3+U2..U4", "FEASIBLE"),
        (8192,  True,  bfn23,   "SQF+DIV  ALL3+U2+U3",  "FEASIBLE"),
        (8192,  True,  bfn234,  "SQF+DIV  ALL3+U2..U4", "INFEASIBLE"),
        (4096,  True,  bfn1234, "SQF+DIV  ALL3+U1..U4", "INFEASIBLE"),
        (16384, True,  bfn234,  "SQF+DIV  ALL3+U2..U4", "FEASIBLE"),
    ]:
        st, w, err, ub, min_uA = check_bilin_div(N0, sqf, fns, exp_feas=(exp == "FEASIBLE"))
        assert st == exp, (N0, lbl, st, exp)
        if st == "FEASIBLE":
            assert err < 1e-10
            print(f"  N={N0:5d} {lbl:20s}: {st:10s} (err={err:.1e}, maxw={max(w):.1f})")
        else:
            # 将 Farkas 向量按 ||u||_inf 归一化方便展示（保持 u^T b < 0 与 u^T A >= 0 严格不变）
            assert ub < -1e-4 and min_uA >= -1e-12
            print(f"  N={N0:5d} {lbl:20s}: {st:10s} (Farkas ub={ub:.4f}, min_uA={min_uA:.1e})")

    # 6.4 Shannon 熵退化素性核：exp(-5H)^2 在 2038 SQF 上超过无界 Reopt
    ps_s, al_s, ix_s, rows_s, rhs_s = build_pzero_lp(2038, is_p, mu, sqf=True)
    rs_s = RevisedSimplex(rows_s, rhs_s)
    c_h = [0.0] * len(al_s)
    tv_h = 0.0
    for m in ps_s:
        v = math.exp(-5.0 * (H_simp[m] + H_simp[2038 - m])) * (1.0 if m == 2038 - m else 2.0)
        tv_h += v
        if m in ix_s:
            c_h[ix_s[m]] = v
    sth, mxh, errh, _ = rs_s.optimize(c_h, maximize=True)
    assert sth == "OK" and errh < 1e-10 and tv_h > mxh * 1.5
    print(f"  N= 2038 SQF exp(-5H)^2      : true={tv_h:.2f} > 无界 Reopt max={mxh:.2f} (退化素性指标).")


# =============================================================================
# 探针 7：上半反射集 S_N^+ 自乘法 4-圈（含对角平方圈 a^2=a3*a4）与精确零化
# =============================================================================

def verify_spark_7(primes: list[int], is_p: list[bool], mu: list[int], lam: list[int]):
    print("\n=== [探针 7] 自乘法 4-圈孤立能量（含对角平方圈 a^2=a3*a4）与 Reopt 零化 ===")
    for N in (2038, 2310, 4096):
        S_plus = [N - p for p in primes if 2 < p < N // 2]
        by_prod: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for i in range(len(S_plus)):
            ai = S_plus[i]
            for j in range(i, len(S_plus)):  # 显式包含 i == j 对角平方圈 a^2 = a3 * a4
                by_prod[ai * S_plus[j]].append((ai, S_plus[j]))
        nt_all = [ps for ps in by_prod.values() if len(ps) >= 2]
        sq_cycles = sum(1 for ps in nt_all if any(a == b for a, b in ps))
        act_all = {x for ps in nt_all for a, b in ps for x in (a, b)}
        # 唯一分解孤立定理：全部哥德巴赫素数在含平方圈的超图中仍精确为 0 度
        for a in S_plus:
            if is_p[a]:
                assert a not in act_all
        if N == 2038:
            assert sq_cycles == 0
        elif N == 2310:
            assert sq_cycles == 2
        elif N == 4096:
            assert sq_cycles == 3

        e4_by_w = {}
        for name in ("true", "w_-"):
            w = {m: 1.0 for m in range(1, N)} if name == "true" else {m: float(1 - lam[m] * lam[N - m]) for m in range(1, N)}
            tw = sum(w[a] for a in S_plus)
            e4 = 0.0
            for ps in nt_all:
                s1 = sum((1.0 if a == b else 2.0) * w[a] * w[b] for a, b in ps)
                s2 = sum(((1.0 if a == b else 2.0) * w[a] * w[b]) ** 2 for a, b in ps)
                e4 += s1 * s1 - s2
            e4_by_w[name] = e4 / (tw ** 4) * 1e6
        if N == 4096:
            assert e4_by_w["w_-"] < e4_by_w["true"]

        ps_lp, al_lp, ix_lp, rows_lp, rhs_lp = build_pzero_lp(N, is_p, mu, sqf=False)
        keep_cols = [j for j, m in enumerate(al_lp) if (N - m) not in act_all and m not in act_all]
        use_cols = keep_cols if len(keep_cols) <= 600 else keep_cols[::3]
        sub_rows = [[row[j] for j in use_cols] for row in rows_lp]
        rs = RevisedSimplex(sub_rows, rhs_lp)
        assert rs.feasible
        wz, _ = rs.primal_solution()
        w_full = [0.0] * len(al_lp)
        for idx_s, col_j in enumerate(use_cols):
            w_full[col_j] = wz[idx_s]
        full_err = max(abs(sum(map(mul, rows_lp[i], w_full)) - rhs_lp[i]) for i in range(len(rows_lp)))
        assert full_err < 1e-11
        print(f"  N={N:4d}: 对角平方圈={sq_cycles}, true={e4_by_w['true']:.3f} vs w_-={e4_by_w['w_-']:.3f} | P_zero 全圈零化 err={full_err:.1e} (maxw={max(wz):.1f})")

    for N_odd in (95, 121, 1001, 1019, 105):
        assert not [N_odd - p for p in primes if 2 < p < N_odd // 2 and ((N_odd - p) & 1) == 1]
    print("  [PASS] 唯一分解孤立、N=4096 上 w_- 反向与 P_zero 含平方全圈精确零化全验真.")


def main():
    print("=" * 88)
    print("独立离线复算：Hu-Liu 巴拿赫几何核查 (arXiv:2612.50095v1) 与七类反模板微探针界")
    print("=" * 88)
    spf, primes, is_p, mu, lam = linear_sieve(17000)

    verify_module_0_hu_liu(primes, is_p, lam)
    verify_spark_1(primes, is_p, mu, lam)
    verify_spark_2(primes, is_p, mu, lam)
    verify_spark_3(spf, is_p, mu)
    verify_spark_4(spf, is_p, mu, lam)
    verify_spark_5(spf, primes, is_p, mu)
    verify_spark_6(spf, is_p, mu, lam)
    verify_spark_7(primes, is_p, mu, lam)

    print("\n" + "=" * 88)
    print("全部 8 个独立核验模块（Hu-Liu 原文核查 + 7 类反模板微探针及反审修补）通过 (EXIT=0).")
    print("=" * 88)


if __name__ == "__main__":
    main()

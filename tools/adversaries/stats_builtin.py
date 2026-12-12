# stats_builtin.py — adv-gate 内置统计量（也是写新统计量的模板）
# 协议：f(ctx) -> dict(name, c=None|ndarray(m), M=None|csr(k×m), e=None|ndarray(k), e_scale='one'|'mass'|'den',
#                      den=None|ndarray(m), const=0.0, unit='', note='', extra={})
#   F(w) = ( c·w + Σ_k |M_k w − e_k·s(w)| ) / (den·w) + const，s(w)=1 / Σw / den·w。
# ctx 可用：ctx.N, ctx.m, ctx.pi, ctx.ps(素数 p), ctx.n(=N−p), ctx.fac(n 的不同素因子表), ctx.Om, ctx.P1(=P⁻(n)),
#   ctx.lam, ctx.mu, ctx.isG(n 为素数), ctx.U, ctx.sqrtN, ctx.primes_in(a,b), ctx.rows_div(ds, mask), ctx.omega_in(qs), ctx.pair_rows(qs)
import numpy as np

def _band5(ctx):
    z = ctx.N ** 0.2; Q = ctx.primes_in(z, ctx.sqrtN); R5 = ctx.P1 > z
    H = sum(1.0 / (q - 1) for q in Q); return z, Q, R5, H

def g2(ctx):
    """G2 有号：Σ_{q∈Q}Δ_q/S_w = Σ_{R5}w(ω_Q−H)/Σ_{R5}w。已知判词：重述，min(Goldbach=0)=1−H。"""
    z, Q, R5, H = _band5(ctx)
    return dict(name='G2 = Σ_qΔ_q/S_w', c=R5 * (ctx.omega_in(Q) - H), den=R5.astype(float), unit='（比值）',
                note=f'Q=(N^1/5,√N] 素数 {len(Q)} 个，1−H={1 - H:.6f}', extra=dict(floor=1 - H))

def calzado(ctx):
    """Calzado：Σ_q|Δ_q|/S_w，Δ_q=S_q−S_w/(q−1)。假设 Σ|Δ_q|<(1−H)S ⇒ G>0。已知判词：重述（|x|≥x 归到 G2）。"""
    z, Q, R5, H = _band5(ctx)
    M = ctx.rows_div(Q, mask=R5); e = np.array([1.0 / (q - 1) for q in Q])
    return dict(name='Calzado Σ_q|Δ_q|/S_w', M=M, e=e, e_scale='den', den=R5.astype(float), unit='（比值）',
                note=f'门槛 1−H={1 - H:.6f}', extra=dict(floor=1 - H))

def bv_large(ctx):
    """大素数模的 BV 统计：Σ_{q∈(N^1/3,√N], q∤N} |A_q(w) − Σw/(q−1)| / U。已知判词：ν_rough 被 BV 看见（取决于样本）。"""
    L = [q for q in ctx.primes_in(ctx.N ** (1 / 3), ctx.sqrtN) if ctx.N % q]
    M = ctx.rows_div(L) / ctx.U; e = np.array([1.0 / (q - 1) for q in L]) / ctx.U
    return dict(name='BV_L = Σ_{q∈(N^1/3,√N]}|A_q−Σw/(q−1)|/U', M=M, e=e, e_scale='mass', unit='（单位 U）',
                note=f'L 带素数 {len(L)} 个')

def mu_sum(ctx):
    """Σμ(N−p)w/π。已知判词：d=1 输入，看不见。"""
    return dict(name='Σμ(N−p)w/π', c=ctx.mu / ctx.pi, unit='（单位 π）')

def lam_twist_d1(ctx):
    """d=1 核：Σ_{P⁻(n)>N^1/3} λ(n)w / U。"""
    R3 = ctx.P1 > ctx.N ** (1 / 3)
    return dict(name='Kern3λ = Σ_{N^1/3 粗}λ(N−p)w/U', c=R3 * ctx.lam / ctx.U, unit='（单位 U）')

def gcount(ctx):
    """健全性：Goldbach 计数 G_w/π 本身。必判重述。"""
    return dict(name='G_w/π', c=ctx.isG / ctx.pi, unit='（单位 π）')

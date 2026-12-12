# Square-root cancellation for sums of factorization functions over short intervals in function fields

Will Sawin

已审稿，Duke Mathematical Journal 170 (2021), no. 5, 997–1026（arXiv:1809.05137）

https://arxiv.org/abs/1809.05137

原文精读（arXiv:1809.05137 LaTeX 源码 §1–§3 核对全部主定理与特征依赖）

## 结论（原文精确陈述）

对任意素数幂 $q$（特征 $p$）、自然数 $h < n$ 与 $n$ 次首一多项式 $f \in \mathbb{F}_q[T]$：
- **Theorem 1.1（短区间除数函数 $d_k$，Corollary `maindivisor`）**：
  $$\left|\sum_{\deg g < h} d_k(f+g) - \binom{n+k-1}{k-1} q^h\right| \le 3\binom{n+k-1}{k-1}(k+2)^{2n-h} q^{\frac12\left(h + \lfloor n/p \rfloor - \lfloor (n-h)/p \rfloor + 1\right)}.$$
- **Theorem 1.2（短区间 $\mu$ 与 $\Lambda$，Corollary `mobius-mangoldt`）**：
  $$\left|\sum_{\deg g < h} \mu(f+g)\right| \le 3(n+2)^{2n-h} q^{\frac12\left(h + \lfloor n/p \rfloor - \lfloor (n-h)/p \rfloor + 1\right)},$$
  $$\left|\sum_{\deg g < h} \Lambda(f+g) - q^n\right| \le 6(n+2)^{2n-h} q^{\frac12\left(h + \lfloor n/p \rfloor - \lfloor (n-h)/p \rfloor + 1\right)}.$$
  （注：原文式 `mob-man-intro` 中主项印为 $q^n$ 实为 $q^h$ 尺度，误差项含超指数因子 $(n+2)^{2n-h}$。）
- **Theorems 1.3–1.4**：给出模 $u^{m+1}$ 偶本原特征族 $L$-函数高阶矩与 $\epsilon$-扭矩的大特征/大 $q$ 幂次节省界。

## 机制

将短区间分解计数转化为仿射完全交 $X_{n,m,\mathbf{c}}$（$m=n-h$）上 $S_n$ 表示对应的 $\ell$-进上同调迹；借对数导数引理（Lemma `singularityimprovement`）把奇异轨 $R$ 维数压至 $\le \lfloor n/p \rfloor - \lfloor m/p \rfloor$，再用消没圈长正合列与 Deligne II 给出高次上同调消没。

## $q = 2$ 具体情形是否有人做过？

- **未覆盖（且本质失效）**：Theorem 1.2 对 $\mu, \Lambda$ 含超指数因子 $(n+2)^{2n-h}$，原文 §1 明确指出对任意固定 $q$ 在 $n \to \infty$ 时**均为平凡界**（仅在大 $q$ 极限 $q \gg n^{O(1)}$ 下非平凡）；即便对 $d_k$（固定 $k$），特征 $p=2$ 使奇异轨维数损失项 $\lfloor n/2 \rfloor - \lfloor (n-h)/2 \rfloor \approx h/2$，把平方根指数 $h/2$ 退化为 $\frac{3}{4}h$，且底数 $(k+2)^{2n-h}$ 远超 $2^{h/4}$。

## 证据等级

文献（已审稿，Duke Math. J. 2021，原文 LaTeX §1–§3 核对）。

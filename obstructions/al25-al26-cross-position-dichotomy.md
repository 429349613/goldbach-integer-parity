# AL-25、AL-26 与跨位置 / R1–R4 候选的二难全族塌缩

## 待检验的推理

1. **AL-25**：用二次域类群 $\mathrm{Cl}(-4p(N-p))$ 或 $\mathrm{Cl}(-4(N-p))$ 的 Gauss 2-秩／Rédei 4-秩（或 Smith 2016–2025 分布理论）探测 $N-p$ 的素因子奇偶。
2. **AL-26**：构造满足引理 L 的“二元 Chebyshev 证书”（非零代数整数 $\alpha_N$ 的 $p$-进赋值区分 $N-p$ 素／合，或具体二元乘积 $\Pi(N)=\prod_{p<N}(N-p)$）。
3. **跨位置 / R1–R4 新候选**：绕开单位置 0-1 删点反例，尝试跨不同素数位置 $p_1 \neq p_2$ 的高阶行列式（`X1` Smith GCD 行列式）、非多项式组合极值（`X2` 粗糙反射整除二分图极大匹配 $\mu(B_N)$）或模 $q \mid N$ 非阿贝尔表示（`X3` $\mathrm{SL}_2(\mathbb{F}_q)$ Steinberg 双线性特征和 $\Phi_{\mathrm{St}}$）。

## 为什么不通

### 1. AL-25（Gauss 种论 2-秩／4-秩）
- **K5 互反塌缩（纸面严格＋6658/6658 零例外）**：在 $p+m=N$ 下，对 $q_j\mid m$ 由二次互反律有 $\left(\frac{q_j^*}{p}\right)=\left(\frac{p}{q_j}\right)=\left(\frac{N}{q_j}\right)$。按 $p\bmod 8$ 分片后，$D=-4p(N-p)$ 的完整 Rédei 矩阵仅由 $(N-p\text{ 的分解}, (N/q_j), p\bmod 8)$ 决定，彻底退回单位置函数（G5 推前 (e)）。
- **闸门 R 精确零偏（纸面严格）**：$D=-4p(N-p)$ 对 $p\leftrightarrow N-p$ 对称，无权随机定向下全部类群不变量偏差逐实现恒为 $0$。
- **K3 与重述**：$D=-4p(N-p)$ 已有 $\omega(D)\ge 3$，粗糙层 4-秩已贴近 Cohen–Lenstra 极限（$N=50002$：$P(\mathrm{rk}_4=0)$ 真 0.288 vs $\nu_{\mathrm{rough}}/w'_p$ 0.297）；$\mathrm{rk}_4\ge 3$ 或单变量 $\mathrm{rk}_4\ge 1$ 皆为合数见证（K3）。Smith 网格法以 $\omega$ 分布为输入，无法反向输出奇偶。

### 2. AL-26（二元 Chebyshev 证书）
- **原引理 L 尺度错位为假（纸面严格）**：$\sum_{N-p\text{ 合数}}\log p = (1-O(1/\log N))N$，不存在常数 $\delta>0$ 使 $w\equiv 1$ 时的 `(L-size)` 成立。
- **具体二元乘积 $\Pi(N)=\prod_{p<N}(N-p)$ 塌缩**：$q\le\sqrt{N}$ 赋值为 Type I 线性统计（$\nu,\nu_{\mathrm{rough}}$ 均满足）；$q>\sqrt{N}$ 拆出 $r=1$（加权 $G(N)$）与 $r\ge 2$ 后，对手在 $r=1$ 置零并把全部质量迁入 $r\ge 2$，塌缩到陈氏换位／偏斜角 Type II（(a)–(d)）。
- **修正版抽象粗糙引理 L**：存在性恰等价于 $G_{\mathrm{rough}}(N)>0$（G6 完整证书 (d)），一经 Type I / Chebotarev 局部条件松弛即落入 K1 与 Nonpoly 凸松弛失效。

### 3. 跨位置 / R1–R4 三族（`X1`、`X2`、`X3`）的二难全族塌缩
- **支路一（显式内嵌命中集 $\Rightarrow$ G6 完整证书 (d)＋松弛失效）**：
  - `X1(G¹)`：$G^{(1)}_{p_1,p_2}=\gcd(p_1,N-p_2)=1+(p_1-1)\mathbf{1}[p_1+p_2=N]$（675497 对零例外），秩精确为 $G_{\mathrm{cent}}(N)+1$；
  - `X2`：König–Hall 证粗糙二分图极大匹配 $\mu(B_N)=G_{\mathrm{rough}}(N)+O(N^{2/3}/\log N)$，Type I LP 松弛落入 Nonpoly 失效＋K1；
  - `X3`：$\Phi_{\mathrm{St}}(w)=(q-1)r_w(N)+(\sum w)^2-\sum w^2$（92416 矩阵对零例外），内积 $\langle S_+,S_-\rangle_{\mathrm{HS}}$ 落入 K2（CS 仅给平凡上界），Gowers 拟随机差 $q^{5/3}\log q$ 因子。
  三者虽击穿 $\nu_{\mathrm{rough}}$ 与 $w'_p$，但判定其超过门槛本身就是直接证明 $r(N)>0$，松弛则立刻失去区分力。
- **支路二（不含命中集 $\Rightarrow$ K5/G5 或 K3）**：`X1(G²)`（$\gcd(N-p_1,N-p_2)$）对角主项单位置盲，跨位置亏损 $O(N^{2/3}/\log^5 N)$ 低阶且合数主导（K3）。

## 没被封死的

同时排除 0-1 删点 $w'_p$ 与 $\nu_{\mathrm{rough}}$ 且不退化为 G6 完整证书，至少需要三件套并存：(1) 独立粗糙质量底线 $L_{\mathrm{I}}>0$（踢出 $w'_p$），(2) 绕开 K2 符号对称且压破 Selberg 因子 2 的合数上界 $U_{\mathrm{comp}}<L_{\mathrm{I}}$（踢出 $\nu_{\mathrm{rough}}$），(3) 从精确对象松弛到可计算估计后仍不被 $\nu_{\mathrm{rough}}$ 满足。

## 什么条件会改变判断

出现同时满足(1) 独立粗糙质量底线 L_I > 0、(2) 绕开 K2 符号对称且压破 Selberg 因子 2 的合数上界 U_comp < L_I、(3) 松弛后仍对 ν_rough 失效的新机制

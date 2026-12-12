# Mangerel 有限 Fourier 伸缩刚性推进 $g_y$、固定 $N$ 模伸缩群与粗糙分解超图 R1/R2 塌缩

## 待检验的推理

在标准筛法/特征和工具库之外，测试三条此前未覆盖的新机制：
1. **M1**：将 Mangerel（2024，`arXiv:2412.17199v1`）在 Dirichlet GRH 定理 下对全集 $\lambda$ 破奇偶的“有限 Fourier 伸缩刚性 + Pierce 展开 + 特征正交”推进到粗糙完全积性函数 $g_y(n)=\mathbf{1}_{P^-(n)>y}\lambda(n)$（$y=N^{1/3}$ 时充分推强哥猜）及平滑阻尼族 $f_{\varepsilon,y}(n)=\lambda(n)\varepsilon^{\Omega_{\le y}(n)}$；
2. **M2a**：利用固定 $N$ 模伸缩群 $T_r(n)=rn\bmod N$ 与反射 $J(n)=N-n$ 的逐点交换性（$T_r\circ J=J\circ T_r$），通过无回绕半素数映射重叠或 BGK 和积/群扩张刚性排除零对对手；
3. **M2b**：在粗糙素因子分解超图 $H_N(z)$（$z=N^{1/5}$，顶点为粗糙素数、超边为 $p+q_1\cdots q_k=N$）上使用无界步 $k$-core 剥离、归一化拉普拉斯谱隙、非凸张量 Z-谱半径、左右度互信息与模伸缩轨道条件互信息（R1/R2 非多项式出口）。

## 为什么不通

### 1. M1：Mangerel 有限 Fourier 伸缩刚性推进 $g_y$ 与 $f_{\varepsilon,y}$（纸面严格＋数值）
- **奇素数模 $P$ 即时死亡**：$y\ge 2$ 时 $2\nmid P\Rightarrow R_y(P)=\emptyset$，$y^*(P)=1$。
- **素数阶乘 $P_y\mid N$ 真空孤岛定理**：物理上限 $y\le(1+o(1))\log N$。在 RH 和 Dirichlet GRH 下，支柱 (i) 鸽笼反射（$|B_y(N)|\ll_\varepsilon N^{1/2+\varepsilon}\exp((2+o(1))\sqrt{y}/\log y)$）与支柱 (iii) 特征正交（$R>y$ 时非本原局部欧拉因子差恒为 $0$）全通至 $y\sim\log N$；但支柱 (ii) Pierce 递归从 $y=2$ 即因缺失 $r=2$ 基底裂开真空孤岛 $J_y=(N/p_1, N-N/p_1)$（占比 $1-2/p_1\ge 1/3$），$N=14$ 精确反例显示 100% 完全积性＋100% 反射反号却有 $|\mathcal{E}_3|/|U(14)|=1/3$，无神谕 $y^*=1$（即使假定神谕修 Pierce，§5 平滑数提升受 $q\ll\sqrt{\log N}$ 仍限 $y\ll(\log N)^{1/2-\delta}$）。
- **一般偶数 $R_y(N)$ 与平滑阻尼剪刀差**：$\phi_d$ 逐扇区撕裂 $R_y(N)$（当 $3\nmid N, d\equiv 2\pmod 3$ 时 $j\equiv 0,1\pmod 3$ 扇区严格为空，含无折返窗 $(0,N/d)$），且 $y=N^{1/3}$ 时鸽笼偏置 $B_y(N)<0$ 直接等价强哥猜奇偶墙 `(d)/(e)/(f)`；平滑阻尼 $f_{\varepsilon,y}$ 遭遇两难剪刀差：粗糙 $L^2$ 占比非退化需 $\varepsilon\ll(\log\log y)^{-1/2}\to 0$，立刻引发 $D_2\ge(\frac{1}{2}-o(1))\|f\|_2^2$ 模长破缺。
- **对手检验**：$L^1$ 质量平方归一交叉比 $\kappa_r(w)$ 在 $\nu_{\mathrm{rough}}$/`nu_rough_bal`/`del01`/`rnd` 上均落于 `0.93–1.06` 隐身；$\nu$ 的末扇区锁零来自 $N-\phi_r(p)=r(N-p)$（对照 `Af` 同步锁零，落 `(d)` 与 `DEAD-sign-lock-multiplicative-relations`）。

### 2. M2a：固定 $N$ 模伸缩群 $T_r$ 与 BGK 和积刚性（纸面严格＋数值）
- 同 $r$ 交换重叠恒等于 $r_w(N)$，一切零对对手自动全群不相交；跨层无回绕重叠即 $p_2+rp_1=N$，在 $r\le N^{1/3}$ 素数与半素数 $r$ 上 $\nu_{\mathrm{rough}}$/`nu_rough_bal`/`del01`/`rnd` 外权重叠精确为 `1.000`，在 $r>N^{1/3}$ 粗糙段 $\nu_{\mathrm{rough}}$ 为精确 `2.000`（重述陈氏 $\kappa_2<2$，O14）。
- 任意模长/BGK/扩张界强迫 $0\in A+A\pmod N$ 的硬密度门槛为 $|A|>N/2$（二元卷积无第三因子可抽）；全部 8 模型在 $|A+A|/N\approx 0.50, |A\cdot A|/\phi=1.00$ 饱和，$L^1$ 归一 4 阶能量全落入 `1.001–1.016`（塌缩 G6.c'）。

### 3. M2b：粗糙分解超图 $H_N(z)$ 的 R1/R2 谱、$k$-核与轨道 CMI（纸面严格＋数值）
- **2-边核隐身与非包含定理（$\forall z\in[2,N)$）**：每条哥猜 2-边大端 $q\ge N/2\ge N/z$ 既不能作 $k\ge 2$ 右因子（$q\cdot z\ge N$）也不能作 $k\ge 2$ 左加数（唯一分解），故度恒为 $1$ 且零参与 2-重叠；强 $k$-核（无条件 $k_{\max}\le 5$）与 2-截面 $k$-核（$\forall k\ge 2$）对删光 2-边严格不变。
- **拉普拉斯谱隙与张量 Z-谱半径被零对对手反超**：删光 2-边后巨分支谱隙 $\lambda_2(\mathcal{L})$ 反略高于真素数；非凸张量 Z-谱半径 $\rho_Z$ 在多重集与简单无平方因子双版本上均被 $\nu_{\mathrm{rough}}$ 与 `nu_rough_bal` 零 2-边严格反超（如 $N=30030$：`true` `0.6874/0.5432` vs `nu_rough` `0.7698/0.6228`）。
- **互信息与轨道 CMI**：剔除 2-边后的跨超边度互信息与 $r\ge 2$ 轨道 CMI 落入 `Af`/`Ar` 噪声带；截断交换奇偶恒等满足 $I(Y;X_{\mathrm{par}}\mid\mathrm{cut})\equiv H(Y\mid\mathrm{cut})$（G5 推前 `(e)` 且被 `rnd` 精确回填）；含 2-边的指标为 G6 完整证书 `(d)`。

> **覆盖范围说明**：本卡仅覆盖上述具体检验过的三类构造（Mangerel $g_y/f_{\varepsilon,y}$ 有限 Fourier 伸缩刚性、模 $N$ 群 $T_r$/BGK 和积、以及 $H_N(z)$ 的 $k$-核/拉普拉斯/Z-谱半径/轨道 CMI），不构成对全部遍历、群论或超图方法的全局不可能定理。

## 什么条件会改变判断

出现绕开缺失 r=2 真空孤岛的非 Pierce 粗糙伸缩刚性机制，或在超图 H_N 超边内部引入能压破 ν_rough 2× 边权且不退化为 G6 完整证书的带号算术输入

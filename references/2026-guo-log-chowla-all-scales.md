# Quantitative Logarithmic Chowla Correlations Uniformly over Growing Shifts

Jizhou Guo

arXiv:2608.23500v1，2026-08-24，预印本（未审）

https://arxiv.org/abs/2608.23500v1

全文（缓存 HTML 文本全 1247 行：Abstract、§§1–7 及附录 A–B）

### 核心定理与真实量词（原文逐行核对）

**定理 1.1**：对每个固定 $0 < \kappa < 1/700$，存在常数 $c_\kappa>0$、$C_\kappa>0$、$x_0(\kappa)\ge 3$，使得对**每一个**充分大实数 $x \ge x_0(\kappa)$ 与**每一个**整数移位 $1 \le h \le (\log x)^\kappa$，同时成立
$$\sup_{1\le h\le (\log x)^\kappa}\left|\sum_{n\le x}\frac{\lambda(n)\lambda(n+h)}{n}\right| \le C_\kappa (\log x)^{1-c_\kappa}.$$
推论 1.2 给出具体范围 $1\le h\le (\log x)^{1/1000}$（取 $A=5, \Delta=1/4375$）。

> **量词辨析**：文中 "all-scales" 指对**所有充分大外尺度 $x$** 成立（对比 Tao–Teräväinen `arXiv:2512.01739v2` 定理 3.1 的二进外尺度 Cesàro 界允许一个小对数密度的外尺度例外集），**并非**移位 $h$ 覆盖 $1\le h\le x$，也**没有**关于移位 $h$ 的例外集 $\mathcal{E}_x$。

### 证明架构与外部输入（§§2–6、附录 A–B）

1. **参数层级**：$R=\log H$，$H_0=\exp((\log H)^{1-\varepsilon_1})$，$J=\lfloor\varepsilon_1^2\log\log H\rfloor$，不相交素数块 $\mathcal{P}_1,\dots,\mathcal{P}_J\subset[H_0,H]$，$\mathcal{D}=\{p_1\cdots p_J\}$，$W=\sum_{d\in\mathcal{D}}1/d\asymp V^J$；最终取 $\log x = R^6$，非平凡二进下界 $\log N\ge R^A$（$\max\{3,4200\kappa\}<A<6$）。
2. **完全积性伸缩恒等式（§6，(49)–(51)）**：利用 $\lambda(dn)\lambda(d(n+h))=\lambda(d)^2\lambda(n)\lambda(n+h)$ 与对数权 $1/n$，将 $\mathcal{C}_h(x)$ 写为 $W^{-1}\sum_{d\in\mathcal{D}}\sum_{m\le x,\,d\mid m}\frac{\lambda(m)\lambda(m+hd)}{m}+O(\log H)$。
3. **尺度弹性去中心化（§3，Prop 3.1 & Cor 3.2）**：结合 Pilatte 四阶矩输入（Input 2.1，Haar 测度不变使 $\int|Q(h\alpha)|^4=\int|Q(\alpha)|^4$ 无 $h$ 损失）与 Matomäki–Radziwiłł–Tao（2015, Thm 1.3）短指数和输入（Input 2.2，贡献 $R^{-A/700}$），平衡阈值 $\eta$ 得 $h^{1/5}R^{-A/3500}$；由 $6\kappa/5 < A/3500$ 与 $A<6$ 精确给出上限 $\kappa < 1/700$。
4. **模 $h$ 块分解与任意区间高迹移植（§§4–5，Lemma 4.1–4.2、Prop 4.4、Prop 5.1）**：要求 $h<H_0$ 保证 $(h,p)=1$，将边长 $hd$ 的中心化矩阵 $A_h$ 按 $n\equiv r\pmod h$ 拆为 $h$ 个长度为 $L_r=N/h+O(1)$ 的块；单次 CRT 平移消去任意剩余类 $a_p$，截断指数矩处理高重数例外点，并把 Pilatte 高迹（Input 2.3）移植到任意区间（需 $\log L_r\ge R^3/2$）。

### 对强哥德巴赫单偶数反射的适用性判定

**不可迁移（纸面严格 + 数值验证）**：
1. **移位尺度鸿沟**：仅覆盖多对数移位 $h\le (\log x)^{1/700}$，远低于固定反射等价尺度 $|h|=N\asymp x$（§3 平移窗 $hM\le N$ 与 $h^{1/5}$、§5 要求 $h<H_0$ 及块长 $L_r=N/h$ 在 $h\asymp N$ 处全部崩塌）。
2. **固定反射破坏伸缩与扩张**：对固定偶数 $N$ 的反射 $\lambda(n)\lambda(N-n)$ 做 $m=dn$ 伸缩会把目标变为 $dN$（逃离单个 $N$）；强行固定 $N$ 仅对 $d\mid N$ 成立，而固定 $N$ 无足够素因子构造 Pilatte 扩张图，边 $(m,N-m)$ 仅是度 1 对合。
3. **素数/粗糙支撑破坏完全积性**：$\mathbf{1}_{\mathbb{P}}(dn)=0$（$d>1$），$N^{1/3}$-粗糙 $g_{N^{1/3}}(dn)=0$（因 $d\in\mathcal{D}$ 素因子 $\le H \ll N^{1/3}$），恒等式 (49) 直接失效。
4. **对抗与塌缩**：即使假设更强的素数反射对数和，仍对 $\nu_{\mathrm{rough}}(N^{1/3})$ 与 `rnd` 在渐近阶 $O(C(N)/\log N)$ 内失明，粗糙过滤版则直接塌缩回 G5 / 计数素数对本身（塌缩类 (d)/(e)/(f)）。

详见：[N1 深度解剖报告](<../notes/methods/N1-2026前沿Guo对数Chowla与LiLiu1加1点9机制解剖.md>) · 同作者定点反射莫比乌斯卡

## 2026-12-08 lit-rough 版本补记

- v4 定理 1.1：存在单一例外集 \(\mathcal E_x\)，\(|\mathcal E_x\cap[1,H]|\ll_A H(\log x)^{-A}\)；在它之外，对 \(h\le x\) 有 \(\ll(\log x)^{1-c}\)（用 Siegel，不可有效）。定理 1.3（GRH）：对一切 h 有 \(|\sum_{n\le y}\lambda(n)\lambda(n+h)/n|\le\log(2\min\{h,y\})+O((\log x)^{1-c_G})\)。定理 1.6：对任意 1 有界的 b，有 h 平均的矩界。
- **对 ν♯_k**：都不构成排除。(i) 全是 n 上对数权的**移位**相关 λ(n)λ(n+h)，固定和的反射 λ(n)λ(N−n) 不在其中；(ii) 不含素数变量。ν♯_k 只改素数权、不改 λ，自动满足一切只涉及 λ 的命题。ML-23 中“仅限多对数移位”的说法对 v4 已过时，但“不可迁移到单 N 反射或素数支撑”的结论不变。【纸面梗概】

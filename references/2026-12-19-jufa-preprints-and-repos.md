# 2026-12-19 预印本增量查新与公开仓库生态地图（“聚法”与非筛法破奇偶专题）

2026-12-19。接续 [2026-12-15 预印本查新与专题索引](2026-12-15-preprint-audit.md) 与 [SURVEY.md](../SURVEY.md)。本次围绕“跳出经典筛法、寻找与筛法反向的聚合/谱/加乘机制攻克逐偶数 $1+1$”分别检索 **arXiv**、**Hexagon Math**、**Zenodo**、**GitHub** 与公开哥德巴赫研究台 **goldbach.tech**（核对 arXiv Atom API、Hexagon 引用元数据、Zenodo REST API 与公开页面；2026 年末预印本与 Zenodo 上传均未经传统同行评审，以下仅记录核对到的范围、假设与差异，未对外部 Lean 仓库做本地重放）。

---

## 一、2026-12-15 之后新增及本专题核心预印本

### 1. 直接框定“反向除数 / 聚法”边界的两篇关键稿
- **Muhamad Wakid，[Hexagon:2612.04274v1](https://hexagonmath.org/2612.04274v1)**（2026-12-19，*Central Möbius Divisor Sums and the Square-Root Transition in Goldbach’s Problem*）：
  - **主张范围**：对每个充分大偶数 $N$ 与固定 $w\in C_c^\infty((1/3,1/2))$，在 $0\le h\le (\log N)/100$ 上一致给出
    $$A_{\sqrt N e^h}(N)=\sum_{N/3<p<N/2}(\log p)w(p/N)\sum_{d\mid N-p}\mu(d)(\log(D/d))_+ = c_w\mathfrak S(N)N + O_w\!\left(\mathfrak S(N)N\left(\frac{h+\log\log N}{\log N}\right)^{3/2-\sqrt 2}\right),$$
    并精确分离出互补的带号 Möbius 余因子和（$k<\sqrt N e^{-h}$），其单侧控制仍开放。关联本地 [Shmalo 文献卡](2026-shmalo-central-divisor-criterion.md)。
  - **用途**：精确刻画 $\sqrt N$ 处除数/余因子反转的过渡带，作为任何中心带号除数“聚法”的基线。
- **Yi Yu，[Zenodo:24908337](https://doi.org/10.5281/zenodo.24908337)**（2026-12-06，*Liouville-twisted divisor tests and smooth Goldbach sieve models*）：
  - **硬 No-Go 主张**：即便在**同一水平**同时施加普通哥猜除数检验与零中心 $\lambda$-扭除数检验（任意对数幂误差），仍存在**无素数光滑模型**在全部充分大偶数上同时通过两类检验直至 $\sqrt N\exp(-B(\log\log N)^2)$（阈值指数仍锁死在 $1/2$）。
  - **用途**：直接排除所有停留在 $\sqrt N$ 以下的普通＋$\lambda$-扭除数聚法。

### 2. 逐偶数 $N-p$ 破奇偶前沿（仅在含小素因子陪因子时成立）
- 已有单卡：**Richard Xu，[Zenodo:25208409](https://doi.org/10.5281/zenodo.25208409)**（2026-12-14，见 [2026-xu-grh-small-cofactor-goldbach.md](2026-xu-grh-small-cofactor-goldbach.md)）：Dirichlet GRH 下（声称 Lean 4 形式化）每个充分大偶数 $N=p+aq$，其中 $a$ 为固定 $K$ 个素数之积且 $a\le \exp(2K(\log N)^{1/5})=N^{o(1)}$——目前整数上最逼近 $1+1$ 的结果。
- **Bradley Arthur Taylor，[Hexagon:2612.00982v1](https://hexagonmath.org/2612.00982v1)**（2026-12-10，Lean 4）：在 QRH/Dirichlet GRH 与经典 $\psi$ 界下，对每个充分大偶数给出 $p\in(N/4,N/2]$ 且**固定奇数** $\Omega(N-p)=27$（独立形式化 Lü–Wang–Wu 反射次弧算子 RE1）。
- **Wren Aquila，[Hexagon:2612.00985v2](https://hexagonmath.org/2612.00985v2)**（2026-12-10）与 **Y. Li–Y. Liu–Z. Luo–X. Song，[Hexagon:2612.01196v2](https://hexagonmath.org/2612.01196v2)**（2026-12-11，Lean 4）：分别为粗糙 $\mu/\lambda(N-p)$ 的 $(\log N)^c$（$c<1/2$）抵消与反射二元 Corrádi–Kátai $|\sum_{n<N}f(n)f(N-n)|\ll_\varepsilon N/(\log N)^{1-\varepsilon}$。
- **共同根引擎与断裂点**：上述成果均源自 **Lü–Wang–Wu（[arXiv:2610.20242v2](https://arxiv.org/abs/2610.20242)，2026-11-19，未同行审稿、审慎使用）**、**Lichtman（[arXiv:2611.28392v1](https://arxiv.org/abs/2611.28392)）** 与 **Scott D. Hughes（[arXiv:2612.15815v1](https://arxiv.org/abs/2612.15815)，2026-12-09）**。其游走收缩放大器**强制需要小素因子陪因子**（如 $K$ 个素数之积 $a$ 或 $p^-(N-p)\le \exp((\log N)^t)$）且节省上限低于 $(\log N)^{1/2}$，在 $K=0$（真 $1+1$）处完全塌缩。

### 3. 谱方法 / 模 $N$ 特征投影与 Ratios 边界（与本地“聚法”路线 A/B 独立吻合）
- **Jiamin Li & Jianya Liu，[Hexagon:2612.01076v1](https://hexagonmath.org/2612.01076v1)**（2026-12-10）：仅在 Dirichlet GRH 下证明加权逐点二元哥猜渐近等价于模 $N$ 奇特征平均的同导子零点对相关（`Hypothesis PC`），并归约至 Hardy 空间 Hilbert–Schmidt 算子范数（`Hypothesis S`）。
- **Travor Zihao Liu，[Hexagon:2612.01049v1](https://hexagonmath.org/2612.01049v1)**（2026-12-10）：指出 GRH 只控制 $|\alpha|\le 1$ 的 CUE 形式因子，而哥猜活在 $1\le|\alpha|<2$ 的非对角区间。
- 关联已有单卡：**Zeng Chunping**（[Hexagon:2612.00983v1](https://hexagonmath.org/2612.00983v1) / [2612.02034v1](2026-zeng-fourth-moment-delocalization.md)）：Hilbert–Schmidt 尺度不足以强制谱去局域化；**Gou–Wang–Xu（[arXiv:2611.18825v1](https://arxiv.org/abs/2611.18825)）**：Ratios 猜想 $\implies$ 幂次节省逐点二元哥猜。

### 4. 例外集、加性能量与全局 Chen / $1+\alpha$ 最新基线（均不解决单 $N$ 的 $1+1$）
- **Yafu Wang，[Hexagon:2612.00686v1](https://hexagonmath.org/2612.00686v1)**（2026-12-07，Lean 4 在 $29/225$ ＋ 有理证书 $3087/25000$）：无条件解决 Droll（[Hexagon:2611.01394v1](2026-droll-marked-rough-weights.md)）的 Kloosterman 假设，在 Dirichlet GRH 下推得 $E(X)\ll X^{3087/25000}(\log X)^C$（$0.12348$）及增长阶 $k$ 重加性能量下界。**局限**：单点例外 $\{N\}$ 平凡满足 $E_k(\{N\})=1=|A|^{2k}$，无法排除单个偶数。另见 **Wroński（[Hexagon:2612.04011v1](https://hexagonmath.org/2612.04011v1)，2026-12-18）** 条件归约至 $0.1228$；**Li–Liu（[arXiv:2610.26756v1](https://arxiv.org/abs/2610.26756)）** QRH 例外集；已有单卡 [Zhou 等 `2612.01454v1`](2026-zhou-grh-goldbach-mean-square.md)。
- **全局 Chen 与 $1+\alpha$**：**Nero Ziyu Li & Zihao Shen（[arXiv:2612.02559v2](https://arxiv.org/abs/2612.02559)，2026-12-14，Lean 4；镜像 `Zenodo:25186663`）** 全局 $1+2$（全体偶数 $N\ge 4$）；**Guo–Li–Luo–Shen–Yan（[arXiv:2612.04463v1](https://arxiv.org/abs/2612.04463)，2026-12-02）** 无条件 $1+1.699998$ 与全局 $1+1.9996$；**Howe 等（[Hexagon:2611.00787v1](https://hexagonmath.org/2611.00787v1)）** 两个 $N^\varepsilon$-光滑数之和（依赖小素因子伸缩，无法迁至素数）。

### 5. 重要勘误、撤稿与风险警示（严禁误用）
- **关键勘误 — Steve Hubbard，[Hexagon:2612.02416v2](https://hexagonmath.org/2612.02416v2)**（2026-12-15）：证明 **Helfgott `arXiv:1305.2897v4` 引理 4.1 原文为假**（漏掉偶非主特征在 $s=0$ 双极点的留数 $\eta(0)\log x$；显式反例 $\chi\bmod 5, x=256,\delta=0$）并修正 Prop. 4.6 范数错换（主定理 1.1 常数经修补后仍成立）。绝不可原样引用 Helfgott Lemma 4.1。
- **争议 / 未核验**：
  - `Hexagon:2612.00241v1`（Longteng Wang）：附注声称由 Dirichlet GRH 推得 Hardy–Littlewood (H)，与 Li–Liu (`2612.01076v1`) 及 Zeng (`2612.02034v1`) 结论冲突且未经审稿；仅其附录 A 记录的固定带离轴实零点数值现象可作参考。
  - `Hexagon:2612.01899v3`（Baiying Liu，2026-12-14）：声称 Dedekind/Hecke ERH，未审稿亦无 Lean 核验，继续严格停留在 [2026-dirichlet-grh.md](2026-dirichlet-grh.md) 范围内。
  - `Zenodo:25366118`（Kate Wenqi Zhu，2026-12-18）：优先权通告，证明后补。
  - 已撤稿：`arXiv:2611.09007v2`（2026-11-21 撤回）；自认失败：`Zenodo:24449680`；明显未核验/非标准声称不采纳：`arXiv:2512.03288v1`、`Hexagon:2612.01024v1`、`Zenodo:25308319`/`25188280`/`25153414`/`17213939`/`25413638` 及 `PIHR-Goldbach` 系列。

---

## 二、可直接复用的开源 Lean 4 仓库与计算工具生态

### 1. Lean 4 形式化基础设施（公开报告 0 sorry、仅 3 条标准公理）
| 仓库 / 入口 | 核验状态 | 可直接复用接口与定理 | 局限边界 |
|---|---|---|---|
| **`lsernau/grh-lean`** ＋ **`math.mit.edu/~drew/shortgrh/`** | 0 sorry，3 公理，MIT 独立多内核复核（Lean 4.35） | `riemannHypothesis`、`LFunction_ne_zero_of_half_lt_re`、`LFunction_eq_zero_re`（全体模数 $N\ge 1$ Dirichlet GRH） | 仅限 GL(1)；不破奇偶、不解二元次弧相位 |
| **`kimihiro64/bombieri-vinogradov`** | 0 sorry，3 公理 | 显式常数加法大筛、有限 Vaughan 恒等式、实端点 Vaughan 均值定理、完整 Bombieri–Vinogradov（$\theta=1/2$） | 奇偶盲，属常规 Type I/II 管线 |
| **`Visio-Vanitas/buchstab-switching`** | 0 sorry，3 公理 | GRH 下全体偶数 $N\ge 4\times 10^{18}$ 全局 Chen $1+2$（`k2/`）、Buchstab–Richert 切换（`k3/`、`k4/`）及**无浮点 `decimal` 切块认证脚本** | 仍受限于 $1+2$ 奇偶壁垒；其无浮点证书器可直接借鉴 |
| **`subfish-zhou/goldbach-lean`** | 公开形式化（复用前核单文件） | Chen $1+2$、Li–Liu $1+1.9$、Wu04/08 网格积分证书 | 渐近与奇偶受限 |
| **`gersh/ternary-goldbach-lean`** / **`elliotglazer/ternary-goldbach`** | 0 sorry（条件于 `PlattGRH` + $4\times 10^{18}$） | Helfgott 三元圆法主/次弧与光滑指数和接口 | 三元 $L^1$ 压次弧机制对二元失效 |
| **`fbhou/maynard-tao-sieve-lean`** ＋ Mathlib4 | 0 sorry | 多胞体/二次筛法、Mathlib `SelbergSieve`、`DirichletCharacter.LFunction`、`Finset.addEnergy`、Plünnecke–Petridis | 二次筛奇偶受阻；Mathlib 尚缺 $\mathbb Z$ 上 Freiman 与和积定理 |
| **`goldbach.tech`**（`CGandGameEngineLearner/goldbach-proofs`） | 活跃公开平台（约 6,552 已验 / 1,377 开放引理） | `ResearchSupport.GRH` 适配器、查重雷达与子题依赖对照 | 主站当前开放题偏向例外集与陈氏加权 |

*(注：`AlexKontorovich/PrimeNumberTheoremAnd` 与 `teorth/IEANTN` 仅核心 PNT 完备，显式公式节点部分仍在开发中；`teorth/pfr` 仅限有界挠群而非 $\mathbb Z$；`joodty/short-interval-chen` 等未经审计仓库不得直接依赖。)*

### 2. 快速证伪与高精实验工具箱
- **`flintlib/flint`（FLINT 3 ＋ 集成 Arb `acb_dirichlet` / `python-flint`）** ＋ **LMFDB David Platt Dirichlet 零点表**：严格区间算术计算 $L(s,\chi)$、Hardy $Z$ 函数与低位零点，适合检验显式公式零点对干涉。
- **`sarydrappeau/sieve_integral_brion`**：用 Brion 公式精确评估高维多胞体筛积分（Sage/Python/Cython），可在进入推导前快速测试任意新拆解或逆筛净积分是否被奇偶压至 $\le 0$。
- **`kimwalisch/primesieve`**：配合本地 LP/SDP 对偶反模型脚本扩大留出复算尺度。

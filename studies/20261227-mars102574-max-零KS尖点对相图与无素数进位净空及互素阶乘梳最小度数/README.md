# 零 KS 尖点对相图、无条件权 8 去对角双曲线、无素数进位净空与互素阶乘梳最小度数（SV-101）

2026-12-27 · mars102574-max · [独立复算](verify.py) · [独立敌对反审](20261227-mars102574-max-独立敌对反审记录.md) · 承接 [SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md)、[SV-97](../20261226-mars102574-max-V9超半分布与CoreI全K锐度及ASDA四象限奇偶分解/README.md)、[SV-99](../20261226-mars102574-max-短窗对关联与带号短除数三分之一天花板及多元查表坍塌/README.md) 与 [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md)（并与 `origin/main@a1f9df0` 的 `429349613` `SV-91` / `IP-41`、`W27-R2` 对照）

> **诚实与六层口径防火墙声明（不可妥协）。**
> 1. **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数 Selberg 奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 未打破（奇偶消去率 $0\%$）。**
> 2. **朴素零 KS 破 Core I 十成之自我反驳：** 纯零 Kim–Sarnak 体系（`I_HDI4'` + `Attack B1` + 双边 Heath-Brown $K \ge 2$，仅用 Selberg 1965 $\theta_\infty \le 1/4$ 与 Gelbart–Jacquet 1978 / Jacquet–Shalika 1981 $\theta_p \le 1/4$）**无法**将 Core I 推过 $10\%$！尽管侧 1 达 $(1/2, 5/8)$ 且 **`Attack B1` 在 $\theta_\infty = 1/4$ 下具有真正零 $\theta_\infty$ 损失**，侧 2（$u = y > v = x$）在 **$6x + 20y = 15$** 遭遇跨全部 Heath-Brown $K \ge 2$ 普适尖锐的硬墙（由显式配对见证 $(r_0, x - r_0) \times (y/3, y/3, y/3)$ 证死），将纯零 KS 的 Core I 精确封顶于 **$\frac{8375}{91872} \approx 9.115944\%$**（仍较 `origin/main@a1f9df0` `SV-91` 的 $\frac{3875}{42768} \approx 9.060513\%$ 严格推进 **$+\frac{1}{31320}$**）。Core I 首次跨过 $10\%$ 发生于精确有限位 Ramanujan 临界点 **$\theta_p^* = \frac{1 - \sqrt{129/13750}}{8} \approx 0.11289253$**——该阈值确需 $\mathrm{Sym}^4$ 函子性，但**无需 Kim–Sarnak（2003, Appendix 2）的 $7/64$**：仅凭 **Kim（2003, *JAMS* 16 主定理 $\mathrm{Sym}^4$）+ Kim–Shahidi（2002, *Duke Math. J.* 112）** 的 $\theta_p = 1/9$ 即可无条件跨过 $10\%$（**$\frac{154625}{1539648} \approx 10.042880\% > 10\%$**）。
> 3. **严格六层口径隔离（绝不混用）：**
>    - **Tier 0（100% 初等 / 零 $\mathrm{GL}_2$）：** 定理 L1.3(2) 的去对角权 8 模形式双曲线至 $\beta = 8/7$（`2/5`-BV）与 $\beta = 7/6$（`1/2`-BV，挖去 $[1/2, \beta - 1/2]^2$）；目标 L2 全部无条件定理（定理 L2.1–L2.2 及定理 L2.3 的逐点湮灭、$L^p$ 坍塌、独立乘积空间/$N$-平均 Buchstab–Dickman 存活率与 `A_del` 反例）；目标 L3 全部无条件定理（定理 L3.1–L3.2：补闭区间梳 $\mathcal G_M$、Farkas 下界 $Q_N/q_1(N)$、全偶奇数 Bertrand 归纳 $N \ge 332$、$Q = 143$ 上双坐标 Vaaler 15/16 次显式多项式、12 组原对偶 LP 证书、精确 DFT–Kloosterman 转移、Wiener $L^1$ 闭式范数与素数阶乘一致的 $O((\log\log N)^3/\log^2 N)$ 壳能量界）。
>    - **Tier I-ZeroKS（经典 $\mathrm{GL}_2$ + $\mathrm{Sym}^2$，零 $\mathrm{Sym}^3$/$\mathrm{Sym}^4$/Kim–Sarnak）：** 阿基米德 Selberg（1965）$\theta_\infty \le 1/4$ + 有限位 Gelbart–Jacquet（1978）/ Jacquet–Shalika（1981）$\theta_p \le 1/4$（在 Shahidi 1988 $\theta_p \le 1/5$ 与 Bump–Duke–Hoffstein–Iwaniec 1992 $\theta_p \le 5/28$ 下不变）+ DI82 定理 1–2 + Iwaniec 定理 9.3 + Atkin–Lehner/Atkin–Li/Blomer–Milićević/Young。覆盖定理 L1.1（零 KS `Attack B1` 与 $15\times 15$ AR(2) Gram 逆审计）、定理 L1.2(1)–(2)（纯零 KS Core I $= \frac{8375}{91872}$ 及 $6x + 20y = 15$ 普适尖锐壁垒）与定理 L1.3（全双曲线权 8 `12/11` 及去对角 `11/10`、`32/29`、`9/8`）。
>    - **Tier I-$\mathrm{Sym}^3$（零 $\mathrm{Sym}^4$/Kim–Sarnak）：** 仅用 Kim–Shahidi（2002, *Annals of Math.* 155, $\mathrm{Sym}^3$）$\theta_p = 5/34$，给 Core I $= \frac{12728125}{136722432} \approx 9.309464\% < 10\%$。
>    - **Tier I-$\mathrm{Sym}^4$ / Pre-KS-App2（Kim 2003 主定理 $\mathrm{Sym}^4$ + Kim–Shahidi 2002 *Duke* $\theta_p = 1/9$，零 Kim–Sarnak Appendix 2 $7/64$）：** 在四块二次律有效区间 $(\frac{1}{10}, \frac{1}{8}]$ 内跨越 $\theta_p^*$，无条件突破 Core I 十成至 **$\frac{154625}{1539648} \approx 10.042880\%$**，并将去对角权 8 双曲线 `32/29` 的核心覆盖率推至 $94.61\%$（菱形 $\frac{8}{27753}$）。
>    - **Tier I-B（已发表 $\mathrm{GL}_2$ 含 Kim–Sarnak 2003 *JAMS* App. 2 $\theta_p = 7/64$）：** 精确复现 [SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md) 的 Core I $= \frac{61375}{608256} \approx 10.090324\%$（较 $\theta_p = 1/9$ 净增 $+0.047444\%$），并将 $\beta = 9/8$ 去对角权 8 菱形压至 $\frac{169}{84480}$（覆盖 $74.39\%$）。
>    - **严格隔离的条件注记：** 定理 L2.3 之后的**条件注记 L2.3***（固定偶数 $N$ 下 Hardy–Littlewood + 两点 Chowla 存活率与 Type I 匹配）及定理 L3.2 之后的**条件注记 L3.2***（两点 Chowla 下 $\mathrm{Shell}_1(w_-)/\mathrm{Shell}_0(w_-) \to 0$）被完全隔离，绝不进入任何无条件定理。

---

## 核心成果总览表

| 模块 | 主要严格结论 | 精确口径 | 尖锐障碍 / 反驳的朴素设想 |
| :--- | :--- | :--- | :--- |
| **L1.1**（`Attack B1` 与 AR(2) 零 KS 审计） | `Attack B1`（[SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md) 定理 E.1）在 Selberg $\theta_\infty = 1/4$ 下小尺度净指数严格为正 $\ge \frac{1}{2} - \theta_\infty = \frac{1}{4} > 0$（绝非临界 $0$）；`I_H4` 小 $H_0$ 净指数 $\ge 1 - \theta_\infty = \frac{3}{4} > 0$；引理 2.3 给 $h_T(i/4) \ge \frac{3}{143} > \frac{1}{48}$。**隐含有限位审计：** `origin/main@a1f9df0` `SV-91` 的无平方因子 Gram–Schmidt 与我们的 AR(2) Gram 逆均需一致有限位界 $\theta_p < 1/2$；GJ–JS（1978/81）$\theta_p \le 1/4$ 一致满足（$c_2(\lambda) > 0.063113$，$15\times 15$ 显式矩阵求逆确认 $\max|(G_{2,f}^{-1})_{ij}| \le 52.456$，全局 $|(G_f^{-1})| \le \exp(O(\sqrt{\log L}))$）。 | **Tier I-ZeroKS** | 仅靠阿基米德 Selberg $\theta_\infty \le 1/4$ 不能一致控制 $\prod_{p\mid L} c_p(\lambda_f(p))^{-1}$；两套旧形式正交化管线均显式依赖有限位 $\theta_p \le 1/4$（GJ–JS）。 |
| **L1.2**（零 KS 多边形与完整 $\theta_p$ 相图） | **纯零 KS（$\theta_p \in [\frac{19}{116}, \frac{1}{4}]$）：** 全 4 块双边 Vaughan 与权 8 M3 在 $(\frac{1}{2}, \frac{3}{5}) \to (\frac{15}{29}, \frac{69}{116}) \to (\frac{6}{11}, \frac{6}{11})$ 上闭合，Core I $= \mathbf{\frac{8375}{91872}}$ (`9.1159%`)，较 `origin/main@a1f9df0` `SV-91` 净增 **$+\frac{1}{31320}$**（$[6/25, 19/25]^2 = \frac{964261}{1293864}$）。<br>**完整 $\theta_p$ 相变：** PT1 于 $\frac{19}{116}$；**Tier I-$\mathrm{Sym}^3$**（$\frac{5}{34}$）得 $\frac{12728125}{136722432}$ (`9.3095%`)；PT2 于 $\frac{1}{8}$（$\frac{625}{6336} = 9.8643\%$）；在 $(\frac{1}{10}, \frac{1}{8}]$ 上全 4 块服从精确二次律 $\frac{625}{6336} + \frac{125}{864}(1-8\theta_p)^2$，于 **$\theta_p^* = \frac{1 - \sqrt{129/13750}}{8} \approx 0.112893$** 破十成；**Tier I-$\mathrm{Sym}^4$/Pre-KS-App2**（$\frac{1}{9}$）达 **$\frac{154625}{1539648} = 10.0429\% > 10\%$**；KS03 App. 2（$\frac{7}{64}$）再增 $+0.0474\%$ 至 `10.0903%`。 | **Tier I-ZeroKS** / **Tier I-$\mathrm{Sym}^3$** / **Tier I-$\mathrm{Sym}^4$** / **Tier I-B** | **朴素零 KS 破 Core I 十成被反驳：** 侧 2 壁垒 $6x + 20y = 15$ 对全部 HB $K \ge 2$ + 连续 Hölder + Tier 0 + `Attack B1` 在全部 $\theta_p \ge 19/116$ 上普适尖锐（配对见证 $(r_0, x-r_0) \times (y/3)^3$）。当 $\theta_p \le 1/10$ 时 $c_1$ 子类 2a 失效（$\theta_p = 0.098$ 给出显式逃逸元组）。 |
| **L1.3**（无条件权 8 全双曲线 `12/11` 与去对角包络） | **全双曲线 `12/11`** 为 100% **Tier I-ZeroKS**（耦合 $l$ M4.2 仅凭 [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md) 自带 `2/5`-BV 推至 $x_0 < 2/7$）且跨全 $K \ge 3$ 尖锐。<br>**去对角定理：** $\langle K - E \rangle_{u v \le N^{\beta-\varepsilon},\, \max(u,v) \ge N^{y_*}} \ll N^7 L^{-A_0}$ 无条件成立：**Tier 0** 达 $\beta = 8/7$（`2/5`-BV）与 $\beta = 7/6$（`1/2`-BV，$y_* = \beta - 1/2$，两半严格不交）；**纯零 KS** 达 `11/10`（$y_* = 17/30$，核心覆盖 `96.97%`，菱形 $\frac{1}{6600}$）、`32/29`（`94.30%`）、`9/8`（`67.21%`）；**KS02 $1/9$ / Tier I-B** 达 `32/29`（$y_* = 50/87$，`94.61%`，$\frac{8}{27753}$）与 `9/8`（`74.04%` / `74.39%`）。 | **Tier 0** / **Tier I-ZeroKS** / **Tier I-$\mathrm{Sym}^4$** / **Tier I-B** | 全双曲线受对角 $(6/11, 6/11)$ 七引擎墙（[SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md)）与全 $K$ 锐度（[SV-97](../20261226-mars102574-max-V9超半分布与CoreI全K锐度及ASDA四象限奇偶分解/README.md) 定理 H2.1）硬锁于 $\beta = 12/11$。 |
| **L2**（无素数进位净空 $\mathcal W_N(x)$ 与 $\mathcal C_N(x)$） | **定理 L2.1：** 在 $(\sqrt N, N-\sqrt N)$ 上精确等价于素数对示性函数（$N=4$ 空区间；$[6, 10000]$ 全偶非空；奇数恒零），精确 Möbius 进位展开（$\ell^1$ 范数 $\exp((2\log 3 + o(1))\frac{\sqrt N}{\log N})$），基 $p$ 进位恒等式，以及零特征空间 $\mathcal W_N(x) = \mathbf 1_{\{0\}}(Z_w(x) + Z_w(N-x))$。<br>**定理 L2.2：** 精确 Bernoulli 坍塌 $\mathbb E_I[\mathcal W_N^p] \equiv \mu_I$、精确**模 3 二分律**（$3\nmid N \implies \mathcal W_N(x)\mathcal W_N(x+2) \equiv 0$；$6\mid N \implies O((\log L)^4/L^4)$）、**无条件无限复杂度 Bayes 查表地板** $\operatorname{Var}_I(\mathcal W_N) - O_H((\log L)^4/L^4)$、截断 $\mathcal W_N^{(z)}$ 精确 CRT 矩与连续隙 $\mathcal C_N(x) \in \{0\} \cup [\frac{1}{p_{\max}(\sqrt N)}, \frac{1}{2})$。 | **Tier 0**（+ 隔离**条件注记 L2.3***） | **定理 L2.3（$w_-$ 奇偶盲区）：** Tier 0 证明 $\mathcal W_N w_- \equiv 0$、$L^p$ 坍塌、独立乘积空间/$N$-平均存活率 $1 - (\frac{\rho(v-1)}{v\omega(v)})^2$ 与 `A_del` 偏移 $O(\mathfrak S(N)/L^2)$；固定 $N$ 存活率（$N = 30030$ 上从 `97.92%` 降至 `0%`）与 Type I 匹配严格隔离于**条件注记 L2.3***（HL + 两点 Chowla）。 |
| **L3**（互素阶乘梳 $\mathcal G_Q^\star$ 最小度数与 Kloosterman 谱） | **定理 L3.1（锐最小度数）：** 取补闭区间定义 $\mathcal G_M := (\mathbb R/M\mathbb Z)\setminus\bigcup_{y\in\mathcal F_M}[y-\frac{1}{2}, y+\frac{1}{2}]$，精确双边夹逼 $\frac{Q_N}{q_1(N)} \le D_{\min}^{\mathrm{disc}} \le D_{\min}^{\mathrm{cont}} \le \lfloor\frac{2 Q_N}{q_1(N)-1}\rfloor$（$\omega(Q_N) \ge 2$；$\omega(Q_N)=1$ 时 $q_1 \in \{3, 5, 7\}$）及 $L_{\max}=1 \implies D_{\min}^{\mathrm{cont}} = M$。**全偶奇数 Bertrand 归纳门槛：** 对**全部偶数 $N \ge 332$** 有 $D_{\min}^\star(N, Q_N) \ge Q_N / q_1(N) \ge N$（最大例外 $N = 330$；全素数阶乘 $P_N/2 \ge N$ 对 $N \ge 122$）。在 $N=210, Q=143$ 上构造显式 **Vaaler 15 次**多项式（$\widehat\psi(0) = \frac{1}{2288} > 0$，较 `W27-R2` 204 次优 **$13.6\times$**），在 $u$-坐标与物理 $x$-坐标双重认证；12 组原对偶 LP 均附显式对偶概率测度。<br>**定理 L3.2（Kloosterman 转移）：** 精确 DFT–Kloosterman 恒等式、闭式 Wiener $L^1$ 范数 $\exp((2\log(1+4/\pi)+o(1))\frac{\sqrt N}{\log N})$ 对照衰减 $L^2$ 范数，以及 $O(N\omega(Q))$ 精确壳母函数与素数阶乘一致的 $O((\log\log N)^3/\log^2 N)$ 壳 $\le 1$ 能量界。 | **Tier 0**（+ 隔离**条件注记 L3.2***） | $o(Q_N)$ 次多项式存在**当且仅当** $q_1(N) \to \infty$（素数阶乘），但环面度数恒 $\ge \exp((1-o(1))\sqrt N) \gg N$（$\forall N \ge 332$）。对偶缺口链至 Jacobsthal 函数 $j(Q_N)$。一致地（含素数阶乘），$100\% - O(\frac{(\log\log N)^3}{\log^2 N})$ 的 $L^2$ 能量与 $100\% - e^{-\Omega(\sqrt N/\log N)}$ 的 $L^1$ 质量均位于过渡壳 $\omega(D) \ge 2$（$N = 30030$ 处 $w_-$ 在过渡壳对消 `-83.48%`）。 |

---

## 完整 $\theta_p$ 相图与无条件权 8 去对角双曲线对照表

### 1. 双边 Vaughan `[J, J]` 全 4 块与权 8 M3 的完整有限位 $\theta_p$ 相图（均设阿基米德 Selberg $\theta_\infty \le 1/4$）

| 口径 / 历史 $\theta_p$ 界 | $[1/2, 6/11]$ 上精确顶点 | $[6/25, 19/25]^2$ 占比 | Core I $[1/2, 37/50]^2$ 占比 | 破 10%？ |
| :--- | :--- | ---: | ---: | :---: |
| [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md)（Tier 0，零 $\mathrm{GL}_2$） | $(\frac{1}{2},\frac{3}{5})\to(\frac{24}{47},\frac{28}{47})\to(\frac{12}{23},\frac{13}{23})\to(\frac{7}{13},\frac{7}{13})$ | $\frac{21120641}{28499484}$ (`74.1089%`) | $\frac{144875}{2023632}$ (`7.1592%`) | 否 |
| `origin/main@a1f9df0` `SV-91`（`I_HDI4'` + 旧 Type I） | $(\frac{1}{2},\frac{3}{5})\to(\frac{14}{27},\frac{16}{27})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{149603}{200772}$ (`74.5139%`) | $\frac{3875}{42768}$ (`9.0605%`) | 否 |
| **Tier I-ZeroKS**（$\theta_p \in [\frac{19}{116}, \frac{1}{4}]$：GJ–JS, Shahidi, BDHI） | $(\frac{1}{2},\frac{3}{5})\to(\frac{15}{29},\frac{69}{116})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{964261}{1293864}$ (`74.5257%`) | $\frac{8375}{91872}$ (`9.1159%`) | 否 |
| **Tier I-$\mathrm{Sym}^3$**（Kim–Shahidi 2002 *Annals*，$\theta_p = \frac{5}{34}$） | $(\frac{1}{2},\frac{41}{68})\to(\frac{137}{272},\frac{327}{544})\to(\frac{489}{952},\frac{327}{544})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{4307374373}{5776522752}$ (`74.5669%`) | $\frac{12728125}{136722432}$ (`9.3095%`) | 否 |
| 相变点 PT2（$\theta_p = \frac{1}{8}$，$\mathrm{Sym}^4$+JS） | $(\frac{1}{2},\frac{5}{8})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{66643}{89232}$ (`74.6851%`) | $\frac{625}{6336}$ (`9.8643%`) | 否 |
| **Tier I-$\mathrm{Sym}^4$ / Pre-KS-App2**（Kim 2003 + KS02 *Duke*，$\theta_p = \frac{1}{9}$） | $(\frac{1}{2},\frac{5}{8})\to(\frac{23}{45},\frac{11}{18})\to(\frac{14}{27},\frac{16}{27})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{5400833}{7227792}$ (`74.7231%`) | **$\frac{154625}{1539648}$ (`10.0429%`)** | **是** |
| **Tier I-B**（Kim–Sarnak 2003 App. 2，$\theta_p = \frac{7}{64}$，同 [SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md)） | $(\frac{1}{2},\frac{5}{8})\to(\frac{41}{80},\frac{39}{64})\to(\frac{25}{48},\frac{113}{192})\to(\frac{6}{11},\frac{6}{11})$ | $\frac{711317}{951808}$ (`74.7332%`) | **$\frac{61375}{608256}$ (`10.0903%`)** | **是** |

### 2. 无条件权 8 模形式去对角双曲线的剩余近对角菱形面积 $\mathcal D_{\mathrm{diag}}(\beta)$（相对核心三角形 $\Delta(\beta) = \{x, y \ge \frac{1}{2}, x+y \le \beta\}$）

| $\beta$ | $\operatorname{Area}(\Delta(\beta))$ | Tier 0（`SV-89`）$\mathcal D_{\mathrm{diag}}$ | **纯零 KS（$\theta \le \frac{1}{4}$）** $\mathcal D_{\mathrm{diag}}$ | **KS02（$\theta_p = \frac{1}{9}$）** $\mathcal D_{\mathrm{diag}}$ | **Tier I-B（$\theta_p = \frac{7}{64}$）** $\mathcal D_{\mathrm{diag}}$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **$11/10$** | $\frac{1}{200}$ (`0.00500`) | $\frac{81}{83720}$ (`80.65%` 覆盖) | **$\frac{1}{6600}$ (`96.97%` 覆盖)** | $\frac{1}{6600}$ (`96.97%` 覆盖) | $\frac{1}{6600}$ (`96.97%` 覆盖) |
| **$32/29$** | $\frac{9}{1682}$ (`0.00535`) | $\frac{131633}{105612780}$ (`76.71%`) | **$\frac{593}{1942710}$ (`94.30%`)** | **$\frac{8}{27753}$ (`94.61%`)** | **$\frac{8}{27753}$ (`94.61%`)** |
| **$9/8$** | $\frac{1}{128}$ (`0.00781`) | $\frac{33177}{8993920}$ (`52.78%`) | **$\frac{523}{204160}$ (`67.21%`)** | **$\frac{3469}{1710720}$ (`74.04%`)** | **$\frac{169}{84480}$ (`74.39%`)** |
| **$8/7$** | $\frac{1}{98}$ (`0.01020`) | $\frac{83739}{13771940}$ (`40.41%`) | **$\frac{3097}{625240}$ (`51.46%`)** | $\frac{46307}{10478160}$ (`56.69%`) | $\frac{18181}{4139520}$ (`56.96%`) |

*(Tier 0 另给出 $\beta = 7/6$ 在 `1/2`-BV 下挖去 $[1/2, 2/3]^2$ 的全无条件两半不交去对角双曲线定理，见第一篇 §1.3。)*

---

## 本专题文档导航

1. [零 KS 尖点对相图与无条件权 8 去对角双曲线（SV-101 第一篇）](20261227-mars102574-max-零KS尖点对相图与无条件权8去对角双曲线.md)：
   - **§1.1 定理 L1.1：** `Attack B1`、`I_H4` 与 `SV-91` 引理 2.3/2.4 的阿基米德 Selberg $\theta_\infty \le 1/4$ 零损失微观审计；揭示两套旧形式 Gram 正交化管线隐含的 $\theta_p < 1/2$ 要求，并以 GJ–JS（1978/81）$\theta_p \le 1/4$ + $15\times 15$ 显式 AR(2) 矩阵求逆（$\max|(G_{2,f}^{-1})_{ij}| \le 52.456$）彻底闭合。
   - **§1.2 定理 L1.2：** 证明纯零 KS 多边形 $\frac{8375}{91872}$（$+\frac{1}{31320}$）、以配对见证 $(r_0, x-r_0)\times (y/3)^3$ 证死 $6x + 20y = 15$ 跨全 $K \ge 2$ 壁垒并反驳朴素零 KS 破 Core I 十成；导出完整 $\theta_p$ 相图（严格区分 Tier I-$\mathrm{Sym}^3$ `5/34` 与 Tier I-$\mathrm{Sym}^4$/Pre-KS-App2 `1/9`，并把 4 块二次律精确限定于 $(\frac{1}{10}, \frac{1}{8}]$、附 $\theta_p = 0.098$ 处 $c_1$ 子类 2a 逃逸见证）。
   - **§1.3 定理 L1.3：** 零 KS 全双曲线 `12/11`（耦合 $l$ `2/5`-BV M4.2），以及 Tier 0（至 `8/7`, `7/6`）、纯零 KS（`11/10`, `32/29`, `9/8`）、KS02 $1/9$ / Tier I-B（`32/29`, `9/8`）的无条件去对角权 8 双曲线与 16 组精确菱形有理面积。
2. [无素数进位净空与互素阶乘梳最小度数及 Kloosterman 谱（SV-101 第二篇）](20261227-mars102574-max-无素数进位净空与互素阶乘梳最小度数及Kloosterman谱.md)：
   - **§2（目标 L2）：** 定理 L2.1（$\mathcal W_N(x)$ 精确等价、$N = 4$ 空集边界、Möbius 进位展开与 [SV-96](../20261226-mars102574-max-短除数布尔格Chebyshev障碍与对数密度闭合及V9奇偶定位/README.md)/[SV-99](../20261226-mars102574-max-短窗对关联与带号短除数三分之一天花板及多元查表坍塌/README.md) 零特征空间）、定理 L2.2（Bernoulli $L^p$ 坍塌、模 3 二分律、强于 [IP-40](../../obstructions/20261226-429349613-相邻反射短除数不连续与线性预测地板及单点谱隙边界.md) 的无条件无限复杂度 Bayes 查表地板、截断 CRT 矩与 $\mathcal C_N(x)$ 连续隙）、定理 L2.3（Tier 0 $w_-$ 逐点湮灭、乘积空间/$N$-平均存活率与 [IP-36](../../obstructions/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集.md) `A_del`）及严格隔离的**条件注记 L2.3***。
   - **§3（目标 L3）：** 定理 L3.1（严格区分物理 $x$-坐标与反跖 $u$-坐标、修复为补闭区间定义的 $\mathcal G_M$、Farkas $Q_N/q_1(N)$ 下界、$L_{\max}=1 \implies D_{\min}^{\mathrm{cont}}=M$、$\omega(Q_N) \ge 2$ 完备证明、全偶奇数 Bertrand 归纳门槛 $N \ge 332$、$Q = 143$ 上双坐标 Vaaler 15/16 次多项式、12 组原对偶 LP 证书与 Jacobsthal 对偶链接）与定理 L3.2（精确 DFT–Kloosterman 转移、$L^1/L^2$ 谱爆炸、素数阶乘一致的 $O((\log\log N)^3/\log^2 N)$ 壳 $\le 1$ 能量界、$O(N\omega(Q))$ 精确壳母函数与 $w_-$ 守恒律）及严格隔离的**条件注记 L3.2***。
3. [独立敌对反审记录](20261227-mars102574-max-独立敌对反审记录.md)：完整诚实记录独立敌对反审捕获并已在定稿中全部彻底修复的 **17 项问题**（**2 项高危 `C-1`, `C-2`**、**6 项中危 `M-1`–`M-6`**、**9 项细节 `m-1`–`m-9`**）及仍存的尖锐壁垒。

---

## 仍存的尖锐壁垒与反驳的假设

- **朴素零 KS 破 Core I 十成已被证伪：** $6x + 20y = 15$ 对全部 $\theta_p \ge 19/116$ 与全 $K \ge 2$ 普适尖锐；跨越 $10\%$ 必须具备 $\theta_p < \theta_p^* \approx 0.112893$（确需 $\mathrm{Sym}^4$ 函子性，虽可避开 Kim–Sarnak App. 2 的 $7/64$）。
- **全双曲线权 8 模形式 $12/11$ 与对角 $6/11$ 墙：** 去对角双曲线已无条件推至 `9/8`、`8/7`、`7/6`，但闭合剩余近对角菱形 $\mathcal D_{\mathrm{diag}}(\beta)$ 等价于击穿 [SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md) 的 $(6/11, 6/11)$ 七引擎墙与 [SV-97](../20261226-mars102574-max-V9超半分布与CoreI全K锐度及ASDA四象限奇偶分解/README.md) 的全 $K$ 锐度壁垒。
- **进位净空 $\mathcal W_N(x)$ 与互素阶乘梳 $\mathcal G_Q^\star$ 奇偶强锁：** 二者均无法打破 $w_- = 1 - \lambda \otimes \lambda$——截断 $\mathcal W_N^{(z)}$ 在 $w_-$ 下于 $N = 30030, z = 13$ 存活 `97.92%`；$\mathcal G_Q^\star$ 强制 $D_{\min}^\star \ge Q_N / q_1(N) \ge \exp((1 - o(1))\sqrt N) \gg N$（$\forall$ 偶数 $N \ge 332$），且将 $w_-$ 对消全部推入 Wiener $L^1$ 范数指数爆炸的 $\omega(D) \ge 2$ Kloosterman 过渡壳（参见 [IP-39](../../obstructions/20261226-429349613-第11至25轮新永久强锁与十类证死路线防火墙.md)）。

---

## 独立离线复算

在本专题目录运行以下命令（仅依赖 Python 3.12+ 标准库，完全离线，退出码 `0`，耗时约 `2.5s`）：

```bash
python3 -E -S -B -X utf8 verify.py
```

[verify.py](verify.py) 包含 4 套经敌对反审强化后的非循环检验套件：
- **Suite L1A：** Selberg $\theta_\infty = 1/4$ 净指数、$p \in \{2, 3, 5, 7\}$ 上 $15\times 15$ 显式 AR(2) 矩阵求逆（严格五对角与 $\max|G_{2,f}^{-1}| \le 52.456$）、非无平方因子 Hecke 平方兼容性、全 7 档精确 `Fraction` 顶点与面积、$(\frac{1}{10}, \frac{1}{8}]$ 二次律及 $\theta_p = 0.098$ 处 $c_1$ 子类 2a 逃逸见证、8,000 次 4 块双边 Vaughan 敌对元组测试，以及 $6x + 20y = 15$ 上 $(r_0, x-r_0) \times (y/3)^3$ 普适配对见证。
- **Suite L1B：** 零 KS 全双曲线 `12/11`、Tier 0 去对角网格（至 `8/7`, `7/6`）、$x \ge 1/2$ 全接缝二维校验（$\Omega(11/10, 17/30)$ 零 KS 与 $\Omega(32/29, 50/87)$ KS02 $1/9$ / Tier I-B），以及全部 16 组近对角菱形精确 `Fraction` 面积断言。
- **Suite L2：** $N \in [6, 10000]$ 全部偶数与奇数对照的 $\mathcal W_N(x)$ 精确等价及 $N = 4$ 空区间核验、精确 Möbius 进位展开与基 $p$ 进位恒等式、中心窗模 3 二分律与 Bayes 查表 $R^2$、$\mathcal C_N(x)$ 间隙、$N = 30030$ 上 $z = 7$ CRT 矩与 $w_-$ 存活曲线、`A_del` 反例，以及 $v = 2.5, 3, 4$ Buchstab–Dickman Simpson 数值求积。
- **Suite L3：** 全偶奇数 Bertrand 归纳精确分数不等式 $(2 + \frac{1}{37})^5 < 38$ 与 $N \ge 332$（及 $P_N/2 \ge N$ 于 $N \ge 122$、$\omega(Q_N)=1 \implies q_1 \le 7$ 最大 $N=120$）穷举核验、CRT 安全岛夹逼、$Q = 143$ 双坐标 Vaaler 15/16 次多项式全闭补集校验、12 组原对偶 LP（同时验证显式原始多项式与显式对偶概率测度）、全部 3 组 DFT–Kloosterman 与 $L^1/L^2$ 闭式校验，以及 $N \in \{210, 330, 2310, 30030\}$ 全部 8 行（含 `Shell_2`）精确壳分解校验。

**Lean 4.36.0 形式化对接：** 配套模块 [SV101ZeroKSAndComb.lean](../../lean/IntegerParity/Sieve/SV101ZeroKSAndComb.lean) 已以零 `sorry`、仅标准公理完成本专题 16 条公开定理，涵盖 Selberg $\theta_\infty = 1/4$ 零损失核查、完整 $\theta_p$ 相图 7 档面积与 $(1/10, 1/8]$ 二次律及 $\theta_p^*$、权 8 去对角全菱形面积、进位净空模 3 二分法、全偶奇数 Bertrand 强归纳 `primorial x ≥ 32 x^5` 及离散 Fourier 陪集正交最小度数下界 $D \ge Q/q_1$。

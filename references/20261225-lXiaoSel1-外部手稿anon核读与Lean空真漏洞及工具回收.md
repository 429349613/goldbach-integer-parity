# 外部手稿 OurGoldbachProofs/anon-manuscript 核读、Lean 空真漏洞与可回收工具划界

2026-12-25 · 作者：`lXiaoSel1` · 关联总账：`IP-38`, `IP-39` · 关联文献卡：[Anon 公开资料与四点例的联合矩检验](20261224-429349613-Anon公开资料与四点例的联合矩检验.md) · [公开研究台形式化语义陷阱与隐式 GRH 依赖核查](20261225-lXiaoSel1-公开研究台形式化语义陷阱与隐式GRH依赖核查.md) · [李刘 2026-12-25 山大核读卡](20261225-lXiaoSel1-李刘2026年12月山大奇偶投射报道核读与反例验证.md) · 关联壁垒卡：[IP-38](../obstructions/20261225-lXiaoSel1-李刘奇偶投射证伪与高阶Selmer及公开脑洞闭环壁垒.md) · [IP-39](../obstructions/20261226-lXiaoSel1-二维Selberg32锁与Schatten4及八路五比四壁垒.md) · 离线复算：[check_liliu_selmer_and_idea_closures.py](../tools/spectral/check_liliu_selmer_and_idea_closures.py) · [check_wave2_c3_schatten4_and_anon_walls.py](../tools/spectral/check_wave2_c3_schatten4_and_anon_walls.py)

**核读范围与口径声明**：只读审计外部公开仓库 `OurGoldbachProofs/anon-manuscript`（commit `72e7a75`），系统覆盖全部核心目录 **`00`, `01`, `02`, `03`, `06`, `11`, `17`, `18`, `20`**（目录 `12` 衔接前卡[Anon 公开资料与四点例的联合矩检验](20261224-429349613-Anon公开资料与四点例的联合矩检验.md)）。其中对 Lean 4.36.0 源码均执行**静态源码审计与精确 Python 数值/代数复算（未在本地执行 `lake build`）**。

> **核心判定（诚实划界）**：
> 1. **未破整数 $1+1$ 或固定偶数奇偶壁垒（$w_-$）**：全仓无任何目录证明固定偶数的整数 $1+1$；`20` 与 `18` 对此基本透明，但多处把未同行评审预印本（如 OpenAI `383/384/386/Result 002`、`Wang 2612.00686v1`、`Aquila 2611.01316v2`、`Hughes 2612.15815v1` 等）视作“已证定理”，复用前必须严格按标准期刊口径分层隔离。
> 2. **高价值发现与双向产出**：与[李刘 2026-12-25 稿](20261225-lXiaoSel1-李刘2026年12月山大奇偶投射报道核读与反例验证.md)截然不同，该仓既有**多项扎实可回收的解析/组合/Lean 零件**（`20` Thm 5.1/10.1/13.1、`18` Lemma 17.1、`00` Apache-2.0 379 文件清洁库），也在 `20` 的 Lean `Task05`/`PeelTransfer` 中存在**致命空真与真整数证伪漏洞**，且在 `17`（定理 III）与 `18`（§19 双筛对偶）中被本队直接给出**严格升级定理**（入账 [IP-39](../obstructions/20261226-lXiaoSel1-二维Selberg32锁与Schatten4及八路五比四壁垒.md)）。

---

## 一、`20-li-liu-operator-corollaries` 核读：依赖分层、Lean `Task05`/`PeelTransfer B=0` 漏洞与 `w_evil` 解剖

该目录为 33 页五部曲专论 + Part I Lean 4.36.0 + 6 道 480 分社区任务。按标准同行评审数学口径，全篇定理严格分为四层（**Tier U** 无条件 ZFC/$\mathbb F_q[T]$、**Tier C1** 标准 $\mathrm{GL}(1)$-GRH/$\zeta$-RH、**Tier C2** 强于哥猜的开放猜想 `RC_D`、**Tier C3** 实质依赖未审预印本 `383/386/Result 002`）：

| 定理组 | 核心内容 | 真实依赖层 | 纸面证明 | 可复用性与局限 |
|---|---|---|---|---|
| **Thm 5.1**（Part I） | $H_0^1(I)$ 区间偏差至迹范数转移：$\|B_\nu\|_2\ll d$, $\|B_\nu\|_1\ll d(1+\log(V/d))$（交替原子 Toeplitz 余弦特征向量精确锐度 `< 1e-12`） | **Tier U**（转移本身） | **严格无缺陷** | **Tier A 可直接回收**：把标量区间误差无损升级为 $H_0^1(I)$ 迹范数（本身不破 $w_-$） |
| **Thm 10.1**（Part II） | 25 行自洽证明 Yilin Liu（`2611.00788v1`）：$\ge X\exp(-(\log X)^\varepsilon)$ 偶数满足 $\sqrt N\|T_N\|>(\log N)^D$，反证李刘假设 R 与快速假设 S | **Tier C1**（仅标准 GRH，**零未审预印本依赖**） | **严格无缺陷** | **闭合本仓 `SP-14` “未核”标注**（精确 Beta 抵消 $H_{FG}\equiv 0$ + Buchstab $\omega(4.25)-\omega(5.25)=+6.40\times 10^{-5}>0$）；弱假设 S 仍开放 |
| **Thms 2.1, 3.1, 4.1, 7.1, 8.1, 11.1, 13.1, 19.1** | 移位带 Schur $\|T_{N,W}\|\ll S\ell$；仅对偶数成立的对合 $u=1+N$ 消去 $\mathscr D_N$；单侧 Legendre 筛（$2a+z=2$，`12740000/96648561`，4096 格余量 `0.014018301`）；$\mathcal R(w)$ 双侧 $\Omega_\pm(N^{-1/2})$ | **Tier U**（3.1 代数 / 4.1 / 8.1 / 11.1 / 13.1）或 **Tier C1** | **严格无缺陷** | 均不破固定 $N$ 奇偶（Thm 7.1 $\lambda_{\max}(Z_*)>L^{-A}$ 仍被模 $N$ 布尔 `f_bool^{mod 4096}` 击穿；Thm 19.1 对 `Lock 11 S_global` 盲） |
| **Thm 6.1**（Part I 剥离） | $\Lambda=C_Y+U_Y$（$Y=N^{1/3}$）剥离短除数至 $-B_{[U_Y,U_Y]}$ | **Tier C1** | 纸面成立，**Lean 致命漏洞** | 见下文漏洞与 `w_evil` 精确解剖 |
| **Thms 9.1, 14.1–16.1, 17.1, 18.1, 20.1** | `RC_D`（9.1）、大 $q>10^{200}$ 函数域有限截断（14.1）、外幂符号盲性（17.1）、特征 $p$ 通信界（18.1）、椭圆曲线 `abc`/BSD 推论（20.1） | **Tier C2 / U($\mathbb F_q$) / C3** | 18.1/20.1 依赖 `383/386/Result 002` | **严禁按无条件整数结果引用 18.1/20.1** |

### 1.1 Part I Lean 4.36.0 致命空真漏洞（`Task05` & `PeelTransfer B=0` 证伪）
在 `Task05_ShortDivisorAnalyticInput.lean:L10–11, L18, L29`、`CommunityInterfaces.lean:L108–109, L116` 与 `MainAssembly.lean:L137–149`（精确 `tsum` 行 **`L143`**）中，条件收敛的莫比乌斯尾和 `muMoment j (Y+1+n)` 被误用 Mathlib 的无条件（等价于绝对收敛）`HasSum` / `Summable` / `∑'` 编码。因 $\sum_{Y<n\le X}\frac{|\mu(n)|(\log n)^j}{n}\sim\frac{6}{\pi^2}\frac{(\log X)^{j+1}}{j+1}\to+\infty$（素数子集亦违背 $\sum_p 1/p=\infty$），直接引发五重坍缩（复算见 [IP-38](../obstructions/20261225-lXiaoSel1-李刘奇偶投射证伪与高阶Selmer及公开脑洞闭环壁垒.md) §二）：
1. 对一切实数 `C, σ` 有 **`ShortDivisorAnalyticInput C σ ↔ False`**；
2. `theorem_6_1_short_divisor_peeling` 及 `all_six_corollaries` 第 5 合取项全部沦为空真；
3. 480 分 `Task05` 可用 8 行 `exfalso` 漏洞直接通过标准公理审计；
4. `∑' n, muMoment j (T+1+n) = 0` 恒成立；
5. **`PeelTransfer(B=0)` 真整数证伪**：在 `MainAssembly.lean:L143` 将全称量化的 `B` 取 `0`，自动满足 `|0| <= 0 * T^(-σ)` 从而抹去全部 $Y^{-\sigma}$ 莫比乌斯尾项预算，使 `PeelTransfer` 本身在真整数上**为假**（在 $Y=1, N=10{,}000$ 处 $|[C_1,C_1]-\mathfrak S(N)|J||/N=\mathbf{23.4702}\gg 10^{-4}$，超出 `234,701×`；在 $Y=\lfloor N^{1/3}\rfloor$ 处真尾项 $N^{-1/6}\gg N^{-1/3}$）。

**外科修复与其余任务核实**：用 `HasCondSum f t := Filter.Tendsto (fun k => ∑ n ∈ Finset.range k, f n) Filter.atTop (nhds t)` 替换三处 `HasSum`/`Summable`/`∑'`（在 `PeelTransfer` 中显式传极限见证 `∃ t, HasCondSum ... t ∧ |t| ≤ B * T^(-σ)`，在 $j\in\{0,1\}, T=1$ 处真极限唯一为 $-1$，强制 $B\ge 1$，彻底堵死两处漏洞）。另确认 **`Task01, 02, 03, 04, 06` 均良定义无空真**。

### 1.2 修复后 `Thm 6.1` 上的 `w_evil` 精确解剖
在 $Y=\lfloor N^{1/3}\rfloor$ 的 $\Lambda=C_Y+U_Y$ 上，因 $(N/3,2N/3)$ 内全部素数满足 $U_Y(p)\equiv 0$ 且合数对上 $w_{\mathrm{evil}}\equiv 1$，跨 8 组偶数（含 $p^2\mid N$ 的 `900, 1800` 及素数阶乘 `210, 2310`）恒成立精确恒等式：
$$[U_Y, U_Y]^{(w_{\mathrm{evil}})} \;\equiv\; [U_Y, U_Y]^{(\mathrm{true})}\quad(\text{差值 } \mathbf{0.0\times 10^0}), \qquad \Delta[C_Y, C_Y] \;\equiv\; 2\Delta[C_Y, \Lambda] - \Delta[\Lambda, \Lambda].$$
在 $N=4096$ 处，$|\Delta[C_Y,C_Y]|$ 为 $|\Delta[C_Y,\Lambda]|$ 的 **`4.8×`**、$|\Delta[U_Y,\vartheta]|$ 为 **`3.8×`**，证明仅靠长除数块 $[U_Y,U_Y]$ 无法排除 `w_evil`。

---

## 二、`17`、`18` 与 `11` 核读：工具回收、两项严格升级与整数迁移壁垒

详细定理与离线复算见 [IP-39](../obstructions/20261226-lXiaoSel1-二维Selberg32锁与Schatten4及八路五比四壁垒.md) §四及 `tools/spectral/check_wave2_c3_schatten4_and_anon_walls.py`（`Suite 3`）：

1. **`17-small-q-fq-twin-primes-and-goldbach`（固定 $\mathbb F_3[t]$ 掩码 Hankel 与粗糙幺半群）**：
   - **精确版本溯源与笔误抓捕**：`paper/main.tex` 仅含旧版 $3^{-K/15}$，而 `Q^{-11/60}` / $K<\frac35 h+1$ 与 Eqs. `(14.4), (14.8), (14.11), (14.12)` 位于 `MANUSCRIPT.md`；核读抓出 Eq. `(14.8)` 把折叠零化子衰减 $\max(2K-r,r)$ 误印为 $\min(K,r)$。
   - **本队无条件 3 行有限域升级（`IP-39` 定理 M1）**：利用精确有限域函数方程 $|\widehat{\mathbf 1}_{S_h}(\chi)|=3^{(h-s+1)/2}|\widehat{\mathbf 1}_{S_{s-1}}(\chi)|\le 3^{(h+s-1)/2}$，在 **`2 <= s <= h`** 上零 Weil RH 严格击败 `#17` Eq. `(14.4)`（19,900 组精确整数对验真；$s>h$ 在 `(1,3)` 取等并在 `(1,4), (2,8)` 反转；逐点 Weil 施于 $S_{s-1}$ 仅还原 `(14.4)`，进一步突破须靠矩平均），将 `#17` 定理 III **无条件升级**至 **$K<\frac23 h+1$** 与全球峰 **$Q^{-1/5}$**（$K=\lfloor\frac35 h\rfloor$）。
   - **整数迁移与封堵**：横截面正交、酉帧与 HS 迹界可无条件迁至 $\mathbb Z/p^{h+c}\mathbb Z$（未平方 HS 含 $\log^1$、平方 $T_4$ 含 $\log^2$），`(15.7)` 3-块粗糙幺半群恒等式、`(15.8)` 二进壳提取与 Piece 1 素余因子消去（3 重 FL 筛误差指数为 **`7/2` $\tau$**，阈值 $y_A<(3u-1)/4$ 不变）亦逐点可迁至 $\mathbb Z$；但整数 `1+1` 被四重结构障碍（无 Pellet–Hankel、进位毁 $s=1$ MUB、特征 0 $\ker(\log_p)=\{1\}$ 毁 $1+U_r$、对抗全盲）与三重分析墙（`SV-71` 开内部 `0%`、Piece 2-low 依赖特征 3 `(11.1)`、Piece 2-high 在整数上因 **Kim–Sarnak `7/64`** 从 `399411/200000` 爆至 **`210643/100000 > 2`**，达余量的 **`37.14×`**）彻底封死。
2. **`18-thin-prime-and-fixed-q-goldbach-exceptional-sets`（薄素数与例外集）**：
   - **重要口径红旗**：`18/MANUSCRIPT.md:L5` 把 Dirichlet GRH 与有限阶 Dedekind ERH 径称“已证定理”，且定理 V（$t=24695997/200000000=0.123479985$ 与次指数 $\exp(-10^{-10}\sqrt{\log X\log\log X})$）实质依赖未审预印本 `Wang 2612.00686v1`、`Aquila 2611.01316v2` 与伴随 `12`。全部整数素数定理均为例外集平均，对固定偶数 `1+1` 零推进。
   - **可安全回收的无条件组合零件**：**Lemma 17.1**（模 $p$ 整数 Bohr 提升覆盖引理，精确 $\operatorname{rank} M<\lceil 20000 D\rceil$，省去一整阶 $\log D$ 秩因子，代数核心已 Lean 4 证）与 `§24` 无限制阶 ACPP Hölder `(H)` 100% 扎实，可复用于稀疏目标例外集（如 `SV-79` 倍数/平方移位族）；`§18` 3D 复合模 Poisson 准确撞上同源 $X^{5/4}$ 墙。
   - **本队对 `§19` 双筛对偶的锐化升级（`IP-39` 定理 T2）**：把原文孤立的 $M=5$ 四点例升级为全部 $M>2$ 的精确充要 $L^1$ 相变定理 **$r_* = \frac{1}{M-1}$**，配 2 项普适原始见证 $\Phi=P\otimes v-U\otimes v_+$ 与显式 **4 点（秩-3）**对偶族 $Z$（$\alpha U-Mf\in\ker(Z)\implies\operatorname{rank}(Z)\equiv 3$，10 组极端体制精确 `Fraction` 验真），在 $M=\log N$ 处与 `SV-79` 的 $o(H_N)$ 压缩阈值完全统一。
3. **`conditional-reductions/11-rci-hardness-implies-goldbach-and-hl`**：56 条 Lean 4.36.0 定理形式化本身干净（仅标准公理），但作为 `1+1` 路线严格循环（假设非一致 $\mathsf P/\mathrm{poly}$ 区分优势 $o(1/\log N)$ 远强于 RH+GRH+EH），实测 `w_-` 与 `w_evil` 在 $A_N=\mathbf 1_{\mathbb P}(N-m)$ 上命中数完全相同且同时饱和 $\operatorname{adv}\ge g$（奇数 `2311` 给 $g=0$ 安全）；作为障碍下界被本仓 `IP-28..33` 与 `IP-39` 定理 T2 严格覆盖。

---

## 三、`00` 静态 Lean 4.36.0 审计与 `01/02/03/06` 依赖分层及宏观移位墙

1. **`00-all-scales-eps-elliott` 静态 Lean 4.36.0 审计（CLEAN PASS，显式保留仅静态口径）**：
   - 工具链 `leanprover/lean4:v4.36.0`（与本仓一致），仓库许可 `Apache-2.0`，`lakefile.toml` 构建闭包为 `lean/` 下 `378` 文件 + `Audit.lean`（共 **`379`** 个 `.lean` 文件，不含 `CommunityTasks/`）。
   - 经去注释与字符串扫描 **11 个禁用标记**（`sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`）命中 **`0`** 次、`HasSum/False` 空真 **`0`** 次、`UnconditionalMain.lean` 与 `Audit.lean` **`21/21`** 完全匹配；须区分 Thm 6（左右均含 `(Real.log z)^2`）与 Thm 8（仅左侧含 `(Real.log z)^2`，真 Mertens 归一衰减）。*注：本地未执行 `lake build`，属纯静态审计（与远端 CI 记录一致）；工程引入前须本地实编译复核。*
   - **定向正回收（`SV-79 2B-MR` 短窗平均）**：`Community.proved_mrt_short_exp_input` + `proved_coleman_vk_input` 对短窗 $N'\in(N,N+H]$（$H\to\infty$）无条件打破 `w_-`/`w_+` 提供**零离散误差** drop-in 接缝与精确偶-$N'$ 恒等式（但对单固定偶数 $H=1$ 无效，且对 `w_evil` 与 `f_flip^rand` 盲）。
2. **`01/02/03/06`（`elliott-extensions/`）蓝图核查与宏观移位封堵**：
   - 全部 4 个 `VerifyAll.lean` 均系 **8 参数社区收割蓝图**（Lean 内 `0` 条已证主定理）；依赖分层为 **`01` 裂分 Tier 2/3**（Thms A/C1/C2 用已发表 Harcos/Deligne/BV，Thm B 需未审 `Hughes 2612.15815v1`）、**`02` Tier 3**（未审 `Teräväinen 2610.03707v2`）、**`03` Tier 3**（未审 `Hughes` + `Lichtman 2611.28392v1`）、**`06` Tier 3**（未审 `Hughes` + `01`）。
   - **平移 vs 反射的精确宏观移位断层**（复算见 [IP-39](../obstructions/20261226-lXiaoSel1-二维Selberg32锁与Schatten4及八路五比四壁垒.md) `Suite 4`）：平移 $(n,n+h)$（$|h|\le L^B$）经 CS 给出多对数移位 $|\nu|\le L^B$，`03 §6` 主弧计数 $O(|\nu|^2 L^{2A_0})=O(L^{2B+2A_0})$ 在 $X=10^{12}, B=A_0=2$ 为精确 **$L^8=3.398\times 10^{11}$**；而哥德巴赫反射 $(n,N-n)$ 产生宏观移位 $|\nu|=N$，直接把主弧计数推爆至 **$N^2 L^4=5.829\times 10^{29}>X^2$** 吞没全环面！同时 `01` 反射 $\mathrm{GL}_2$（Ramanujan $\tau(n)$ 实测验证）对 `w_-`/`w_+`/`w_evil`/奇数 $N$ 全盲且有 $L^a\ge L^{0.6366}$ 指数缺口；`02`（次对数）与 `06`（$L^{-0.00346}$ + Miller $\mathrm{GL}_3$ $X^{5/4}$）均无法触及固定 $N$ 的 `1+1`、`CentralChen`、`SV-78` 或 `B22`。

---

## 四、可安全复用清单与引用防火墙总表

| 目录 / 零件 | 是否可安全复用 | 真实前提与隔离红线 | 对应核验证据 |
|---|---|---|---|
| `20` Thm 5.1（$H_0^1$ 迹范数转移）& Thm 13.1 | **可复用（纸面）** | 100% 无条件 ZFC；不破 $w_-$ | `IP-38` `Suite 2` |
| `20` Thm 10.1（反证李刘假设 R & 快速 S） | **可复用（闭合 `SP-14`）** | 仅标准 GL(1)-GRH，零未审预印本依赖 | `IP-38` `Suite 2` |
| `20` Lean `Task05` / `PeelTransfer` | **严禁直接复用（致命漏洞）** | 未修 `HasCondSum` 前 `↔ False` 且 `B=0` 真整数证伪 | `IP-38` `Suite 2` |
| `20` Thms 18.1, 20.1 & `18` Thm V | **严禁作无条件引用** | 依赖未审预印本 `383/386/Result 002` 或 GRH+`Wang`/`Aquila` | 本卡 §§一–二 |
| `18` Lemma 17.1（模 $p$ Bohr 提升）& `§24` `(H)` | **可复用（稀疏例外集）** | 100% 无条件组合件；对单固定 $N$ `1+1` 无直接增益 | `IP-39` `Suite 3` |
| `00` Lean 4.36.0 `379` 文件库（`MRT` + `ColemanVK`） | **可定向复用（仅短窗平均）** | Apache-2.0，静态 0 漏洞（引入前须本地 `lake build`）；$H=1$ 与 `w_evil` 失效 | `IP-39` `Suite 4` |
| `17` §14–15、`11` `RCI`、`01/02/03/06` | **不可用于固定 $N$ 整数 `1+1`** | 分别受特征 3/Kim–Sarnak `37.14×`、循环假设、宏观移位 $|\nu|=N$ 封堵 | `IP-39` `Suites 3–4` |

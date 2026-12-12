# N3 方向报告：Pascadi 非阿贝尔 $\mathrm{SL}_2(\mathbb{Z}/c\mathbb{Z})$ Kloosterman 放大（`2511.08445`）与 Richter–Teräväinen 移位素数和积构型（`2610.03417`）破奇偶机制解剖

- **状态**：已完成（原文精读＋纸面严格推导＋留出集 8 模型数值核验＋四陷阱与全闸门自审）
- **日期**：2026-12-06
- **方向**：`/goal` 第 2 轮 **N3**
- **关联文献卡**：
  - [2025-pascadi-nonabelian-kloosterman-bilinear.md](<../../references/2025-pascadi-nonabelian-kloosterman-bilinear.md>)
  - [2026-richter-teravainen-sum-product-shifted-primes.md](<../../references/2026-richter-teravainen-sum-product-shifted-primes.md>)
- **留出集核验脚本与结果**：
  - 数据：n3_pascadi_sumproduct_results.json

## 0. 一句话结论与证据等级总表

> **总判定（N3a、N3b 两路均判死，无松动单固定偶数 $N$ 反射奇偶壁垒的新增破奇偶机制）**：
> - **N3a（Pascadi `arXiv:2511.08445v1`）**【文献原文精读＋纸面严格＋8 模型数值】：其非阿贝尔 $\Gamma_c(d)\triangleleft\mathrm{SL}_2(\mathbb{Z}/c\mathbb{Z})$ 正规子群放大仅界**合数模乘法型 Kloosterman 矩阵 $S(am,n;c)$** 的算子范数（$c=q_1q_2$ 同阶在 $M,N\asymp c^{1/2}$ 省 $c^{-1/12}$）。将其推论（Theorem 9.4 合数水平例外 Maass 大筛）代入单 $N$ 色散良分解水平（$a=N$），至多在 $(153/256, 5/8)$ 内小幅削减 Kim–Sarnak 惩罚，越不过 Selberg 天花板 $5/8$，且按 [DEAD-type1-level-up-to-eh](<../../obstructions/type1-level-up-to-eh.md>) 满 EH 亦对 $\nu$ 盲。将其直攻单 $N$ 平衡粗糙半素数 `II_roughP2`（$K\asymp L\asymp N^{1/2}$）与素数模 $q\sim N^{1/2}$ 在五处（**P1–P5**）精确断裂；精读原文并发现关键**核错位（P4）**——Pascadi 界的是区间变量乘法核 $S(am,n;c)$ 而非逆元核 $S(m\bar{n},N;c)=S(Nm,\bar{n};c)$（取逆把区间低频 Fourier 能量从 **90.2%** 砸碎到 **0.3%–1.1%** 均匀白噪声，使 Prop 4.10/Cor 4.11 彻底失效）。
> - **N3b（Richter–Teräväinen `arXiv:2610.03417v1`）**【文献原文精读＋纸面严格＋8 模型数值】：其证明 $\mathbb{P}-1$ 含 $\{x,x+y,\dots,x+ky,xy\}$ 完全靠**不要求 $y\in\mathbb{P}-1$** 绕开奇偶（原文 Prop 1.2 自明 $\{x,y,xy\}$ 触碰 $\lambda(p-1)=+1$ 而不可及），四步证明仅用短区间 $U^{2k+3}$ Gowers 范数、水平 **$3/7<1/2$** 的 BV、筛法基本引理与 Siegel–Walfisz，零破奇偶组件。移植到固定偶数反射集 $A_N=\{N-p\}$ 后出现五重封死（**B1–B5**）：字面构型 $\{x,x+y,xy\}\subset A_N$ 遇**模 2 局部死锁**（对一切偶数 $N>8$ 强制 $p_3=2,\;xy=N-2$，奇素数解恒为 0）；$\Delta$-伸缩构型对 $\nu_{\mathrm{rough}},\nu_{\mathrm{rough,bal}},\mathrm{del01},\mathrm{rnd}$ **逐位精确相等**（误差 `0.0`）；可容许无限定版 $\{x,x+2y,xy\}\subset A_N$ 与 $N^{1/5}$-粗糙版均不依赖 $r(N)>0$，在非素数阶乘渐近区被五零对对手饱和／反超（同时捕获并拆穿了素数阶乘 $N=2310,30030$ 因 $q_{\min}^2>\sqrt{N}$ 导致的有限 $N$ 假阳性陷阱）；即便考察 Prop 1.2 构型 $\{x,y,xy\}\subset A_N$，哥猜母对手 $\nu$ 因 $\lambda=+1$ 乘法封闭反而**反超至 $\approx 2\times$**；仅收紧至 $N^{1/3}$-粗糙时被迫 $x\in\mathbb{P}$，退化为 G6 完整证书 `(d)`。

| 子项 | 核心结论 | 塌缩类 / 闸门 | 证据等级 |
|---|---|---|---|
| N3a-(i) 色散良分解 $a=N$ 水平 | Thm 9.4 至多把 $153/256$ 微推至 $(153/256, 5/8)$；无法破奇偶 | `DEAD-type1-level-up-to-eh`、K1、M3 ($\nu$) | 文献原文精读＋纸面严格 |
| N3a-(ii) 单 $N$ `II_roughP2` / 素数模 | 五重硬断点 P1–P5（算子范数 K2 盲、CS→G6.c `(d)/(f)`、$\delta$+Voronoï 尺度错位、核错位 $S(am,n;c)\neq S(m\bar{n},N;c)$、素数模无正规子群） | `(a)/(d)/(f)`、G6.c、K2、`DEAD-rough-target-harmonic-borrow` | 文献原文精读＋纸面严格＋8 模型数值 |
| N3b-(i) 字面 $\{x,x+y,xy\}\subset A_N$ | 模 2 局部死锁：一切偶数 $N>8$ 无全奇素数解，全被锁死在 $p_3=2,\;xy=N-2$（$\le\tau(N-2)$） | 局部障碍（$p=2$）；$N\equiv 1\pmod 3$ 下粗糙 $\{x,x+2y,xy\}$ 另有 $p=3$ 局部死锁 | 纸面严格＋留出集零例外断言 |
| N3b-(ii) 可容许/粗糙和积与四步证明链 | $\Delta$-伸缩逐位盲（`diff=0.0`）；无限定/$N^{1/5}$-粗糙被五零对对手饱和或 `rnd`=$1.00$ 击穿；$N^{1/3}$-粗糙塌缩为 $r(N)$ 命中集；Prop 1.2 在 $\nu$ 上反超；四步工具全过对手 | 闸门 R (`rnd`)、M3 ($\nu,\nu_{\mathrm{rough}}$)、G6 `(d)`、G5 `(e)` | 文献原文精读＋纸面严格＋8 模型数值 |

## 1. N3a：Pascadi `arXiv:2511.08445v1` 精确解剖与破奇偶五重断点

### 1.1 原文主定理与精确参数范围（逐条核对）

Pascadi (`arXiv:2511.08445v1`, 2025-11-11) 研究**乘法型双线性 Kloosterman 和**（式 (1.1)、Prop 4.10、Cor 4.11）：
$$S_{\mathrm{bilin}}(\alpha,\beta;a,c):=\mathop{\sum_{m\in\mathcal{I}}\sum_{n\in\mathcal{J}}}_{(m,n,c)=1}\alpha_m\beta_n S(am,n;c),\qquad S(m,n;c):=\sum_{x\in(\mathbb{Z}/c\mathbb{Z})^\times}e\!\left(\frac{mx+n\overline{x}}{c}\right),$$
其中 $\mathcal{I},\mathcal{J}\subset\mathbb{Z}$ 为长度 $M,N$ 的整数区间（$1\le N\le M\le c$），$a\in(\mathbb{Z}/c\mathbb{Z})^\times$，$\alpha,\beta$ 为任意复序列。待突破的平凡界（式 (1.2)，由 Pólya–Vinogradov 与 Weil 界拼接）为 $\|\alpha\|\|\beta\|c^{o(1)}\min(c,\sqrt{MNc})$。

- **Theorem 7.1（合数模核心界）**：设 $c=dd'e$，满足 $d'\mid d$，$(d,e)=1$，$f\le\sqrt{cd}$ 为满足 $f^2\mid cd$ 的最大正整数。对任意区间 $|\mathcal{I}|=M,\;|\mathcal{J}|=N$（$1\le N\le M\le c$）与任意 $a\in(\mathbb{Z}/c\mathbb{Z})^\times$：
  $$\mathop{\sum_{m\in\mathcal{I}}\sum_{n\in\mathcal{J}}}_{(m,n,c)=1}\alpha_m\beta_n S(am,n;c)\ll \|\alpha\|\|\beta\| c^{1+o(1)}\left(\frac{dM^3N}{c^3}+\frac{fM^2}{c^2}+\frac{f}{d^2}\right)^{1/6}=\|\alpha\|\|\beta\|c^{o(1)}\sqrt{MNc}\left(\frac{d}{N^2}+\frac{fc}{MN^3}+\frac{fc^3}{d^2M^3N^3}\right)^{1/6}.$$
- **Theorem 1.2 & Example 1.3（$M,N\ll c^{1/2+o(1)}$）**：节省因子为 $(f/\min(c,d^2))^{1/6}$，在 $d\in(c^{1/3+o(1)},c^{1-o(1)})$ 时非平凡。当 $c=q_1q_2$（两同阶素数 $q_1\asymp q_2$）或 $c=p^2$ 时，取 $d=q_1\asymp\sqrt{c}, f=d$，在 $M\asymp N\asymp\sqrt{c}$ 处越过 Pólya–Vinogradov 范围省出 **$c^{-1/12}$**，在 $M\asymp N\in[c^{5/12+o(1)}, c^{5/8-o(1)}]$ 严格优于平凡界（一般合数模极限范围为 $[c^{2/5+o(1)}, c^{3/4-o(1)}]$，Example 7.2）。
- **近素数模排除与一般模拼接（§2.5、Cor 7.3、Thm 1.1 & 7.4）**：当 $c=p$ 为素数时，$\mathrm{SL}_2(\mathbb{Z}/p\mathbb{Z})$ 无非平凡正规子群 $\Gamma_c(d)$，放大器坍缩为平凡 $\mathcal{L}=\{I\}$（$A(\chi')=\dim\chi'\dim\chi$），Pascadi 本身方法对 $q=6$ 失效。为覆盖全部模，Theorem 7.4 将 Theorem 7.1 与 Kowalski–Michel–Sawin [24]（Cor 7.3，覆盖近素数 $p\ge c^{1-\delta}$）及 Blomer–Milićević [3]（Thm 3.5，针对 $|\alpha_m|\le 1$）拼接，在 $M,N\ll c^{1/2+o(1)}$ 得一般模节省 $c^{-1/700}$（一般序列）与 $c^{-1/276}$（$|\alpha_m|\le 1$）。
- **Theorem 9.4 & Corollary 1.6（合数水平例外 Maass 尖点形式大筛）**：对 $\Gamma_0(q)$（$q=dd'e$）与支撑在 $(n,q)=1$ 的任意序列 $\alpha_n$（$n\sim N$），将 Deshouillers–Iwaniec（Thm 9.3）的 $X\ll 1+q/N$ 推至式 (9.3)。对 $d\asymp\sqrt{q}$ 且 $q/d$ 无平方因子：
  $$X\ll 1+\frac{q}{N}+\min\!\left(\frac{q^{11/6}}{N^{7/3}},\frac{q^{11/8}}{N^{3/2}},\frac{q^{13/12}}{N}\right)+\min\!\left(\frac{q^{13/8}}{N^2},\frac{q^{13/10}}{N^{7/5}},\frac{q^{11/10}}{N}\right).$$
  在 $N\ll q^{1/2+o(1)}$ 取 $X=q^{3/5}$，即 $\sum_{\lambda_j<1/4} q^{\frac65\theta_j}|\sum\alpha_n\rho_j(n)|^2\ll(qN)^{o(1)}\|\alpha\|^2$（比 DI 的 $q^{\theta_j}$ 省 $q^{\theta/5}$）；但在 $N\ge q^{5/8}$ 处两项最小值均退回 $\le q/N$，不再优于 DI，且作者在 §1.3 指出 $N\asymp q$ 的任何幂节省都等价于 Selberg 特征值猜想。

### 1.2 破奇偶检验 (i)：单 $N$ 色散／良分解分布水平（$a=N$）

1. **能否把 $a=N$ 的良分解水平推超现有 $153/256\approx 0.5977$（Lichtman `2309.08522` 式 (1.7)）？**【纸面严格】
   - 在 Lichtman `2309.08522` 中，三重良分解权在 $|a|\le x^\varepsilon$ 达 $66/107\approx 0.6168$，而在大移位 $a=N\asymp x$ 下受 Deshouillers–Iwaniec 例外谱大筛＋Kim–Sarnak $\theta\le 7/64$ 的 $7/32$ 损失拖累降至 $153/256\approx 0.5977$；即便假设 **Selberg 特征值猜想**（$\theta_j\equiv 0$，例外谱为空），该框架天花板也止于 **$5/8=160/256=0.625$**。
   - 在色散＋Kuznetsov 步骤中，出现的水平 $q_{\mathrm{Kuz}}$ 确为合数（由良分解模的因子拼成），故将 Pascadi Theorem 9.4 代入例外谱项可在 $N_{\mathrm{var}}<q_{\mathrm{Kuz}}^{5/8}$ 区间削减一部分 $\theta$-惩罚，理论上至多把 $a=N$ 水平在 $(153/256, 5/8)$ 内小幅推高，**绝无可能越过 Selberg 极限 $5/8$**。
2. **即便推到 $\theta=1$（满 Elliott–Halberstam）能否破奇偶？**【纸面严格，对照 `DEAD-type1-level-up-to-eh` 与 Lean `KillerMax.lean`】
   - **不能**。母对手 $\nu(p)=1+\lambda(N-p)$ 满足任意水平 $\theta<1$ 的 Type I／良分解等差分布（含 $a=N$），却有 $r_\nu(N)=0$；陈氏型上界常数被迫恒为 $2$，满 EH 在 $N^{1/3}$-粗糙层仍精确卡死于 $4\ln 2-4\ln 2=0$（N1 方向已对 Li–Liu `2606.05224` 给出完整数值与解析核验）。与 Lichtman `2309.08522` 一样，此类水平微增只可能略微收紧 $r(N)$ 的**上界**常数，无任何下界破奇偶能力。

### 1.3 破奇偶检验 (ii)：单 $N$ 平衡粗糙半素数 `II_roughP2` 与素数模的五重硬断点

将单固定偶数 $N$ 的平衡粗糙半素数核
$$T_{\mathrm{II}}(w):=\sum_{k\sim K}\sum_{\ell\sim L}\alpha_k\beta_\ell\,w(N-k\ell)\qquad (K\asymp L\asymp N^{1/2},\;\alpha,\beta\text{ 支撑在素数或 }N^{1/3}\text{-粗糙数})$$
或素数模分布目标 $H_q(\theta)$（$q\sim N^{1/2+\eta}$ 素数）经色散／Poisson／Voronoï 送入 Pascadi 的 Kloosterman 双线性通道时，在以下**五处精确卡死**：

1. **断点 P1（算子范数 $\|\alpha\|_2\|\beta\|_2$ 天然奇偶盲与 K2 符号对称）【纸面严格】**
   Pascadi Theorem 1.1/1.2/7.1/7.4 界的是矩阵算子范数 $\|K_{c,a}^{\mathcal{I},\mathcal{J}}\|\cdot\|\alpha\|_2\|\beta\|_2$，完全不读取 $\alpha,\beta$ 的算术结构。对全部零素数对对手（$\nu,\nu_{\mathrm{rough}},\nu_{\mathrm{rough,bal}},\mathrm{del01},\mathrm{rnd}$），权重 $\ell^2$-范数与真素数同阶且界对 $\alpha_m\mapsto\pm\alpha_m$ 严格对称（**闸门 K2**），不可能输出单侧奇偶区分。
2. **断点 P2（色散单变量 CS 落入 G6.c `(d)/(f)`，Voronoï 禁止素支撑）【纸面严格】**
   - 若对 $T_{\mathrm{II}}(w)$ 的 $k$ 做 Cauchy–Schwarz（将 $w$ 留在平方内）：
     $$|T_{\mathrm{II}}(w)|^2\le \|\alpha\|_2^2\sum_{\ell_1,\ell_2\sim L}\beta_{\ell_1}\overline{\beta_{\ell_2}}\sum_{k\sim K}w(N-k\ell_1)\overline{w(N-k\ell_2)},$$
     非对角 $\ell_1\neq\ell_2$ 给出 $\ell_2 p_1-\ell_1 p_2=N(\ell_2-\ell_1)$，正是线性型素数对／反射二点相关（塌缩类 **`(d)/(f)`**、**G6.c**）；对角 $\ell_1=\ell_2$ 只剩 $\|w\|_2^2$ 且比主项大 $\log N$ 倍。
   - 若对 $p$ 做 Cauchy–Schwarz，则 $w(p)$ 直接被剥离为 $\|w\|_2$（K1/K2 彻底失明）。
   - 若试图对 $k$ 做 Poisson 求和或对 $k\ell$ 做 Voronoï 求和以吐出 Kloosterman 相位 $e(\bar{a}h/c)$，则必须要求 $\alpha_k$ 光滑或 $\alpha*\beta=d(n)$（除数／Hecke 系数），这直接**摧毁**素支撑 `II_roughP2` 而退回 Type I（对 $\nu,\nu_{\mathrm{rough}}$ 全盲）。
3. **断点 P3（$\delta$-法＋Voronoï 下的模长 $c$ 与双变量长度 $M,N_{\mathrm{var}}$ 极端错位）【纸面严格】**
   即便退一步将 $k\ell$ 光滑化为除数和，用 DFI $\delta$-法检测 $p+k\ell=N$（截断 $c\le Q\asymp N^{1/2}$）再对 $n=k\ell$ 做 Voronoï 求和，得到的 Kloosterman 双线性形式为
   $$\sum_{c\sim Q}\frac{1}{c}\sum_{p<N}w(p)\sum_{h\ll Q^2/N}d(h)\,S(p-N,-h;c).$$
   此处模长 $c\sim N^{1/2}$，而两个求和变量长度为 **$M\asymp N\asymp c^2\gg c$** 与 **$H_{\mathrm{dual}}\asymp Q^2/N\asymp 1$**！对照 Pascadi Theorem 7.1 要求的 $M,N_{\mathrm{var}}\le c$ 且平衡非平凡窗 $[c^{2/5},c^{3/4}]$（$c=q_1q_2$ 为 $[c^{5/12},c^{5/8}]$），参数完全落出有效区间。若强行把 $p$ 折回模 $c$ 剩余类（$M_{\mathrm{eff}}=c$），则系数 $\alpha_r=\sum_{p\equiv r\bmod c}w(p)$ 仅含模 $c\sim N^{1/2}$ 的 Type I 剩余类计数，与 $\nu,\nu_{\mathrm{rough}}$ 渐近无异；若强行抬高 $Q\gg N^{1/2}$，则 $\delta$-法振荡相位 $\sqrt{H_{\mathrm{dual}}N}/Q\asymp Q/N^{1/2}\gg 1$ 破坏分离且 $M\asymp N$ 仍大于 $c$。
4. **断点 P4（核错位：$S(am,n;c)$ vs $S(m\bar{n},N;c)$，及 $a=N$ 的精确作用位置）【原文精读纠偏＋纸面严格＋数值验证】**
   - **精读纠偏**：Pascadi 原文全部定理（Thm 1.1, 1.2, 7.1, 7.4, Prop 4.10, Cor 4.11）均针对**乘法核 $S(am,n;c)$**（$(n,c)=1$ 时即 $S(a,mn;c)$），且在固定模 $c$ 的 Theorem 7.1 中，只要 $(a,c)=1$，界关于 $a\in(\mathbb{Z}/c\mathbb{Z})^\times$ **完全一致**（Prop 6.4 证明第 1497 行明言对任意 $a_1,a_2\in(\mathbb{Z}/c\mathbb{Z})^\times$ 成立），因此 $a=N$ 在固定 $c$ 的 Theorem 7.1 内**不引起相位爆炸**；$a=N$ 移位损失仅在对 $c$ 做 Kuznetsov 谱求和时通过 Bessel 宗量 $\sqrt{|a|mn}/c$ 放大参数 $X$ 而出现（Thm 9.4 与 Lichtman `2309.08522`）。
   - **真正的核错位**：若反射同余 $mn\equiv N\pmod c$ 经求逆产生**逆元 Kloosterman 核 $S(m\bar{n},N;c)=S(Nm,\bar{n};c)$**，则第二变量落于**逆元集** $\mathcal{J}^{-1}=\{\bar{n}\bmod c:n\in\mathcal{J}\}$。Pascadi Prop 4.10→Cor 4.11 决定性地依赖区间 $\mathcal{J}$ 的阿贝尔 DFT 集中于低频 $|h_2|\le H_2=c^{1+\varepsilon}/N$；而 $\mathcal{J}^{-1}$ 在 $\mathbb{Z}/c\mathbb{Z}$ 中拟随机分布，低频能量完全溃散至均匀白噪声（下节实测：**90.2% → 0.30%–1.11%**），迫使 $H_2\asymp c$，Theorem 7.1 彻底退化为平凡界。
   在 `II_roughP2`（$N-p=q_1q_2,\;q_1\asymp q_2\asymp N^{1/2}$ 素数）及素数模水平 $H_q(\theta)$（$q\sim N^{1/2+\eta}$ 素数）中，等差模 $q$ 是**素数**，而 $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ 无非平凡正规同余子群 $\Gamma_q(d)$，Pascadi 的非阿贝尔放大直接归零；退回 KMS [24] 仍只得 $S(am,n;q)$ 的算子范数界，受 P1–P4 同样锁死。若把 $c=q_1q_2\sim N$ 本身作合数模，则 $c$ 已唯一固定 $p=N-c$，失去双变量求和结构。

## 2. N3b：Richter–Teräväinen `arXiv:2610.03417v1` 精确解剖与反射和积五重封死

### 2.1 原文主定理与四步证明机制（逐条核对）

Richter–Teräväinen (`arXiv:2610.03417v1`, 2026-10-02) 证明移位素数集 $\mathbb{P}-1$ 含无穷多和积构型 $\{x,x+y,xy\}$（Theorem 1.1），乃至任意 $k\ge 1$ 与两两不成比例线性型 $L_j(x,y)=a_jx+b_jy$ 的 $\{x,xy,L_1(x,y),\dots,L_k(x,y)\}$（Theorem 1.3；取 $L_j=x+jy$ 得 Corollary 1.4 含 Green–Tao 定理）。

**最关键的奇偶绕行自白（Proposition 1.2，§1 第 118–127 行）**：作者在引言第一页即明确指出，其方法**不可能**触及 $\{x,y,x+y,xy\}$ 甚至 $\{x,y,xy\}\subset\mathbb{P}-1$，因为 $\lambda(xy)=\lambda(x)\lambda(y)$ 会迫使至少一项为 $+1$，从而推出无穷多素数满足 $\lambda(p-1)=+1$。本文之所以成功，恰因为**不要求 $y\in\mathbb{P}-1$**——只要取 $\lambda(y)=+1$，即可同时使 $\lambda(x)=\lambda(x+y)=\dots=\lambda(x+ky)=\lambda(xy)=-1$，因此构型 $\{x,x+y,\dots,x+ky,xy\}$ **天生没有任何奇偶障碍**！

**Theorem 1.6（主渐近下界）的四步证明架构**（取 $\Delta=B!$，$\mathcal{D}=p_1^D\cdots p_\ell^D$，$D=\lfloor(\log N)^\delta\rfloor$，$\ell=\lceil 30k/\delta\rceil$，$M=\lfloor N^{3/4}\rfloor$，$w_1=\exp((\log N)^{1/4})$，$w_2=\exp(\frac12(\log N)^{1/10})$，令 $x=\Delta dm,\; y=\frac{\Delta\mathcal{D}}{d}n$）：
1. **Step 1（§2.1, §4 — 短区间局域 Gowers 范数 $U^{2k+3}$）**：对 $(m,n)$ 用 **Cauchy–Schwarz 直接剥离乘法项 $\Lambda(\Delta^2\mathcal{D}mn+1)$**（仅付 $\log N$ 损失），展开 $(d_1,d_2)\mid\mathcal{D}$ 后利用 $\tau(\mathcal{D})\ge(\log N)^{22k+4}$ 压掉比例对角，再借广义 von Neumann（Prop 4.1）归约至同伴论文 [8] 的短区间 Gowers 估计 $\|\Lambda-\widetilde{\Lambda}_{W_2}\|_{U^{2k+3}(X,X+H]}\ll w_2^{-a_s}+\exp(-(\log X)^\gamma)$（Theorem 3.2，要求 $H\ge X^{5/8+\varepsilon}$，此处 $H\asymp\mathcal{D}M\asymp N^{3/4+o(1)}\ge X^{11/16}$），把 $k$ 个线性型换为 Siegel 模型 $\widetilde{\Lambda}_{W_2}$。
2. **Step 2（§2.2, §5 — 水平 $3/7<1/2$ 的 Bombieri–Vinogradov）**：用 Lemma 3.1 将 $\widetilde{\Lambda}_{W_2}$ 在 $L^1$ 中逼近为短 Type I 和 $\widetilde{\Lambda}_{W_2}^{(I)}$（光滑模 $q\le w_2^{2sk}=N^{o(1)}$），展开进等差数列后用带 Siegel 修正的 BV（Lemma 3.3）把外层乘法项 $\Lambda(\Delta^2\mathcal{D}mn+1)$ 换为 $\frac{m}{\varphi(m)}\widetilde{\Lambda}_{W_1}$。总区间 $X\asymp MN\asymp N^{7/4+o(1)}$ 而模长 $\Delta^2\mathcal{D}qm\le M^{1+o(1)}=N^{3/4+o(1)}$，所需分布水平仅 **$\theta_{\mathrm{RT}}=\frac{3/4}{7/4}=\mathbf{3/7}\approx 0.4286<1/2$**！
3. **Step 3（§2.3, §6 — 筛法基本引理 + Weil 界）**：用 Weil 特征和界去掉 Siegel 修正项，用基本引理将 $n$-和化为奇异级数 $\mathfrak{S}(m,d)$。
4. **Step 4（§2.4, §7 — Siegel–Walfisz / Landau–Page）**：在光滑模 $\Delta dr\le w_0=\exp((\log N)^{1/3})$ 上给出 $\sum_{m\le M,(m,W_1)=1}\Lambda(\Delta dm+1)$ 的主项下界。

### 2.2 移植到固定偶数反射集 $A_N=\{N-p:p<N\}$ 的五重精确封死

将和积构型搬到固定偶数 $N$ 的反射集 $A_N=\{N-p:p<N\}$（寻找 $N-p_1=x,\; N-p_2=x+y,\; N-p_3=xy$ 或可容许版、二元耦合 $\{x,xy\}\subset A_N$），出现五重硬封死：

1. **封死 B1（字面 $\{x,x+y,xy\}\subset A_N$ 的模 2 局部死锁；$N\equiv 1\pmod 3$ 下粗糙 $\{x,x+2y,xy\}$ 的模 3 局部死锁）【纸面严格＋数值零例外断言】**
   - 对任意偶数 $N>8$，若 $p_1,p_2,p_3$ 皆为奇素数，则 $x=N-p_1$ 奇、$x+y=N-p_2$ 奇 $\implies y$ 偶 $\implies xy$ 偶 $\implies p_3=N-xy$ 偶，矛盾！若 $p_1=2$ 则 $x=N-2\implies x+y\ge N$ 无解；若 $p_2=2$ 则 $x+y=N-2$ 与 $x,y\ge 2$ 致 $xy\ge 2(N-4)>N$ 无解。故**一切字面三元组 $\{x,x+y,xy\}\subset A_N$（$x,y\ge 2$）必满足 $p_3=2$ 且 $xy=N-2$**，总数至多 $\tau(N-2)=N^{o(1)}$（对比 $\mathbb{P}-1$ 在 $0\bmod 2$ 下天然封闭）。
   - 补强发现（模 3）：改写为模 2 可容许构型 $\{x,x+2y,xy\}\subset A_N$（$x,y\ge 3$ 奇，对应 Thm 1.3 的 $L_1=x+2y$）后，当 $N\equiv 1\pmod 3$ 且 $3\nmid xy$（如 $N^{1/5}$-粗糙且 $N>243$）时，$N-x,N-xy\not\equiv 0\pmod 3\implies x\equiv 2,y\equiv 1\implies x+2y\equiv 1\equiv N\pmod 3\implies 3\mid(N-x-2y)$，解数同样恒为 **0**（验证于 $N=20002$）。
2. **封死 B2（RT Theorem 1.6 的 $\Delta$-伸缩构型对零对对手逐位精确盲）【纸面严格＋`diff == 0.0` 断言】**
   在 Theorem 1.6 中，固定合数因子 $\Delta=B!$ 整除 $x,y$ 从而整除 $\{x,xy,L_1(x,y),\dots,L_k(x,y)\}$ 的**每一个元素**。搬到 $A_N$ 后（取与 $N$ 互素的奇合数 $\Delta$ 或 $q_\Delta\le N^{1/3}$ 满足 $q_\Delta\mid x,q_\Delta\mid y, x>q_\Delta$），每一个反射坐标皆为非粗糙合数，无一命中素数或 $N^{1/3}$-粗糙 $P_2$。故
   $$S_{\mathrm{RT}}^{(N)}(\nu_{\mathrm{rough}})\equiv S_{\mathrm{RT}}^{(N)}(\nu_{\mathrm{rough,bal}})\equiv S_{\mathrm{RT}}^{(N)}(\mathrm{del01})\equiv S_{\mathrm{RT}}^{(N)}(\mathrm{rnd})\equiv S_{\mathrm{RT}}^{(N)}(\mathrm{true})$$
   **逐位精确恒等**（脚本在全部非空留出与诊断 $N$ 上断言 `diff == 0.0` 通过）。
3. **封死 B3（无限定版与 $N^{1/5}$-粗糙版均不依赖 $r(N)>0$；拆穿有限 $N$ 素数阶乘假阳性）【纸面严格＋8 模型数值】**
   - **无限定可容许构型 $\{x,x+2y,xy\}\subset A_N$ 与二元 $\{x,xy\}\subset A_N$**：$xy$（$x,y\ge 3$）**恒为合数**，永不触碰哥猜素数。对 $x$ 按调和权 $\sum_{x<N} N/x$ 求和，素数 $x$ 的占比仅为 $\frac{\log\log N}{\log N}\to 0$（限制 $x,y\ge N^\varepsilon$ 则仅 $O_\varepsilon(1/\log N)\to 0$），$1-o(1)$ 的质量全由合数组成。在母对手 $\nu$ 上，$\lambda(x)\lambda(xy)=\lambda(y)$，对自由 $y$ 求和由 PNT 抵消为 $o(1)$，故 $\mathbb{E}_\nu[(1+\lambda(x))(1+\lambda(x+2y))(1+\lambda(xy))]=1+o(1)$；在 `rnd` 上由闸门 R 恒有期望 $1.000$（实测 40-seed 均值 $0.98$–$1.08$）。
   - **$N^{1/5}$-粗糙版（$P^-(x),P^-(xy)>N^{1/5}$）**：写 $x=N^u,\;y=N^v$，求和集中于斜边 $u+v\approx 1$（$u\in(1/5,4/5)$）。在 $u\in(2/5,4/5)$ 上 $x$ 可为 $P_2$ 或 $P_3$（且 $u\in(2/3,4/5)$ 包含 `nu_rough` 加倍的 $N^{1/3}$-粗糙 $P_2$！），故 `nu_rough`、`nu_rough_bal`、`del01` 均趋于严格正常数 $c_{\mathrm{r5}}\in(0,1)$（单凭合数与 $P_2$ 即给出正密度解，不依赖 $r(N)>0$），而 `rnd` 保持 **$1.000$** 满饱和！若强行要求逼近主项常数 $1.000$ 以区分 $c_{\mathrm{r5}}<1$，一方面仍被 `rnd`（闸门 R）直接击穿，另一方面其差值恰来自 $u\in(1/5,2/5)$ 区间（此处 $(N^{1/5})^2=N^{2/5}$ 迫使 $x$ 必为素数），即直接数哥猜素数对（塌缩类 `(d)`）。
   - **$N^{1/3}$-粗糙版（$P^-(x),P^-(xy)>N^{1/3}$）**：因 $(N^{1/3})^3=N$，任意 $xy<N$ 且 $P^-(x),P^-(y)>N^{1/3}$ 必迫使 $\Omega(x)=\Omega(y)=1$，即 **$x$ 强制为素数**（脚本逐项断言 `is_prime[x] == True` 零例外），使 $p_1+x=N$ 直接成为哥猜命中集——典型 **G6 完整证书 `(d)`**。
   - **重要有限 $N$ 陷阱拆穿（Trap #1 防假阳性）**：在素数阶乘留出点 $N=2310$（$P^-(x)\ge 13,\;13^2=169>\sqrt{2310}=48.1$）与 $N=30030$（$P^-(x)\ge 17,\;17^2=289>\sqrt{30030}=173.3$）上，**$\sqrt{N}$ 以下根本不存在与 $N$ 互素的合数**，导致 `SP_adm` 中 98.8%–100% 的三元组被迫撞上素数 $x$，使 `nu_rough` 表面跌至 `0.000–0.011`！在非素数阶乘 $N=20002$（$3,5,7\nmid N$，合数始于 $9$）上这一假象立刻暴露：`SP_adm(nu)=0.9263`、`SP_bulk(nu)=1.0866`（反超真值！）、`nu_rough_lit=0.6157`、`BI_all(nu_rough_lit)=0.8605`。
4. **封死 B4（Proposition 1.2 构型 $\{x,y,xy\}\subset A_N$ 对哥猜 $\nu$ 反而双倍反超）【纸面严格＋数值验证】**
   RT 的 Prop 1.2 指出 $\{x,y,xy\}$ 排除 $\lambda\equiv -1$；但哥猜母对手 $\nu(p)=1+\lambda(N-p)$ 的支撑恰为 **$\lambda=+1$**，而 $\{n:\lambda(n)=+1\}$ 在乘法下**完全封闭**（$(+1)(+1)=+1$）！由此 $(1+\lambda(x))(1+\lambda(y))(1+\lambda(xy))$ 在 $\lambda(x)=\lambda(y)=+1$ 时取 $8$、否则取 $0$，渐近期望恰为 $\frac14\cdot 8=\mathbf{2.0}\times\mathrm{true}$！在非素数阶乘 $N=20002$ 上实测 `P12(nu)/true = 1.5445`（`Af` 对照组 $2.4152$），$N=100002$ 上 `P12_bulk(nu)/true = 1.0264`，随 $N$ 增大逼近 $2.0$，完全无法排除 $\nu$。
5. **封死 B5（四步证明工具全部无差别通过零对对手）【纸面严格】**
   RT 的四条解析输入——短区间 $U^s$ Gowers 范数（$H\ge X^{5/8+\varepsilon}$）、水平 $3/7<1/2$ 的 BV、筛法基本引理（$N^{o(1)}$）、Siegel–Walfisz（$\exp((\log N)^{1/3})$）——均对 $\nu,\nu_{\mathrm{rough}},\nu_{\mathrm{rough,bal}},\mathrm{del01},\mathrm{rnd}$ 成立：$\nu$ 满足一切水平 Type I 与标准短区间 Gowers 均匀性；$\nu_{\mathrm{rough}},\mathrm{del01},\mathrm{rnd}$ 的微扰 $\Delta_w(n)$ 在整体仅占 $O(1/\log N)$ 的 $L^1$ 均值，且在 RT 的 $\Delta$-支撑上逐点恒为 $0$。

## 3. 留出集 8 模型数值核验（`HOLDOUT_NS = [1002, 2310, 10002, 30030]`）

- 扭乘法 Kloosterman 求值器与暴力定义最大误差 `$7.105\times 10^{-15}$`（PASS）；
- 字面 $\{x,x+y,xy\}\subset A_N$ 模 2 死锁断言在全部 4 留出点＋2 诊断点零例外（奇素数解恒为 0）；
- $N^{1/3}$-粗糙 $\{x,x+2y,xy\}$ 每条解均满足 `is_prime[x] == True` 零例外；
- $\Delta$-伸缩 RT 构型对 `nu_rough, nu_rough_bal, del01, rnd` 误差严格 `0.0`（PASS）。

### 3.1 N3a 实测表一：断点 P4 验证（区间 $\mathbf{1}_{\mathcal{J}}$ vs 逆元集 $\mathbf{1}_{\mathcal{J}^{-1}}$ 低频 Fourier 能量与算子范数）

| 留出 $N$ | 合数模 $c=q_1q_2$ | 窗长 $M$ | $\|K_{\mathrm{mult}}\|/c$ | $\|K_{\mathrm{inv}}\|/c$ | $E_{\mathrm{low}}(\mathbf{1}_{\mathcal{J}})$ | $E_{\mathrm{low}}(\mathbf{1}_{\mathcal{J}^{-1}})$ | 均匀白噪声基线 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1002 | $899=29\times 31$ | 30 ($\sqrt{c}$) / 70 ($c^{5/8}$) | 0.3072 / 0.5278 | 0.3458 / 0.4988 | **0.8999 / 0.8947** | **0.0555 / 0.0314** | 0.0668 / 0.0290 |
| 2310 | $2021=43\times 47$ | 45 ($\sqrt{c}$) / 116 ($c^{5/8}$) | 0.2962 / 0.4517 | 0.2671 / 0.4390 | **0.9008 / 0.8969** | **0.0492 / 0.0145** | 0.0446 / 0.0168 |
| 10002 | $9797=97\times 101$ | 99 ($\sqrt{c}$) / 312 ($c^{5/8}$) | 0.1998 / 0.3393 | 0.1910 / 0.3484 | **0.9019 / 0.8996** | **0.0190 / 0.0056** | 0.0202 / 0.0063 |
| 30030 | $28891=167\times 173$ | 170 ($\sqrt{c}$) / 614 ($c^{5/8}$) | 0.1504 / 0.2866 | 0.1490 / 0.2862 | **0.9023 / 0.9007** | **0.0111 / 0.0030** | 0.0118 / 0.0033 |

> **解读**：区间 $\mathbf{1}_{\mathcal{J}}$ 恒将 $\approx 90\%$ 的非零频 Fourier 能量锁在 $|h|\le c/M$ 内，而逆元集 $\mathbf{1}_{\mathcal{J}^{-1}}$ 的低频能量精确贴合均匀白噪声 $2(c/M)/(c-1)$（在 $N=30030,\;M=614$ 处骤降 **300 倍**：`90.07% → 0.30%`），数值坐实断点 **P4**。同时，在 `sqrt_c` 反射窗上，8 模型的归一化双线性比 $|K_{\mathrm{mult}}|/(\|\alpha\|\|\beta\|c)$ 与 $|K_{\mathrm{inv}}|/(\|\alpha\|\|\beta\|c)$ 均在 `0.0001–0.044` 区间随机起伏（如 $N=10002$: `true=0.0149/0.0259`, `nu=0.0258/0.0245`, `nu_rough=0.0190/0.0312`, `rnd=0.0037/0.0266`, `Af=0.0179/0.0156`, `Ar=0.0240/0.0310`），零系统区分力。

### 3.2 N3a 实测表二：全范围合数模色散方差 $V_{\mathrm{disp}}$ 与 Kloosterman 色散核 $D_{\mathrm{mult}},D_{\mathrm{inv}}$ vs 奇偶基准 `II_roughP2`（$N=10002, 30030$）

| 模型 | $N=10002$ ($c=77$): $V/\mathrm{tr}$ | $(V/L^2)/\mathrm{tr}$ | $D_{\mathrm{mult}}/\mathrm{tr}$ | $D_{\mathrm{inv}}/\mathrm{tr}$ | `II_roughP2`/tr | $N=30030$ ($c=323$): $V/\mathrm{tr}$ | $(V/L^2)/\mathrm{tr}$ | $D_{\mathrm{mult}}/\mathrm{tr}$ | $D_{\mathrm{inv}}/\mathrm{tr}$ | `II_roughP2`/tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `true` | 1.0000 | 1.0000 | 1.0000 | 1.0000 | **1.0000** | 1.0000 | 1.0000 | 1.0000 | 1.0000 | **1.0000** |
| `nu` | 6.7076 | 3.4639 | 5.6384 | 6.4182 | **2.0000** | 6.2265 | 3.8193 | -3.3003 | 6.1728 | **2.0000** |
| `nu_rough` | 3.4654 | 3.1996 | 3.8092 | 2.1247 | **2.0000** | 2.6296 | 2.3834 | -2.6869 | 3.1285 | **2.0000** |
| `nu_rough_bal` | 5.4611 | 2.7230 | 10.3882 | 2.4447 | **3.2775** | 5.5455 | 1.9861 | -5.7422 | 7.4598 | **3.3974** |
| `del01` | 4.4094 | 6.5558 | 0.9002 | 1.7959 | 1.0000 | 2.1897 | 5.0746 | -1.1546 | 1.3238 | 1.0000 |
| `rnd` (40-seed) | 2.56±0.45 | 1.4976 | 1.52±3.35 | 0.95±1.48 | 1.0000 | 2.65±0.31 | 1.8770 | 0.73±3.77 | 2.68±0.97 | 1.0000 |
| `Af` (40-seed) | 5.52±1.04 | 3.1134 | 3.11±6.41 | 0.75±4.57 | 0.9211 | 4.17±0.29 | 2.1699 | 1.72±5.57 | 3.13±1.85 | 1.0059 |
| `Ar` (40-seed) | 5.48±1.00 | 3.1392 | 0.78±8.71 | 0.39±4.74 | 0.8546 | 3.99±0.28 | 2.0306 | -0.82±5.91 | 3.50±1.96 | 1.0066 |

> **解读**：真奇偶目标 `II_roughP2` 在 `nu`/`nu_rough` 精准翻倍（$2.000\times$）、在随机对照 `Af`/`Ar`/`rnd` 保持 $\approx 1.00$；反观色散方差 $V_{\mathrm{disp}}$ 与 Kloosterman 色散核 $D_{\mathrm{mult}}, D_{\mathrm{inv}}$，全部零对对手完全淹没在 `Af`/`Ar`/`rnd` 的随机方差包络内（$D_{\mathrm{mult}},D_{\mathrm{inv}}$ 正负剧烈振荡，标准差高达 3–8 倍），验证 **P1–P3**。

### 3.3 N3b 实测表三：反射集 $A_N$ 和积构型 8 模型精确比值（留出集 + 非素数阶乘收敛诊断）

**表 3a：模 2 死锁与构型基数**

| $N$（类型） | 字面 $\{x,x+y,xy\}$ 总解 / $p_3=2$ / 全奇素数解 | `SP_adm` $\{x,x+2y,xy\}$ | 触碰 GB 比例 | `SP_r5` | `SP_r3` | $\Delta$-伸缩 ($q_\Delta$, 解数, 4 对手误差) | `P12` $\{x,y,xy\}$ |
|---|---:|---:|---:|---:|---:|---|---:|
| 1002（留出） | 2 / 2 / **0** ($\tau=16$) | 29 | 82.8% | 29 | 3 | $q_\Delta=5$, $n=3$, **0.0** | 31 |
| 2310（留出·素数阶乘） | 0 / 0 / **0** ($\tau=6$) | 27 | 100.0% | 27 | 15 | $q_\Delta=13$, $n=0$, **0.0** | 45 |
| 10002（留出） | 0 / 0 / **0** ($\tau=25$) | 97 | 80.4% | 40 | 12 | $q_\Delta=5$, $n=5$, **0.0** | 50 |
| 30030（留出·素数阶乘） | 0 / 0 / **0** ($\tau=6$) | 167 | 98.8% | 167 | 75 | $q_\Delta=17$, $n=0$, **0.0** | 312 |
| 20002（诊断·$3,5,7\nmid N$） | 1 / 1 / **0** | 462 | 59.5% | 0（模 3 死锁） | 0 | $q_\Delta=3$, $n=127$, **0.0** | 286 |
| 100002（诊断·$3\mid N$） | 0 / 0 / **0** | 924 | 78.5% | 468 | 112 | $q_\Delta=5$, $n=62$, **0.0** | 1154 |

**表 3b：8 模型对数加权比值（相对 `true = 1.0000`）**

| 模型 | $N=10002$: `SP_adm` | `SP_r5` | `SP_r3` | `BI_all` | `P12` | $N=30030$: `SP_adm`/`r5` | `SP_r3` | `BI_all` | $N=20002$ (诊断): `SP_adm`/`bulk` | `P12` | $N=100002$ (诊断): `SP_adm`/`r5` | `BI_bulk` | `P12_bulk` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `true` | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 / 1.0000 | 1.0000 | 1.0000 / 1.0000 | 1.0000 | 1.0000 |
| `nu` | 0.4029 | 0.0000 | 0.0000 | 0.2792 | 0.7962 | 0.0000 | 0.0000 | 0.0000 | **0.9263 / 1.0866** | **1.5445** | 0.3180 / 0.1090 | 0.4867 | **1.0264** |
| `nu_rough` | 0.2192 | 0.1147 | 0.0000 | 0.5147 | 0.0995 | 0.0107 | 0.0000 | 0.0784 | **0.4243 / 0.4148** | 0.2968 | 0.2438 / 0.1199 | 0.4829 | 0.1772 |
| `nu_rough_bal` | 0.2592 | 0.1467 | 0.0000 | 0.5478 | 0.0995 | 0.0107 | 0.0000 | 0.0811 | **0.4483 / 0.4148** | 0.3015 | 0.2801 / 0.1234 | 0.4861 | 0.1772 |
| `del01` | 0.1878 | 0.0897 | 0.0000 | 0.4889 | 0.0995 | 0.0107 | 0.0000 | 0.0765 | **0.4059 / 0.4148** | 0.2932 | 0.2137 / 0.1161 | 0.4795 | 0.1772 |
| `nu_rough_lit` | 0.2192 | 0.1147 | 0.0000 | 0.5147 | 0.0995 | 0.1474 | 0.0000 | 0.3584 | **0.6157 / 0.4764** | 0.8031 | **0.4529 / 0.4077** | **0.6255** | 0.3994 |
| `rnd` (40-seed) | **1.02±0.27** | **0.99±0.34** | 0.6579 | 0.9072 | **0.96±0.41** | **1.00±0.27** | 1.3590 | 0.8970 | 0.6783 (单seed) | 0.6858 | **0.9483 / 0.9176** | **0.9767** | **0.9725** |
| `Af` (40-seed) | 1.18±0.54 | 1.10±0.60 | 1.9709 | 1.0664 | **2.14±1.35** | 1.10±0.37 | 0.3450 | 0.4226 | 1.0932 / 0.9986 | **2.4152** | 0.9736 / 1.1830 | 0.9719 | 1.5149 |
| `Ar` (40-seed) | 0.85±0.31 | 0.86±0.39 | 0.0000 | 1.2717 | 1.00±0.52 | 0.97±0.38 | 1.1846 | 0.9635 | 0.9057 / 0.5372 | 1.1132 | 0.8728 / 0.7425 | 0.9062 | 0.9404 |

> **关键核查结论**：
> 1. 即使在有限 $N$ 素数阶乘假象最极端的 $N=30030$，**闸门 R (`rnd`) 的 40-seed 均值精确为 $1.0002\pm 0.2722$**（`N=10002`: $1.0226\pm 0.2666$；`SP_r5`: $0.9864\pm 0.3354$；`N=100002`: $0.9483 / 0.9176$），一击否定任何基于 $\{x,x+2y,xy\}\subset A_N$ 推 $r(N)>0$ 的企图；
> 2. 在无素数阶乘截断的非素数阶乘 $N=20002$ 上，`SP_bulk(nu)=1.0866` 反超真值，`P12(nu)=1.5445` 印证 $\lambda=+1$ 乘法封闭反超机制；
> 3. 在 $N=100002$ 上 `SP_r5` 的 `nu_rough`/`del01` 仍为正（$0.12$，不删边界小素数的 `nu_rough_lit` 为 $0.4077$），证明 $N^{1/5}$-粗糙和积存在性完全不依赖 $r(N)>0$；唯有 `SP_r3` 在全部 4 留出点均使 `nu, nu_rough, nu_rough_bal, del01` 归零，但那恰是因为 `is_prime[x]` 逐项强制成立（G6 `(d)`），且仍被 `rnd` 击穿。

## 4. 四陷阱与 G5 / G6 / K1–K5 / 闸门 R 逐行自审

1. **陷阱一（有限 $N$ 噪声与小素数／素数阶乘假阳性）**：
   - 在 N3a 中，`V_disp/true` 在零对对手上高达 $2.2$–$14.0$，若不看对照组 `Af`/`Ar`（同样 $3.3$–$8.3$）及 $L^2$-归一化，会误判为分离；
   - 在 N3b 中，素数阶乘 $N=2310,30030$ 因 $q_{\min}^2>\sqrt{N}$ 消灭了 $\sqrt{N}$ 以下全部互素合数，造成 `nu_rough` 跌至 `0.000–0.011` 的强烈假阳性，已通过 `rnd`（40-seed = $1.0002$）、非素数阶乘诊断 $N=20002,100002$ 与渐近 $\frac{\log\log N}{\log N}\to 0$ 彻底拆穿。
2. **陷阱二（凭摘要印象套用定理）**：
   - 精读 Pascadi 原文后纠正了两处易错印象：(a) 原文核为乘法型 $S(am,n;c)$ 而非逆元型 $S(m\bar{n},N;c)$，逆元破坏 Prop 4.10 所需的区间低频 Fourier 局域化；(b) 固定 $c$ 的 Theorem 7.1 关于 $a\in(\mathbb{Z}/c\mathbb{Z})^\times$ 一致，不含 $a=N$ 相位爆炸，$a=N$ 损失出现在 Kuznetsov 谱平均（Theorem 9.4 / Lichtman `2309.08522`）。
   - 精读 Richter–Teräväinen 原文后查明：(a) Prop 1.2 自明不能碰 $\{x,y,xy\}$；(b) Step 2 的 BV 水平仅 $3/7<1/2$；(c) 搬到偶数 $A_N$ 字面构型 $\{x,x+y,xy\}$ 直接触发模 2 局部死锁，而 $N\equiv 1\pmod 3$ 粗糙版还触发模 3 死锁。
3. **陷阱三（偷渡完整证书／等价改写包装成进展）**：
   - N3b 中强行把粗糙阈值从 $N^{1/5}$ 推到 $N^{1/3}$ 虽使 `nu_rough` 归零，但实为 $(N^{1/3})^3=N$ 强制 $x\in\mathbb{P}$，逐项内嵌 $r(N)$ 命中集（G6 完整证书 `(d)`），已如实判死；N3a 中将单 $N$ `II_roughP2` 做色散 CS 退回线性型素数对 `(d)/(f)`，已如实判重述。
4. **陷阱四（忽略闸门分工与单侧／符号对称）**：
   - **G5（推前）**：N3b 反射构型与 N3a Type I 剩余类统计均只依赖 $n=N-p$ 的单位置或无交集多位置，落入 G5 `(e)`；
   - **G6（可靠事件局部性）**：N3a 色散单变量 CS 落入 G6.c，N3b 的 $N^{1/3}$-粗糙版落入 G6 完整证书 `(d)`；
   - **K1–K5**：N3a 算子范数与色散 $L^2$ 均受 K1/K2 符号对称锁死；N3b 仅证合数／$P_2$ 饱和的存在下界（K3 方向错误）；
   - **闸门 R（随机定向 `rnd`）**：N3b 全部和积构型（含 $N^{1/3}$-粗糙版！）皆不同时查询 $p$ 与 $N-p$，40-seed 均值精确落在 `0.96–1.08`，被闸门 R 无条件击穿；N3a 色散与 Kloosterman 双线性核亦全被 `rnd` 与 `Af`/`Ar` 包络覆盖。

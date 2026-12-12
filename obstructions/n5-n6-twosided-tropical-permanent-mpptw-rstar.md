# 死路卡：`/goal` 第 3 轮 N5/N6（双侧反射耦合平滑相变、自由概率非交换累积量、热带代数/积和式 R2，与 MPPTW/PW 三线性引擎、Sawin–Shusterman 假设 $R^*$ 极限边界）

- **种类**：反例型＋代价型＋循环型
- **日期**：2026-12-06
- **适用范围声明（重要）**：本卡**仅覆盖**本节 N5/N6 具体构造与检验过的变体——(1) 双侧复相位反射耦合 $Q_N^{(0)}(\theta;w)$、$N^{1/3}$-粗糙延拓 $Q_N^{\mathrm{ext}}$、Fejér/短窗带宽 $H$ 平滑核 $Q_{N,H}$ 与模 $q$ 双侧耦合 $Q_{N,q}^{\mathrm{mod}}$；(2) 互素空间 $\mathcal{H}_N^*$ 上 $(D_w,J_N)$、$M_w$、$H_w(\theta)$ 与 $(D_w,J_N,U_r)$ 的混合词迹与 Voiculescu 自由累积量；(3) 反射–伸缩图 Karp 热带谱半径 $\lambda_{\mathrm{trop}}$、带宽/粗糙/模 $q$ 热带行列式 $\operatorname{tdet}$、模 $q$ 可分与区间分箱矩阵积和式 Permanent（Ryser/Sinkhorn–Bethe）及 $12\times 12$ 反射子图 Hafnian/Loop Hafnian；(4) Matomäki–Pandey–Pliego–Teräväinen–Wang（`arXiv:2610.09567v1`）与 Pliego–Wang（`arXiv:2610.11487v1`）的 Guth–Maynard 三线性分段线性正性引擎及短区间线性相位 $\mu$ 相消向单 $N$ 反射与 `II_roughP2` 的迁移；(5) Sawin–Shusterman（`arXiv:2512.24080v1`）无平方因子模短迹和与“白送完整整数版 Hooley 假设 $R^*_{\mathbb{Z}}$”的条件极限压力测试。**不声称**否定一切非交换算子、一切非多项式组合泛函或一切未来解析数论工具。
- **关联总账条目**：`SP-28`（N5a）、`CS-17`（N5b）、`ZL-32`（N6a）、`FF-04`（N6b）
- **出处**：
  - [N5 报告](<../notes/methods/N5-双向反射自由概率热带代数与积和式R2探索.md>) · N5 脚本（19.088s，全定理 `assert` 通过）
  - [N6 报告](<../notes/methods/N6-2026前沿GuthMaynard三线性正性与SawinShusterman短迹假设R星边界.md>) · N6 脚本（2.982s，全定理 `assert` 通过）
  - 文献卡：[2026-mpptw-short-interval-mobius-guth-maynard.md](<../references/2026-mpptw-short-interval-mobius-guth-maynard.md>) · 2025-sawin-shusterman-short-trace-functions.md

## 一、N5a：双侧反射耦合平滑相变与自由概率非交换累积量

### 不能推出什么
不能推出强哥猜，未能打开闸门 R（`rnd`）与 G6 `(d)` 之间的逃生缝隙。

### 精确死因
1. **点态 $H=0$ 与粗糙延拓二分律**：纯素支撑 $Q_N^{(0)}(\theta;w)\equiv e^{i\theta}r_{w,2}(N)$ 虽 100% 击穿含 40-seed `rnd` 的全部 6 个零对对手，但直接等价于 G6 `(d)`；$N^{1/3}$-粗糙延拓 $Q_N^{\mathrm{ext}}$ 的虚部 $\operatorname{Im}(\pi/2)\equiv r_{w,2}(N)$ 仍为 `(d)`，无相位总和 $Q_N^{\mathrm{ext}}(0)$ 在单位权下被 `nu_rough_bal` **精确零差配平**（`1.0000`），在对数权下被反超至 `1.0303–1.0682`（K1）。
2. **带宽 $H$ 平滑相变与精确 $\Theta(\mathfrak{S}(N)/H)$ 稀释律**：对任意 $h\neq 0$，闸门 R 硬币在邻偶数 $N+2h$ 上严格独立，单点信号按精确公式 $\Delta_{\mathrm{rel}}^{\mathrm{theo}}(H)=\Theta(\mathfrak{S}(N)/H)$ 衰减；到解析可控尺度 $H=\lfloor N/\log N\rfloor$ 时，质量归一 Fejér 核全零对对手塌缩至 `~1.00`，40-seed `rnd` 的 `true_z` 跌入 `[0.37, 1.08]`（O12＋闸门 R）；模 $q$ 双侧耦合精确退化为 Type I 剩余类卷积（`rnd` `true_z` $\in[0.09,0.80]$）。
3. **自由概率 $2\times 2$ 块锁死与混合词二分**：在 $\mathcal{H}_N^*=\mathbb{C}^{\phi(N)}$ 上 $J_N^2=I$ 无不动点，将 $C^*(D_w,J_N)$ 锁死为 $2\times 2$ 块直和：$\tau((D_w J_N)^{2k-1})\equiv 0$、$\tau((D_w J_N)^{2k})\equiv p_{k,k}$、$\kappa_4(D_w,J_N,D_w,J_N)\equiv p_{1,1}-m_1^2$（单位权下渐近比 $\prod_{p\nmid N,p>2}(1-(p-1)^{-2})<1$ 恒负），一切高阶自由累积量均为 $\{m_k,p_{a,b}\}$ 的多项式（G6 `(d)`）；加入模伸缩酉算子 $U_r$ 后由 $J_N U_r=U_r J_N$ 形成严格二分：含相邻 $D_w J_N D_w$ 的混合词退化为高阶 `(d)`，扭反射词 $T_{\mathrm{skew}}(r)$ 落入 G6.c' `(f)` 且在 `rnd` 上期望严格等于 `true`（`true_z` $\in[-0.23,+0.04]$）。

## 二、N5b：热带 Max-Plus 代数与矩阵积和式 Permanent / Hafnian（非多项式 R2）

### 不能推出什么
本节测试的热带谱半径、热带行列式、矩阵积和式与精确 Hafnian / Loop Hafnian 均不能绕开 G6 `(d)` / 对手反超 / 稀释墙与 M3b 均匀度假阳性。

### 精确死因
1. **热带谱半径极值圈劫持**：纯反射图 Karp 退化为单条最重哥猜 2-圈 `(d)`；加入诚实可逆模伸缩边 $\{r_1,r_1^{-1}\}$ 或粗糙顶点延拓 $P_N\cup P_2^{\mathrm{r}}$ 后，因 $\max$ 极值易被单个加倍权非哥猜圈劫持，`nu, nu_rough, nu_rough_bal, p1_to_p3, rnd` 立刻以 **2x–12x** 反超 `true`。
2. **热带行列式 $\operatorname{tdet}$ 三路退化**：$H=0$ 为 $2W_1$ `(d)`；$H=30$ 饱和至 `rnd_mean = 0.954–0.989`；粗糙版与模 $q$ 块矩阵被 `nu_rough_bal` 精确配平为 `1.0000`（模 7 `rnd` `true_z` $\in[-0.18,+0.05]$）。
3. **积和式剥离与稀释墙**：乘法可分模 $q$ 核精确满足 $\operatorname{per}(P)\equiv(\prod S_w)^2\operatorname{per}(K)$，把 `#P`-难核完全剥离为 Type I 乘积；区间分箱 $B^{(m,H)}$（$m=10$ Ryser ＋ $m=24$ Sinkhorn–Bethe）在 $H=0$ 为反对角 `(d)`，到 $H=N/\log N$ 撞上稀释墙（`rnd` `true_z` 跌至 `0.39–1.74`）。
4. **Loop Hafnian 的 Schur-凹假阳性陷阱**：精细 $12\times 12$ 反射子图 $H=0$ 精确退化为 $\operatorname{lhaf}(I+A)\equiv\prod(1+A_{x,N-x})$ `(d)`，粗糙延拓被 `nu_rough_bal` 反超（至 `3.565x`）；平滑 $H=100$ 上零对对手看似暴跌，但含完整哥猜对的随机对照组 `Af, Ar` 同步暴跌至 `0.0012–0.1438`——证实为初等对称多项式 $e_{2m}$ 对 $0/2$ 稀疏权的 **Schur-凹均匀度假阳性**（M3b `w^2=w` 漏洞的 R2 镜像）。

## 三、N6a：MPPTW（`2610.09567`）＋ PW（`2610.11487`）Guth–Maynard 三线性正性引擎

### 不能推出什么
不能推出单固定偶数 $N$ 强哥猜下界，也不能在二元次弧或平衡半素数 `II_roughP2` 上给出任何优于零的奇偶节省。

### 精确死因
1. **频带维数墙（$\tau<1/2$ vs $\tau_{\mathrm{eff}}=1$）**：MPPTW Prop 3.2 严格要求短区间频带 $T=X^\tau$ 满足 $\tau\in(0,1/2)$（$19/35$ 取 $\tau=16/35$，$3/5$ 取 $\tau=2/5$），PW Thm 2.4 带特征 Guth–Maynard 要求 $q\le M^{6/5}$ 与 $M\ge(qU)^{2/3}$；而单 $N$ 反射在模 $N$ 特征侧的族规模为 $\varphi(N)\asymp N^{1-o(1)}$（等效 $\tau_{\mathrm{eff}}=1$），全面落出有效域。
2. **二元次弧 $L^2\times L^2$ 缺口**：Pliego–Wang $X^{0.58}$ 线性相位相消仅靠三元余维 $L^\infty\times L^2\times L^2$ 推进三元短区间哥猜（Cor 1.4）；二元 $\int_{\mathfrak{m}}S_w S_\mu e(-N\alpha)\,\mathrm{d}\alpha$ 即使白送平方根幂省 $\sup_{\mathfrak{m}}|S_\mu|=\sqrt{N}$，$\sqrt{N}\|S_w\|_{1,\mathfrak{m}}$ 仍为匹配目标 $T_{\Lambda\cdot 1}(N)$ 的 **2.14×–5.40×**，丢相位真积分稳定锁死在 $\frac{\pi}{4}\mathrm{CS}$（$N=30030$: `0.7831` vs `rnd 0.7822`, $z=+0.72$）。
3. **双因子 `II_roughP2` 正性余量恒零**：纯双因子 $(\frac12,\frac12,0)$ 代入 MPPTW 式 (8.1)–(8.5) 严格给出 $P_{1/2,\tau}+P_{1/2,\tau}-t\equiv 0$（误差 `0.0`）；留出 4 点实测 `nu_rough_bal` **100.0%** 奇偶偏置落于 $N^{1/3}$-粗糙 $P_2$、**0.0%** 落于三因子／MPPTW 三线性域／Ramaré 窗；强入模 $N$ 特征侧落回 K2 与 `F3a-B3` 的单块 $\Theta(N/\sqrt{\log N})$ 锁死。

## 四、N6b：Sawin–Shusterman（`2512.24080`）短迹和与完整整数版假设 $R^*_{\mathbb{Z}}$ 条件极限测试

### 不能推出什么
即使在 $\mathbb{Z}$ 上**无条件白送完整的整数版 Hooley 假设 $R^*_{\mathbb{Z}}$**（对一切无平方因子模 $q$ 与短区间 $H\le q$ 满足 $|\sum_{h\le H}S(a,h;q)|\ll_\varepsilon H^{1/2}q^{1/2+\varepsilon}$ 与不完整双曲线和 $\ll_\varepsilon H^{1/2}q^\varepsilon$），依然**不能**推出强哥德巴赫猜想或打破奇偶障碍。

### 精确死因（三层严证）
1. **Type I 逼近满 EH 仍对 $\nu$ 精确盲**：白送 $R^*_{\mathbb{Z}}$ 确可将单素数模 $d_2$ 推至 $3/4$、将 $a=N$ 色散 Type I 推至 $Q\ll xM^{-3/4}$（光滑端逼近满 EH $\theta\to 1$，越过 Lichtman $153/256$ 与 Selberg $5/8$），但按 `DEAD-type1-level-up-to-eh` 与 `KillerMax.lean`，母对手 $\nu$ 满足一切 $\theta<1$ 的 Type I 分布却有 $r_\nu(N)=0$。
2. **`II_roughP2` 素支撑无法触发 Kloosterman 通道**：生成 Kloosterman 和须对光滑区间或除数函数做 Poisson/Voronoï，`II_roughP2` 素支撑不可进入，强行单变量 CS 则直接落入 G6.c `(d)/(f)`；实测素数/合数模 $R^*$ 系数确为 $O(1)$（`0.975–2.431`），但反射素数加权短 Kloosterman 四类泛函在 40-seed `rnd` 上全部落入噪声带（$|z|\le 0.74$），退化回 Type I 剩余类信息与 K2 噪声。
3. **函数域正对照反证（`FF-01`）**：`2512.24080` 自身不含破奇偶机制（用 $\ell$-进傅里叶半反常性与 $\infty$ 处斜率 $\le 1$ 证函数域 $R^*$ 与短方差）；`1808.04001` 破 Chowla/孪生素数奇偶靠的是 Pellet 判别式公式（依赖满足 Leibniz 律的加性导数 $f'$）＋大 $q$ Frobenius，而 $\mathbb{Z}$ 缺此桥梁。

## 代入检验（以后碰到类似提议先做这三条）
2. **短区间 $L$-函数／大值估计新纪录**：先核对频带指数 $\tau<1/2$ 与 $q\le M^{6/5}$ 前提——单 $N$ 反射的特征族规模是 $\varphi(N)\asymp N$（等效 $\tau=1$）；并核对三线性分解是否对无第三因子的平衡半素数 `II_roughP2`（$(\frac12,\frac12,0)$）正性余量归零。
3. **更强的 Kloosterman / 迹函数短和猜想**：先问“即便把 Type I 推到满 EH $\theta=1$，它怎么处理纯素支撑的 `II_roughP2`？”——若拿不出不依赖 Poisson/Voronoï 光滑化的新入口，连完整假设 $R^*_{\mathbb{Z}}$ 都过不了奇偶墙。

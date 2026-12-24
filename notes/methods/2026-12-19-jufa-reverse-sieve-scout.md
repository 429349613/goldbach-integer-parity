# 反模板侦察（2026-12-19）：“聚法”（筛法反向聚合）三路发明、独立红队复算与精确边界

- **日期**：2026-12-19
- **范围与性质**：整数 $\mathbb Z$ 上单固定大偶数 $N=p+q$ 的反模板（Anti-Template）侦察，不宣称推进逐偶数 $1+1$ 证明。可用外部已形式化输入限定为 [RH 与 Dirichlet GRH](../../references/2026-dirichlet-grh.md)（仅限 GL(1) Dirichlet $L$ 函数）。
- **本次禁用的旧模板**：(1) 单侧线性筛 / Type I 截断（含满 EH $\theta=1$）；(2) 纯集合大小/密度/鸽笼/Schnirelmann 扩张；(3) 丢相位的模长圆法次弧 $\int|S|^2$ 或 $\sup|S|\cdot\|S\|_1$；(4) 对 $N$ 取平均、短窗平滑 $N+2h$ 或伸缩 $N\mapsto dN$。
- **独立复算脚本**：[verify_jufa_reverse_sieve.py](../../tools/models/verify_jufa_reverse_sieve.py)（零依赖外部研究脚本，全新独立实现全部素筛、特征表、局部导子、Weil/Archimedean 积分、Heath-Brown $\delta$ 核与乘性能量；独立留出偶数 $N\in\{1006, 1014, 4096, 9690\}$、小边界偶数 $N\in\{4,6,8,12,16,18,24,30,36,54,100\}$ 及奇数对照 $N\in\{3,5,7,9,15,25,27,45,105,1001,1005\}$）。
- **同期文献与仓库生态**：见 [2026-12-19 预印本查新与公开仓库生态卡](../../references/2026-12-19-jufa-preprints-and-repos.md)。

---

## 0. 一句话结论

三条真正绕开上述禁用模板的“聚法”路线（A：阻塞对合与模 $N$ 特征谱；B：全局乘法完备性与 Weil 对角相消 / Heath-Brown 立方 Jacobi 聚波；C：自底向上下降、二次半素数坐标与交叉乘性能量压缩）经独立红队与复算检验后，**均未能突破逐偶数 $1+1$ 的奇偶或非对角硬墙**；但产出 **3 项经严格证明与独立复算的可复用工具/护栏** 与 **1 条严格成立的乘积集压缩充分条件**：

1. **闸门 R 模 $N$ 谱特征定理（可复用快筛）**：随机定向对手 `rnd` 让**所有偶特征和 $\widehat w(\chi)$ 逐实现精确不变（误差 $0$）**，同时把奇特征均方确定性抬升 $+2|E_{11}^{\mathrm{cop}}|$。
2. **精确导子奇偶恒等式（可复用引理）**：对一切整数 $N\ge 3$，$\sum_{\chi\neq\chi_0\bmod N}\chi(-1)\log(\operatorname{cond}(\chi))=-\Lambda(N)-\mathbf 1_{2\mid N}\Lambda(N/2)$（纯 CRT 证明，26 个偶/奇数核验误差 $\le 4.4\times 10^{-16}$）。
3. **奇数 $N$ 与 Cauchy–Schwarz Weil 消对角护栏（强反例）**：在 $(\tfrac13,\tfrac23)$ 窗上用 Weil 公式消去全部素数对角项时，会同步消去 $\mathbf 1_{2\mid N}$ 与 $\mathfrak S(N)$，导致公式在**奇数 $N=1001,1005$** 上给出严格为正的主项+Gamma 项（而真解 $r=0$），且迫使非对角零点对和 $\mathcal O_W(N)$ 承担超过 $60\%$ 的主项。
4. **乘积集压缩充分条件（严格但受制于对角 $\log N$ 淹没）**：取 $z=N^{1/5}$，只要 $|P^*\cdot C_N(z)| < |P^*|\cdot|C_N(z)| - C_0\mathfrak S(N)^2\frac{N^2}{z(\log N)^5}$ 即可无条件强制 $r_{\mathcal P}(N)\ge 2$，并以 $N^{-1/5}$ 余量击败 `nu_rough_bal`。

---

## 1. 路线 A：反证阻塞对合与模 $N$ 特征谱聚法

### 1.1 单 $\lambda$ 对合鸽笼恒等式与满 EH 精确短缺
设 $z=\lfloor N^{1/3}\rfloor$，粗糙集 $R_z(N)=\{n\in(z,N):P^-(n)>z\}=P_1\sqcup P_2$，对称粗糙集 $S_z(N)=R_z(N)\cap(N-R_z(N))=E_{11}\sqcup E_{12}\sqcup E_{21}\sqcup E_{22}$。由于对合 $\tau_N(x)=N-x$ 交换 $E_{12}$ 与 $E_{21}$，且在 $S_z(N)$ 上 $\lambda(n)=\mathbf 1_{P_2}(n)-\mathbf 1_{P_1}(n)$（对素数平方 $p^2\in S_z(N)$ 仍有 $\lambda(p^2)=+1$，中点 $N/2\in\mathbb P$ 只落入 $E_{11}$ 不破坏配对），无条件成立零误差精确恒等式：
$$|E_{11}| = |E_{22}| - \sum_{n\in S_z(N)}\lambda(n).$$
因此任意单 $\lambda$ 界 $\sum_{S_z(N)}\lambda(n) < 0$ 无条件蕴含 $r_{\mathcal P}(N)>0$。

**独立红队断裂点**：
- **与经典 Selberg 奇偶壁垒同构**：$\sum_{S_z(N)}\lambda(n)=|S_z(N)|-2|P_1\cap S_z(N)|$ 不是抵消和，要求 $\sum_{S_z}\lambda < 0$ 逐字等价于 $|P_1\cap S_z(N)| > \frac{1}{2}|S_z(N)|$。以 $C_N=\mathfrak S(N)N/(\log N)^2$ 为单位，门槛为 $\frac{1}{2}(1+\ln 2)^2\approx 1.4334$，而**即便假设满 Elliott–Halberstam（$\theta=1, s=3$）**，线性筛下界为 $3e^{-\gamma}f(3)=2\ln 2\approx 1.3863$，精确短缺为
  $$\frac{1}{2}(1+\ln 2)^2 - 2\ln 2 = \frac{1}{2}(1-\ln 2)^2 \approx 0.0471 > 0$$
  （且对整个 $z=N^{1/u},\ u\in[2,3]$ 区间，满 EH 短缺恒为 $\frac{1}{2}(1-\ln(u-1))^2\ge \frac{1}{2}(1-\ln 2)^2>0$，由精确奇偶极值点 $(0,2\ln 2,2\ln 2,(1-\ln 2)^2)$ 实现）。
- **权重推广的漏洞**：一旦允许 $\{0,2\}$ 权（如 `rnd`），鸽笼上界 $w\le 1$ 失效，`rnd` 令 $D_z(w_{\mathrm{rnd}})$ 甚至大于真值（如 $N=4096$ 时 `108.0` vs `90.0`；$N=9690$ 时 `512.0` vs `494.0`）；且按 $w_2(m)=\frac12\sum_{q_1q_2=m}w(q_1)w(q_2)$ 定义时，素数平方处 $w_2(p^2)=\frac12\neq 1$ 引入 $+\frac12|P_2^{\mathrm{sq}}\cap S_z|$ 偏差（$N=9690$ 实测 $+6.0$）。

### 1.2 模 $N$ 特征谱聚法与闸门 R 谱特征定理
对 $0<m,n<N$ 且 $(mn,N)=1$，$m+n=N \iff m\equiv -n\pmod N$，故无需圆法次弧即得精确恒等式：
$$G_N^{\mathrm{cop}}(w):=\sum_{\substack{m+n=N\\(mn,N)=1}} w(m)w(n) = \frac{1}{\varphi(N)}\sum_{\chi\in\mathcal X_+}|\widehat w(\chi)|^2 - \frac{1}{\varphi(N)}\sum_{\chi\in\mathcal X_-}|\widehat w(\chi)|^2,$$
其中 $\mathcal X_\pm=\{\chi\bmod N:\chi(-1)=\pm 1\}$（注：若 $N/2\in\mathbb P$，则 $\gcd(N/2,N)=N/2>1$ 被互素条件排除，例如 $N=1006$ 时 $G_N^{\mathrm{cop}}=34$ 而 $|E_{11}|=35$）。

**定理（闸门 R 模 $N$ 谱特征）[无条件代数恒等式＋留出复算]**：设 $w_{\mathrm{rnd}}=\mathbf 1_{P_1}+\delta$，其中 $\delta$ 在每个互素非对角哥猜对 $\{p,N-p\}$ 上取反号 $\pm 1$（$\delta(N-p)=-\delta(p)$）。则对**每一次随机定向实现**：
1. 对一切偶特征 $\chi\in\mathcal X_+$，由 $\chi(N-p)=\chi(p)$ 恒有 $\widehat{w_{\mathrm{rnd}}}(\chi)=\widehat{w_{\mathrm{true}}}(\chi)$（误差精确为 $0$；留出集数值 $\le 6.4\times 10^{-14}$）；
2. 对全体奇特征 $\chi\in\mathcal X_-$，均方偏差恒为确定性常数 $\frac{2}{\varphi(N)}\sum_{\chi\in\mathcal X_-}(|\widehat{w_{\mathrm{rnd}}}(\chi)|^2-|\widehat{w_{\mathrm{true}}}(\chi)|^2) = 2|E_{11}^{\mathrm{cop}}|$（如 $N=1006$ 精确为 $68$）。

**断裂点**：在已形式化的 Dirichlet GRH 下，单特征界 $|\widehat{\mathbf 1_P}(\chi)|\ll\sqrt N\log^2 N$ 与平均 Parseval 使非主偶特征与奇特征的均方各自为 $\sim \frac{N}{2\log N}$，相对目标主项 $N/\log^2 N$ 仍差一个 $\log N$；必须控制偶/奇特征间的零点对带号相消。这与同期预印本 [Li–Liu (`Hexagon:2612.01076v1`) 与 Zeng (`Hexagon:2612.02034v1`)](../../references/2026-zeng-fourth-moment-delocalization.md) 独立吻合。

---

## 2. 路线 B：全局乘法完备性 ＋ 保相位双波聚法

### 2.1 精确导子奇偶恒等式（独立 CRT 证明）
**引理 [无条件代数恒等式]**：对一切整数 $N\ge 3$，
$$\sum_{\substack{\chi\bmod N\\\chi\neq\chi_0}}\chi(-1)\log(\operatorname{cond}(\chi)) = -\Lambda(N) - \mathbf 1_{2\mid N}\Lambda(N/2).$$
**证明**：将 $\chi=\prod_{p^e\| N}\chi_{p^e}$ 按 CRT 分解，$\log\operatorname{cond}(\chi)=\sum_{p^e\| N}\log\operatorname{cond}(\chi_{p^e})$，则和式化为 $\sum_{p^e\| N} S(p^e)\prod_{q^f\| N, q\neq p}\left(\sum_{\chi_{q^f}}\chi_{q^f}(-1)\right)$。因 $\sum_{\chi_{q^f}}\chi_{q^f}(-1)=\mathbf 1_{q^f\le 2}\varphi(q^f)$，凡 $N$ 含至少两个 $\ge 3$ 的素数幂因子时整和精确为 $0$；当 $N=2^e\ (e\ge 2)$ 时仅导子 $4$ 的奇特征留存，给 $-\log 4=-\Lambda(2^e)-\Lambda(2^{e-1})$；当 $N=p^e$ 或 $2p^e$（$p$ 奇素数）时，在 $p^e$ 处 $S(p^e)=-\log p$，恰好给出 $-\Lambda(N)-\mathbf 1_{2\mid N}\Lambda(N/2)$。$\square$（独立脚本在 15 个偶数与 11 个奇数上核验最大误差 $4.4\times 10^{-16}$。）

### 2.2 公式 I（模 $N$ Weil 对角精确相消）及其两记红队击穿
取光滑对称窗 $W\in C_c^\infty(\tfrac13,\tfrac23)$。因 Mellin 自相关支集落于 $(-\log 2,\log 2)$，Weil 显式公式中的全部素数项对每个 $\chi^*\bmod q$ 精确消失；结合 Dirichlet GRH（$\Re\rho=\tfrac12$）、完整函数方程与上述导子奇偶恒等式，整个 $N\log N$ 对角线精确抵消，得到：
$$r_{\Lambda,W}^*(N) = \frac{N^2}{\varphi(N)}\widehat W(1)^2 - \frac{N}{2}\iint_{(0,1)^2}\frac{W(u)W(v)}{u+v}\,du\,dv + \mathcal O_W(N) + O_W(\sqrt N\log^4 N),$$
其中 $\mathcal O_W(N)$ 为固定高度 $|\gamma|=O_W(1)$ 的纯非对角偶减奇零点对和。

**红队双重击穿**：
1. **奇数 $N$ 反例**：公式 I 的全部前提（真素数、完整函数方程、GRH、Weil 零素数项、导子相消）对**奇数 $N=1001,1005$** 逐字成立；实测对称光滑窗下 $N=1001$ 的主项+Gamma 项为 $+3.431$（近平台窗 $+89.302$），$N=1005$ 为 $+5.437$（近平台窗 $+141.852$），而 $r_{\Lambda,W}^*(N)=0$！消去 Weil 素数项的同时，也把 $\mathbf 1_{2\mid N}$ 与奇异级数 $\mathfrak S(N)$ 彻底抹掉了。
2. **Cauchy–Schwarz 锁死**：任何非负 $W\in C_c^\infty(\tfrac13,\tfrac23)$ 均满足 $(\int W)^2\le \tfrac13\int W^2$，故主项+Gamma 项渐近至多占真实值的 $38\%$（留出实测非对角项 $\mathcal O_W$ 承担 $58.1\%$–$78.6\%$）；证明仍完全卡在 $\alpha=1$ 处跨越 GUE 主项的 $O(1)$ 偶奇零点对相关上（见 [T. Z. Liu `Hexagon:2612.01049v1`](../../references/2026-12-19-jufa-preprints-and-repos.md)）。

### 2.3 公式 II（Heath-Brown 精确 $\delta$ ＋ 立方根数 Jacobi 聚波）
在 $Q=\lceil\sqrt N\rceil$ 处展开精确 Heath-Brown $\delta$-恒等式，主-主项 $(\chi_0,\chi_0)$ 直接给出精确奇异级数 $\mathfrak S(N)N\int W(u)W(1-u)\,du$，非主项由立方根数相位 $\varepsilon(\overline\chi_1)\varepsilon(\overline\chi_2)\varepsilon(\chi_1\chi_2)\overline{\chi_1\chi_2}(-N)$ 扭曲。
- **断裂点**：(1) 对 $a\bmod q$ 保酉 Parseval 丢相位得 $N\log N$，与圆法次弧 $L^2$ 同构；(2) 按 $(\chi_1,\chi_2)$ 逐项取绝对值退化至 $N^{5/4}\log N$；(3) 在留出 $N=1006, 1014$ 上，`rnd` 使主-主项保持 `0.785×` 与 `1.032×`（未下降为零），靠非主项精确抵消至 $0$。

---

## 3. 路线 C：自底向上构造、二次坐标与交叉乘性能量压缩

1. **极小反例下降（被 `S_del` 一击毙命）**：删去 $N_0$ 的全部哥猜大端素数得到 $S_{\mathrm{del}}(N_0)\subset\mathcal P$（100% 真素数），所有偶数 $4\le 2k<N_0$ 均仍在 $S_{\mathrm{del}}+S_{\mathrm{del}}$ 中（$N_0=1002,2310,10002$ 零漏网），但 $r_{S_{\mathrm{del}}}(N_0)=0$。故一切纯递推/归纳/平移下降法必死；即便引入 RH 级总计数，也可由粗糙合数替换（`sparse-exceptions` $S$）绕过。
2. **二次半素数坐标 $q_1q_2+t^2=(N/2)^2$**：在真素数上由唯一分解严格等价 $Q_{\mathcal P}(N/2)=r_{\mathcal P}^{\mathrm{unord}}(N)$，但粗糙零哥猜集合因交叉分解产生大量假解（$0.42\times$–$0.88\times Q_{\mathcal P}$），且 $\theta$-圆法 Parseval 损失 $M^{1/2}$ 幂次，远劣于线性圆法。
3. **交叉乘性能量 $E_\times^{\mathrm{off}}(P^*, C_N(z))$ 与乘积集压缩充分条件**：
   令 $P^*=\{p<N:p\nmid N\}$，$C_N(z)=\{N-p:p\in P^*,\ P^-(N-p)>z\}$。由互素性 $(p_1,p_2)=1$ 精确有
   $$E_\times^{\mathrm{off}}(P^*, C_N(z)) = R_1^{(z)}(N)(R_1^{(z)}(N)-1) + \sum_{\substack{z<k<N/z\\P^-(k)>z,\ (k,N)=1}} R_k^{(z)}(N)(R_k^{(z)}(N)-1).$$
   **红队严审补强**：
   - 取 $z=N^{1/5}$ 后，$m=kp\in C_N(z)$ 同时强制 $p>z$ 与 $P^-(k)>z$，自动给出 $z<k<N/z$（消除了完整 $C_N$ 上 $k\asymp N$ 的发散尾）；
   - 高重数（$r_\times(m)\ge 3$，在 $N=1006,1014,9690$ 上实测存在，且所有 $k=1$ 半素数积重数恒为 $2$）满足 $r-1\le \frac{1}{2}r(r-1)$，不破坏推论方向；
   - 由 Selberg 二维上筛与 $k$ 本身 $z$-粗糙节省的 $\frac{1}{\log z}$，得严格无条件尾界 $\mathrm{Tail}_{k>z}\ll \mathfrak S(N)^2\frac{N^2}{z(\log N)^5}$（留出集比值稳定在 `8.0–12.1`）。由此导出**严格无条件充分条件**：
     $$|P^*\cdot C_N(z)| < |P^*|\cdot |C_N(z)| - C_0\,\mathfrak S(N)^2\frac{N^2}{z(\log N)^5} \implies r_{\mathcal P}(N)\ge 2.$$
   - **精确断裂点**：对角项 $|P^*||C_N(z)|\asymp \mathfrak S(N)N^2/\log^3 N$ 比真实哥猜压缩量高出一个 $\log N$（$N\le 10^4$ 实测压缩率 $5.0\%$–$13.3\%$，渐近按 $\mathfrak S(N)/\log N\to 0$），且单侧 `rnd` 完全骗过 $E_\times^{\mathrm{off}}(P^*,C_N(z))$（如 $N=9690$：`359,208` vs `359,776`）。

---

## 4. 复现命令与留出核验摘要

在仓库根目录运行（Python 3.14 + NumPy）：
```sh
py -3.14 -I -B -X utf8 tools/models/verify_jufa_reverse_sieve.py
```

关键核验输出：
- **A1 单 $\lambda$ 精确恒等式**：$N=4,6,1006,1014,4096,9690$ 误差全部为 `0`；
- **A2 闸门 R 偶特征精确不变**：$N=1006,1014,4096$ 上 $\max_{\chi\in\mathcal X_+}|\Delta\widehat w(\chi)|\le 6.4\times 10^{-14}$，奇特征均方平移精确等于 $+2|E_{11}^{\mathrm{cop}}|$；
- **B1 精确导子奇偶恒等式**：15 个偶数与 11 个奇数最大误差 `4.44e-16`；
- **B2 奇数 $N$ 反例**：$N=1001,1005$ 在对称窗与近平台窗下 `Princ+Gam > 0` 而 $r_{\Lambda,W}^*(N)=0$；
- **C1 交叉乘性能量精确恒等式与高重数**：$N=1006,1014,4096,9690$ 误差全部为 `0`，且 `tail / (S(N)^2 N^2/(z log^5 N))` $\in [8.0, 12.1]$，单侧 `rnd` 偏差 $< 3\%$。

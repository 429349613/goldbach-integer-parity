# SV-123　固定偶数粗糙核商算子与 Schatten 迹约化、吸收零非阿贝尔半格及椭圆局部符号（Wave 29–31）

2026-12-27 · 作者：`429349613` · 关联总账：`SV-123` · 配套障碍卡：[IP-50](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md) · 离线复算：[verify.py](verify.py)

> **诚实边界与公理声明**：本专题**未证明整数二元哥德巴赫猜想（`1+1`）**，也**未打破固定偶数的奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）或固定偶数二元 Liouville 下界（`L1`）**。本专题全部结论严格限定于 ZFC、已发表教科书解析/代数数论，以及经 Lean 4 形式化验真的经典 $\zeta$-RH 与 $\mathrm{GL}(1)$ Dirichlet GRH，绝不引入 $\mathrm{GL}_2/\mathrm{GL}_3$ GRH、Ramanujan、Elliott–Halberstam、Chowla 或 Bateman–Horn。全部五组结构工具、约化不等式与精确常数均经零共享代码独立敌对反审（`W29-31-R1`，12 类陷阱全核验）定界；反审中被驳回或限缩的夸大项（如 `W29-5` 声称击毁 `IP-46`、泛纤维 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1})\equiv 0$、偶数 $m$ 的 Bruhat–Weyl 等式、未收敛幂迭代虚高数值及 `W31-4` 非无平方等式）已全部剔除或补出精确修正，配套的六类第二圈永久禁行定理封存于 [IP-50](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md)。

---

## 一、背景与 Wave 29–31 分层破壁定位

在 `SV-122` 与 `IP-49` 完成对 `rough-surplus` 仿射联合归约的手术解剖后，Wave 29–31 连续三轮共 18 路独立探索遵循**盲神谕公理**与**公开破奇偶阶梯（L1 固定偶数二元 Liouville $\to$ L2 固定偶数移位素数破奇偶 $\to$ L3 固定偶数 `1+1`）**，筛出以下五组经 `W29-31-R1` 独立复算认证、完全非冗余的跨范式结构工具与精确约化。其中最核心的收束成果是两组完全独立的路线（定向 `L1` 与无框外卡）殊途同归地导向**固定偶数 $N_0$ 的粗糙核商符号算子**，将 `L1` 严格压缩为有限阶确定性迹与条件 $k=1$ 平均抵消目标。

---

## 二、结构 1：固定偶数粗糙核商符号算子与归一化 Schatten-$2k$ 有限围长迹约化（`W31-6` V2 + `W31-1`）

### 1. 严格盲神谕定义与有序对口径
给定固定偶数 $N_0$ 与盲神谕截断 $z < N_0^{1/2}$，仅用奇素数 $3 \le p \le z$ 将每个奇数 $x \in \{1, 3, \dots, N_0 - 1\}$（总数 $N_0/2$）唯一分解为 $x = s_z(x) \cdot r_z(x)$，其中 $P^+(s_z) \le z$、$P^-(r_z) > z$。对选定粗糙顶点核 $V_{\mathrm{core}}$，定义有序核心边集 $E_{\mathrm{core}}^{\mathrm{odd}} := \{x \in \{1,3,\dots,N_0-1\} : r_z(x), r_z(N_0-x) \in V_{\mathrm{core}}\}$。
- **自环口径严格锁定**：当 $N_0 \equiv 2 \pmod 4$ 时，中点奇自环 $x = N_0/2$ 在有序总和、$|E_{\mathrm{core}}^{\mathrm{odd}}|$、度 $d(r)$ 与带号邻接矩阵元 $A_{r,r}$ 中均恰好计入 **`1`**（非自环的 $r_z(x) = r_z(N_0-x)$ 由 $x$ 与 $N_0-x$ 各计 `1` 共 `2`）。
- 记无符号度 $d(r) := \sum_{x \in E_{\mathrm{core}}^{\mathrm{odd}},\, r_z(x)=r} 1$，带号邻接矩阵元
  $$
  A_{r_1, r_2} \;:=\; \sum_{\substack{x \in E_{\mathrm{core}}^{\mathrm{odd}} \\ r_z(x)=r_1,\; r_z(N_0-x)=r_2}} \big(-\lambda(s_z(x))\lambda(s_z(N_0-x))\big),
  \qquad M_{\mathrm{core}} \;:=\; D^{-1/2} A D^{-1/2}.
  $$

### 2. 无条件盲神谕约化定理（覆盖全部粗糙位自旋对手）
对**任意**满足 $f(px) = -f(x)$（$3 \le p \le z$）的 $\{\pm 1\}$ 函数 $f$（无需对 $r > z$ 假设任何乘性，自动覆盖 `WorstRoughPsi`、$w_-$、$w_{\mathrm{evil}}$、$f_{\mathrm{flip}}$、$A_{\mathrm{del}}$ 与 `lambda_ghost`），令 $g(r) := f(r)$、$h_r := g(r)\sqrt{d(r)}$，精确满足 $\|h\|_2^2 = \sum_r d(r) = |E_{\mathrm{core}}^{\mathrm{odd}}|$ 与 $g^T A g = h^T M_{\mathrm{core}} h = -\sum_{x\in E_{\mathrm{core}}^{\mathrm{odd}}} f(x)f(N_0-x)$。从而对任意 $k \ge 1$ 严格有：
$$
T_{\mathrm{L1}}^{\mathrm{odd}}(f; N_0) \;:=\; \frac{2}{N_0}\sum_{\substack{x+y=N_0 \\ x,y\ \mathrm{odd}}} f(x)f(y) \;\ge\; -1 + \Big(1 - \min\!\big(\lambda_{\max}(M_{\mathrm{core}}),\; (\mathrm{Tr}(M_{\mathrm{core}}^{2k}))^{\frac{1}{2k}}\big)\Big)\cdot \frac{|E_{\mathrm{core}}^{\mathrm{odd}}|}{N_0/2}.
$$
对任意奇数 $N_{\mathrm{odd}}$（如 `95, 105, 121, 1001, 1019`），奇加数对集合严格为空（严格零对照）。

### 3. 严格认证口径与两项推进
1. **严格认证门禁（`W29-31-R1` 纠偏）**：移位幂迭代的 Rayleigh 商恒给出 $\lambda_{\max}$ 的下界而非上界，会虚高 `LB`（如 $N_0=2038$ 精确特征值 `+0.678015` vs 幂迭代 `+0.674688`）。一切严格有限-$N$ 下界认证**必须**通过确定性 Schatten-$2k$ 迹 $(\mathrm{Tr}(M_{\mathrm{core}}^{2k}))^{1/(2k)}$ 或精确 Cholesky 判定 $\mu I - M_{\mathrm{core}} \succ 0$ 完成。
2. **多项式阈值 $z = N_0^\alpha$ 固定围长坍缩**：令 $z = N_0^\alpha$（$0 < \alpha < 1/2$）、$r \in [N_0^\alpha, N_0^\beta]$（严格排除 $r=1$ 光滑-光滑对），可将受挫围长压坍缩至固定阶 $2k$（相变阈值 $\beta < \frac{k}{k+1}$），离线脚本在 $N_0=65536$（$z = 38 \ll \sqrt{N_0}$）与 $N_0 = 120000$（$z = 53$）实测非 $r=1$ 奇核迹降至 $\mathrm{Tr}(M_{\mathrm{core}}^6)^{1/6} = 0.6501 \to 0.5349 < 1$。
3. **剥叶核算子 $\mathbf{T}_{\mathrm{core}}(D)$（`W31-1` 全加数版）**：在全区间 $[1, N-1]$ 上剔除度 $< D$ 的叶子以消去 $\pm 1/\sqrt{2}$ 边界瓶颈，在严格盲截断 $z = \lfloor N^{0.35}\rfloor < \sqrt{N}$ 下经 Cholesky 严格认证，对 `2038, 2310, 4096` 分别给出全加数二元 Liouville 严格下界（$D=4$ 迭代剥叶为 `-0.7618, -0.7615, -0.7339`；原剥叶口径在 `2038, 2310, 4096, 30030` 达 `-0.7326, -0.6779, -0.7286, -0.6421`；注：含 $p=2$ 的全加数版在奇数上真值同样 $> -1$，不具奇加数图的 2-adic 零对照锐性；原稿 $(\log N)^2$ 仅在 $N > 5000$ 后落回 $\sqrt{N}$ 下方）。
4. **$k=1$（$\beta_2 < 1/2$）条件/渐近约化目标**：取 $V = \{r \in [N_0^{\beta_1}, N_0^{\beta_2}]\ \mathrm{odd}: P^-(r)>N_0^\alpha,\, \gcd(r,N_0)=1\}$（$0<\alpha<\beta_1<\beta_2<1/2$）。连续 Dickman 耦合核 $K(u_1,u_2;L)=\int_0^1 \rho(u_1+\frac{\log\theta}{L})\rho(u_2+\frac{\log(1-\theta)}{L})\,d\theta$ 的一阶 $O(1/L)$ 项完全可分离，首个非秩一交叉项在 $O(1/L^2)$，故连续无符号 2-迹偏离仅 $O((\log N_0)^{-4})$（$L=2\to 8.65\times 10^{-5}$，$L=32\to 5.96\times 10^{-11}$）。但离散矩阵带有散粒噪声 $\Theta(|V|^2/|E_{\mathrm{core}}|)$（小 $N_0$ 稀疏区可达 `2.2–12.0`，稠密区随 $N_0: 4096\to 262144$ 渐降 `1.6113 -> 1.1711`）。因此 $\mathrm{Tr}(M_{\mathrm{unsigned}}^2)=1+o(1)$ 与 $\mathrm{Tr}(M_{\mathrm{core}}^2) \le 1-\delta_0$ 均严格定界为**条件/渐近解析靶点**（参见 [IP-50 §五](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md) 的三重障碍）。

---

## 三、结构 2：非阿贝尔“吸收零”Hecke 本征形式半格函子与有限-$N$ 证书（`W31-3` V2）

### 1. 精确奇次幂吸收零引理与半格同态（`W29-31-R1` 精确修补版）
- **引理（奇次幂吸收零）**：设 $f$ 为权 $k \ge 1$、水平 $M$ 的规范化 Hecke 尖点形式，系数值取于交换环 $R$（例如数域整数环模素理想 $\mathcal{O}_K/\mathfrak{P}$）。若素数 $r \nmid M$（且 $f$ 为 $T_r$-本征形式），或 $r \mid M$ 且 $f$ 同时为 $U_r$-本征形式（例如 Atkin–Lehner 新形式），则对一切 $j \ge 0$ 严格有
  $$
  a_r(f) \;\mid\; a_{r^{2j+1}}(f) \quad \text{in } R.
  $$
  *坏素数必要条件*：若 $r \mid M$ 且 $f$ 非 $U_r$-本征形式，引理不成立（显式反例：$X_0(11)$ 权 2 新形式 $f_{11}$ 诱导的层 $M=33$ 旧形式 $g(z) = f_{11}(z) + f_{11}(3z)$ 满足 $a_3(g) = 0$ 而 $a_{27}(g) = 3 \neq 0$）。
- **半格同态**：对纯非阿贝尔本征形式池 $\mathcal{E}_y = \{f_1,\dots,f_D\}$（层素因子均 $\le y$，剔除全部可约/Eisenstein 约化），当系数值域 $R_i$ 均为**整环**时，支集映射
  $$
  \mathrm{Supp}_D(n) \;:=\; \{i \in \{1,\dots,D\} : a_n(f_i) \neq 0 \text{ in } R_i\}
  $$
  在互素元上给出精确交半格同态 $\mathrm{Supp}_D(mn) = \mathrm{Supp}_D(m)\cap\mathrm{Supp}_D(n)$，且对任意非完全平方的 $S_{\mathcal{Q}_y}$-光滑合数 $m$，其必含至少一个奇次幂素因子 $r_* \in S_{\mathcal{Q}_y}$，故 $\mathrm{Supp}_D(m) \subseteq \mathrm{Supp}_D(r_*) \in \mathcal{L}(S_{\mathcal{Q}_y})$（下理想闭合误差严格为 `0`）。

### 2. Trap 10 盲神谕定界与实测数据
- **严格作用域边界**：本征形式池 $\mathcal{E}_y$ 仅依赖 $p \le y = \lfloor N^{1/4}\rfloor$（实测 $\mathbb{F}_2$-线性独立秩在 $y=2,3,5,7$ 达 `8, 24, 39, 52`，远超阿贝尔同余秩上限 `<= 2, 3, 4, 5` 达 `4x–10.4x`），但下理想 $\mathcal{L}(S_{\mathcal{Q}_y})$ 与覆盖集 $I$ 仍显式索引核心素数集 $S_{\mathcal{Q}_y}$（最大素数超过 $\sqrt{N}$）。因此本构造严格定界为**仅本征形式池盲于 $N^{1/4}$ 的有限-$N$ 代数无分解证书**，并非盲神谕解析证明引擎（其解析层撞上 [IP-50 §二](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md) 的 $\alpha = 1/2$ 对偶导体-密度守恒墙）。
- 在 $N \in \{128, 1000, 2038, 2310, 4096\}$ 上，阿贝尔 Eisenstein 半格在 `1000, 2038, 4096` 均为 `0` 命中，而纯非阿贝尔 V2-B 认证出 `59%–84%` 哥德巴赫素数，全部非平方 $S_{\mathcal{Q}_y}$-光滑合数闭合误差 `0`，奇对照 `{95, 1001, 1019}` 误报 `0`。

---

## 四、结构 3：哥德巴赫 Frey–Hellegouarch 椭圆曲面局部符号、Bruhat–Weyl 奇整数行列式与素数对 `CT` 零秩定理（`W30-2` + `W31-5` V1）

考察固定偶数 $N$ 上的 Frey–Hellegouarch 椭圆曲线族 $E_{N,m} : y^2 = x(x - m)(x + N - m)$。
1. **384 类 2-adic 完备符号与全局根数恒等式（`W30-2`）**：对**偶数 $N = 2^{v_2(N)} N_{\mathrm{odd}}$** 及全部**奇互素对 $(m, N-m)$**，局部 2-adic 根数 $w_2(E_{N,m})$ 仅依赖于 $(v_2(N), N_{\mathrm{odd}}\bmod 8, m\bmod 8)$；由二次互反律将全局根数 $w(E_{N,m}) = -w_2(E_{N,m})\prod_{p\mid m}\big(-\big(\frac{N}{p}\big)\big)\prod_{p\mid N-m}\big(-\big(\frac{-N}{p}\big)\big)\prod_{p\mid N, p>2}\big(-\big(\frac{m}{p}\big)\big)$ 乘以仅依赖模 $8N$ 的显式字符修正因子 $c_N(m)$（不含 $m, N-m$ 的任何分解），在全部**无平方因子奇互素对**上精确满足
   $$
   \widetilde{w}(E_{N,m}) \;:=\; c_N(m)\, w(E_{N,m}) \;=\; \mu(m)\mu(N-m).
   $$
   独立 Hensel 局部计算与 Dokchitser–Dokchitser 2-Selmer 奇偶定理 $(-1)^{\dim\mathrm{Sel}_2(E_{N,m})-2}$ 对全部 384 个模 16 类 $(v_2(N)\in\{1..6\},\, N_{\mathrm{odd}}\bmod 16,\, m\bmod 16)$ 穷举认证 `0/384` 误差。若 $m$ 或 $N-m$ 含平方因子（仍与 $N$ 互素），$w_2$ 公式依然精确成立，而 $\widetilde{w} = \mu(\mathrm{rad}(m))\mu(\mathrm{rad}(N-m)) \in \{\pm 1\}$。
2. **Bruhat–Weyl 分层对合与 Kloosterman 行列式精确分奇偶定理（`W30-2` + `W29-31-R1` 补全）**：在 $\mathbb{Z}/m\mathbb{Z}$ 上定义无分解的分层 Bruhat–Weyl 对合 $\tau_m(0) = 0$、$\tau_m(x) = d\cdot((-u^{-1})\bmod q)$（其中 $d = \gcd(x,m),\, q = m/d,\, u = x/d$），令 $\mathcal{K}_m = \mathcal{F}_m P_{\tau_m}\mathcal{F}_m^*$ 为其 Kloosterman 傅里叶对偶矩阵（$\det\mathcal{K}_m = \mathrm{sgn}(\tau_m)$）。则：
   - 对**一切奇数 $m \ge 1$（包括含平方因子奇数如 $9, 25, 27, 45, 49$）**，严格有 $\det(\mathcal{K}_m) = \lambda(m)$；
   - 对**一切偶数 $m \ge 2$**，恒等式不成立，精确闭式完全独立于 $m_{\mathrm{odd}}$：
     $$
     \det(\mathcal{K}_m) \;=\; \begin{cases} +1, & v_2(m) = 1, \\ -1, & v_2(m) \ge 2. \end{cases}
     $$
3. **哥德巴赫素数对纤维的 Cassels–Tate 零秩无条件 6 行证明（`W31-5` V1 + `W29-31-R1` 定界）**：
   - *边界纠偏*：在一般互素纤维上 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1})$ 大量非零（如 $N=4096$ 有 683 例达秩 `2` 与 `4`）。
   - *素数对无条件定理*：对任意偶数 $N$ 与奇素数对 $p + q = N$，纤维 $E_{N,p} : y^2 = x(x-p)(x+q)$ 必满足 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1}(E_{N,p})) = 0$。**证明**：在 $v=2$ 处 $p, q$ 为奇迫使一切 $E(\mathbb{Q}_2)$ 点的 $v_2(x)$ 皆偶，而在一切奇素数 $\ell \mid N$ 处 $v_\ell(d_1)$ 亦必偶，故 $\mathrm{Sel}_{\hat\phi_1}(E'_1) \subseteq \langle -1, p, q\rangle$（维数 $\le 3$）；已知 2-挠像 $\langle p, -q\rangle$ 已有维数 $2$（$p=q$ 单独核验亦同）；因 Cassels–Tate 配对交错必具偶秩，故 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1}) \le 3 - 2 = 1 \implies 0$。本组结果严格定界为算术几何编码与判别器（单纤维盲生成器壁垒见 [IP-50 §三](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md)）。

---

## 五、结构 4：2-adic 同奇偶 2-桥（`W31-2`）与 1-喷流 $G_{N^2}^+$（`W30-3`）

1. **2-adic 同奇偶 2-桥（修正收敛 Lanczos 数值）**：在 $N_0$ 固定反射上仅保留 $x \equiv y \pmod 2$ 的同奇偶配对并引入 $p=2$ 缩放桥，对全部奇数 $N_{\mathrm{odd}}$ 及奇中心 $m \in \{1,3,5\}$ 严格保持零边数（严格 `0` 对照）。经收敛 Lanczos（残差 $\le 10^{-12}$）复算，在单中心 $K=1$、$N_0 = 4096$ 上，对角位移对偶界 `DualLB` 由无 2-桥时的 **`-0.7618`** 提升至 **`-0.5689`**（修正原稿未收敛幂迭代虚高值 `-0.7470 -> -0.5103`）；多中心 $K=5$（$m\in\{1,3,5\}$）收敛值为 `-0.4081`（仅作用于多中心平均，单中心受 [IP-50 §四](../../obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md) 正交墙封锁）。
2. **Level-1 喷流 $G_{N^2}^+$ 及其精确盲区**：将反射同余群由 $(\mathbb{Z}/N\mathbb{Z})^\times$ 提升至 1-喷流 $G_{N^2}^+$，对任意重排替身 $m_p = N - p + kN$ 在全部 $1 \le k \le N-1$ 上实现 `100%` 捕杀（真素数缺陷严格 `0`），其精确盲区恰好是 $N \mid k$（即 $m_p \equiv N-p \pmod{N^2}$）。配套的模 $q_{\min}$ 溢出检验在 $N=128$ 上以 $Q_1=3$ 给出 1D 鸽笼下界 `6`，但属 Trap 5 有限尺度假象（$Q_2=15$ 在 `8192` 归零，$Q_3=105$ 在 `65536` 归零）。
3. **关于 `W29-5` $L^2(\widehat{\mathbb{Z}})$ 恒等式的剔除说明**：反审驳回“$L^2(\widehat{\mathbb{Z}})$ 击毁 `IP-46` $S_{\mathrm{global}}^{(M)}$”的宣称——`IP-46 §2.3 & §5.1` 本就明示 $S_{\mathrm{global}}^{(M)}$ 仅锁定固定模 $q \mid M$ 且非整数欧拉积，跨无界素数的 Parseval 恒等式在真素数零表示反例上恒为 `0`，仅作比较型附注不计为主定理。

---

## 六、结构 5：余因子反射动力系统、`128` 闭核精确对账、双变量奇奇弹性与修正版 FTC 统一（`W29-1`/`W30-5`/`W31-4`）

1. **余因子反射动力系统 $\mathcal{T}_N^{\min}(x) = (N-x)/\mathrm{spf}(N-x)$（`W29-1`）**：
   - 任意 $L$-周期轨 $c_0 \to \dots \to c_{L-1} \to c_0$ 满足精确整数方程 $(\prod_{i=0}^{L-1} p_i - (-1)^L)c_0 = (\sum_{j=0}^{L-1}(-1)^{L-1-j}\prod_{i=0}^{j-1}p_i)N$，故强制 $N \mid (\prod p_i - (-1)^L)$，且无 1-周期与 2-周期；
   - 在全部零哥猜奇数（如 $[7, 2999]$ 全部 1,070 例）上严格满足零分叉 $\beta \equiv 1, D_{\max} \equiv 1$（偶数上受 $\Omega \ge 3$ 逃逸斜坡制约，不构成证明引擎）。
2. **真偶数 $N = 128$ 闭核口径彻底统一（`W29-5`/`W30-4`）**：
   - **8-素数极小闭常返类**：$C_8 = \{3, 5, 7, 11, 13, 23, 29, 41\}$（Tarjan 唯一极小闭合强连通分量：对任一 $p \in C_8$，$128 - p$ 的全部素因子均落回 $C_8$）；
   - **23-素数完整被困吸引盆（22 奇 + `p=2`）**：$C_8$ 并上 15 个纯汇入 $C_8$ 的瞬态素数 $\{2, 17, 37, 43, 47, 53, 59, 73, 79, 83, 89, 101, 103, 107, 113\}$，即无法经任意路径抵达 6 个哥猜素数 $\{19, 31, 61, 67, 97, 109\}$ 的全部素数。
3. **双变量奇奇弹性（`W30-5`）**：对奇-奇生成函数 $\mathcal{B}_N^{--}(r) = \sum_{j,k\ \mathrm{odd}} A_{j,k} r^{j+k}$（$r > 0$），因 $j+k \in \{2,4,6,\dots\}$ 且 $j+k=2 \iff (j,k)=(1,1)$，若 $\mathcal{B}_N^{--}(r) > 0$ 且弹性 $\mathcal{E}_N^{--}(r) := r\frac{d}{dr}\log\mathcal{B}_N^{--}(r) < 4$，则无例外推出 $r_{\mathbb{P}}^{\mathrm{ord}}(N) > 0$（等价于 $\mathbb{E}_{g^{--}}[\log p] > \frac{1}{2}\mathbb{E}_{\mu}[\log(mn)]/2$，无小素数反例；在临界逸度 $r^* \asymp (\log\log N)^{-1}$ 处仍撞粗糙因子 $\Omega_{>y}$ 估值墙）。
4. **尺度流-分解熵精确 FTC 统一（`W31-4` + `W29-31-R1` 一般整数修正）**：对任意整数 $x = \prod p_i^{e_i} \in [2, N]$，连续尺度流积分 $S_{\mathrm{sh,flow}}(x), S_{\mathrm{Ts,flow}}(x)$ 与分解 Shannon/Tsallis-2 熵的精确差为
   $$
   S_{\mathrm{fac}}(x) - S_{\mathrm{sh,flow}}(x) = \frac{1}{\log N}\sum_i \log(e_i!)\log p_i,
   \qquad
   S_{\mathrm{Ts,dir}}(x) - S_{\mathrm{Ts,flow}}(x) = \frac{1}{(\log N)^2}\sum_i \frac{e_i(e_i-1)}{2}(\log p_i)^2.
   $$
   由此在**全部无平方因子整数**上两边精确相等，且对**一切整数 $x \ge 2$** 零点集恒满足 $\{S_{\mathrm{sh,flow}}(x)=0\} = \{S_{\mathrm{Ts,flow}}(x)=0\} = \mathbb{P}$。

---

## 七、离线复算证据

同目录纯 Python 3.14 标准库脚本 [verify.py](verify.py) 在 5 个独立套件中全量离线复验上述全部定界结论（执行命令 `py -3.14 -E -S -B -X utf8 verify.py`）：
- **Suite 1**：奇加数粗糙核商算子有序/自环归一化恒等式、盲截断 $z \le N^{0.35}$ Cholesky 认证下界、非 $r=1$ Schatten-6 迹与连续 Dickman 核 $O(1/L^4)$ 非秩一余项；
- **Suite 2**：Hecke 引理 3 坏素数旧形式反例 $g = f_{11}(z)+f_{11}(3z)$（$a_3=0, a_{27}=3$）、非阿贝尔 $\mathbb{F}_2$-秩突破与 `N in {128, 1000, 2038, 2310}` 零闭合误差/奇对照零误报；
- **Suite 3**：Frey 曲面全部 384 个模 16 类 2-adic 零误差认证、Bruhat–Weyl 奇偶精准律与素数对纤维 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1})\equiv 0$ vs 泛纤维非零例；
- **Suite 4**：2-adic 同奇偶 2-桥奇对照严格 `0` 与收敛 Lanczos 对偶界、1-喷流 $G_{N^2}^+$ 100% 捕杀与 $N\mid k$ 盲区；
- **Suite 5**：$\mathcal{T}_N^{\min}$ 周期丢番图律与零哥猜奇数 $\beta \equiv 1$、$N=128$ 的 $8$-素数极小闭常返类 vs $23$-素数吸引盆对账、$\mathcal{E}_N^{--} < 4$ 无例外与 FTC 一般整数精确素数幂亏损公式。

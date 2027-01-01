# SV-124 反模板均值锁对偶、动态重优化凸规划与 $\mathcal{O}_{\mathrm{JLT}}(2^k; Z_c)$ 仿射桥评测

- **作者与日期**：`nap` · 2027-01-01
- **离线复算**：[verify.py](verify.py)（纯 Python 3 标准库离线确定性复算，`py -3 -E -S -B -X utf8 verify.py`，全部 8 套经独立敌对反审校准的测试套件一次通过）
- **配套壁垒卡**：[SV-124 均值锁对偶、动态重优化凸规划及 JLT 仿射桥壁垒](../../obstructions/20270101-nap-SV124均值锁对偶与动态重优化凸规划及JLT仿射桥壁垒.md)
- **关联主线**：[SV-124](../20261231-429349613-无原子三与无RH分层非负平方归约及单尖点PGL2定理/README.md)（零 RH/GRH、零原子 III 的 `[Atom I + Atom II]` 归约）、[IP-55](../../obstructions/20261231-429349613-预平方四点行列式与五类高秩谱互反及带号行列式GRH紧致基准.md)（七次根单空边窗口与规范 $w_{\mathrm{evil}}$ 基准）、[IP-59](../../obstructions/20261231-429349613-双粗糙核和积四圈壁垒与重优化布尔洞Reopt固件.md)（动态重优化 `Reopt` 固件）
- **证据分级**：`[T]` 严格证明的定理或精确代数恒等式；`[C]` 有限尺度确定性精确证书（精确 `Fraction`/整数证明、无正则化凸对偶下界或独立 Phase-I 单纯形/Dykstra 认证）；`[N]` 渐近标度或尚未证明的分析目标；`[X]` 作为独立破奇偶引擎已被证伪或存在结构性壁垒。

---

## 0. 首行诚实结论（对照最初目标）

**原目标完成状态：逐偶数整数二元哥德巴赫猜想 `1+1`（`0/1` 无条件完成）与 [SV-124](../20261231-429349613-无原子三与无RH分层非负平方归约及单尖点PGL2定理/README.md) 的 `[Atom I + Atom II]`（`0/2` 无条件完成）均仍开放。**

本专题直接从 $m + n = N$ 与单空边方程 $A + JC = N$ 出发，系统评测三类反模板算术机制（非阿贝尔 $S_3$ 尖形式与 Artin 迹、$p$-进进位/Hensel 耦合能量、以及借助 Jiang–Lau–Tang `arXiv:2612.48721v1` 反自对偶二次大筛的 $C$-外层仿射桥 $\mathcal{O}_{\mathrm{JLT}}(2^k; b_1)$），并对全部核心定理执行零共享代码敌对反审修净，得出四项硬结论：

1. **线性反模板扭转与进位能量全部受阻 (`[T]/[C]/[X]`)**：任意线性扭转 $\Phi(A, J, C)$ 受**均值锁对偶**支配，消去二次仿冒 $a_D$ 与抹平 $w_-$ 间隔由同一代数恒等式同步发生；非阿贝尔 $S_3$ 迹被平方自由乘性满支撑仿冒 $f_{\mathrm{na},D}^{(\mathrm{full})}$ 100% $L^1$ 饱和，带号缺损多项式 $D_{S_3}(n)$ 的平方矩受 $4\kappa^6$ 指数衰减与动态 `Reopt` 绕过；碱基 3 进位纤维能量 $E_{\mathrm{carry}}^{(3)}$ 虽具 `48x–469x` 静态分离，但被 `PIN_B_N = 1` 动态 `Reopt`（独立 Dykstra 投影验证于 `2038, 2020, 2310, 4096`）以零误差 100% 绕过。
2. **静态升级 $b_1 = \mu \mapsto Z_c$ 在有效中心 $2^{16}$ 上同步击穿全部 6 类静态敌手，但暴露 5 类核 $\Delta_{1234}$ (`[T]/[C]`)**：在完整落实非二进 $K$-壳层修正（$7.9988K \le 14.07K \le 25K$）、精确支撑卫生 $\mu^2(C)\mathbf{1}_{\gcd(C, J_1 J_2 N)=1}$ 与真全局质量守恒 $\Delta_{13}$ 之后，$\mathcal{O}_{\mathrm{JLT}}(2^k; Z_c)$（$c \in \{0.5, 0.94, 1.0\}$）在 $N = 2^{16}$ 上同步压制 $a_{-4}, a_{-8}, a_{+8}$（自归一比值全 $< 1.0$）、放大 $w_-$（`2.05x–2.41x`）与规范 `IP-55` $w_{\mathrm{evil}}$（`1.65x–1.68x`），并打破真全局 $\Delta_{13}$（`1.42x–1.48x`）。但因 $\tilde{\mu}(P_4) \equiv 0$ 恒成立，只要 $P_4 \neq \emptyset$，$(1, \mu, Z_0, -\tilde{\mu})$ 必出现 1 维精确零空间 $\Delta_{1234}$。
3. **独立凸二次规划 `Reopt` 证伪单独 $\mathcal{O}_{\mathrm{JLT}}(2^k; Z_c)$ 推出 `1+1` (`[X]/[C]`)**：利用独立 Dykstra + 谱投影梯度求解器及**零正则化凸对偶下界 $\mathrm{LB} \le \Phi^*$**，在满足全部 $d \le \lfloor\sqrt{N}\rfloor$ 除子条件与精确素数边际的零哥德巴赫多胞体上：全对空间 `FULL` 被压至 `0.0000–0.0870`（通过 `+120%..+237%` 非平方自由路由绕过 $\mu^2(JC)=1$）；即便完全封死非平方自由逃逸通道（纯平方自由 `PURE_SQF`），只要 $N > 1155$ 使 $P_4 \neq \emptyset$，`S3`（$J \le \sqrt{N}$）在 `2048`（`0.665`）与 `4096`（$Z_1 = 0.606$，`ALL3 = 0.674`）上仍严格 $< 1$；唯独 `1024 PURE_SQF S3` 即使放宽盒界至 $M = 10$ 仍严格 $> 1$（`Z1 LB = 1.122 > 1`，`ALL3 LB = 1.052 > 1`），纯粹因为 $3\cdot 5\cdot 7\cdot 11 = 1155 > 1024 \implies P_4 = \emptyset$。
4. **$\mathcal{O}_{\mathrm{JLT}}(2^k; \mathbf{1}_{\mathbb{P}}, Z_c)$ 不是绕开奇偶壁垒的捷径，且在 $d = 1$ 处比普通 Cauchy–Schwarz 多付一整阶 $\log N$ (`[T]/[N]`)**：素数限制 $\beta = \mathbf{1}_{\mathbb{P}}$ 使 $\lambda(J) \equiv -1$ 相干锁死非乘性反射仿冒 $\widetilde{\mu}_N(A) = -\lambda(2^k - A)$（质数 $J$ 给 `2.644`，而严格平方自由奇 $J$ 塌缩至 `0.872 < 1`）；奇导子伪装特征亦在 $N = 2^k$ 上形成精确模 $q$ 锁定（$q = 3$ 处 100% 满足 $\chi_{-3}(A) = \chi_{-3}(JC) = -(-1)^k$，真单变量 $a_{-3}$ 在 $\mu$ 与 $Z_c$ 上均发散）；此外在 $y = N^\kappa$ 处 JLT 因忽略 $C \in \mathcal{R}(N^\kappa)$ 的 $1/\log N$ 稀疏性，比普通 $C$-外层 Cauchy–Schwarz 额外要求 $\omega(\log N)$ 相消。

---

## 1. 记号与约定总表（Polymath8 体例，`arXiv:1402.0811`）

全文固定偶数 $N \ge 4$（主测试族为无 Siegel 零点的 $N = 2^k$，并覆盖 $2q$、$4M_{\mathrm{odd}}$、$P_r\#$ 与 5 个奇数对照），$L := \log N$，$I_N := [N/3, 2N/3]$（长 $H = N/3$）。所有符号严格单义：

| 符号 | 精确含义 / 约定 | 所在节 |
|---|---|---|
| $\mathcal{R}(y)$ | $y$-粗糙整数 $\{n \ge 1 : P^-(n) > y\}$；取 $y = 2$（奇数）或 $y = N^\kappa$（$\kappa \in (0, 10^{-3})$） | §1–§6 |
| $P_r,\; P_r^{\mathrm{bal}},\; P_r^{\mathrm{unbal}}$ | 恰有 $r$ 个互异素因子的无平方因子数；$P_r^{\mathrm{bal}}$ 指 $\max_{p\mid n}\Sigma_n(p) < \tfrac{1}{2}$，$P_r^{\mathrm{unbal}}$ 指 $> \tfrac{1}{2}$ | §4 |
| $\Sigma_n(d)$ | `SV-124` Option-B 自归一化权 $\log d / \log n$（$d \mid n$），满足 $\sum_{p\mid n}\Sigma_n(p) = 1$ | §4.1 |
| $Z_0(n),\; \tilde{\mu}(n),\; Z_c(n)$ | $Z_0 := \sum'_{\Sigma_n(d)\le 1/2}\Sigma_n(d)\mu(n/d)$，$\tilde{\mu} := \sum'_{\Sigma_n(d)\le 1/2}\mu(n/d)$，$Z_c := Z_0 - c\,\tilde{\mu}$（仅在 $\mu^2(n)=1$ 上使用） | §4.1 |
| $Z_{\mathrm{a2}}(n)$ | `SV-124` Atom II 截断 $1/3$ 标记 $-\sum'_{\Sigma_n(d) \le 1/3}\mu(n/d)$（$P_1 \mapsto +1$，$P_3^{\mathrm{bal}} \mapsto \{-1, 0\}$，绝非 $-2$） | §4.1 |
| $\mathcal{B}_N$ | Atom I 单空边三元组集合 $\{(A, J, C) : A+JC=N,\, A \in I_N,\, J \in \mathcal{J},\, A,C \in \mathcal{R}(y),\, \mu^2(AJC)=1\}$（自动推出两两互素且 $(AJC, N)=1$） | §2–§7 |
| $\mathcal{J},\; \beta(J),\; \varepsilon(J)$ | 斜率集 $\mathcal{J} \subset [J_{\mathrm{lo}}, J_{\mathrm{hi}}]$（默认素数 $J \in (N^{1/7}, 2N^{1/7}]$，$\beta = \mathbf{1}_{\mathbb{P}}$）；任意单位模符号 $\varepsilon(J) \in \{\pm 1\}$ | §7 |
| $K$ | 覆盖 $C$-值域的二进壳层数 $K := \lfloor\log_2(C_{\max}/C_{\min})\rfloor + 1$（严格二进 $J \in (N^{1/7}, 2N^{1/7}]$ 且 $A \in I_N$ 时比值 $4$，$K = 2$） | §4.2, §7 |
| $a_C(N; b_1, w)$ | $C$-纤维和 $\mu(C)\sum_{J : (N-JC,J,C)\in\mathcal{B}_N} w(N-JC, JC)\,b_1(N-JC, J)$ | §4.2 |
| $\Phi_{\mathrm{JLT}},\; \mathcal{D}_{\mathrm{JLT}},\; \mathcal{O}_{\mathrm{JLT}}$ | $\Phi_{\mathrm{JLT}} := \sum_C |a_C|^2 = \mathcal{D}_{\mathrm{JLT}} + \mathcal{O}_{\mathrm{JLT}}$（对角项 + 2 点仿射非对角项） | §4.2 |
| $a_{23},\; a_{108},\; D_{S_3}$ | 权 1 层 23 $S_3$ 尖形式 $\eta(z)\eta(23z)$；$\mathbb{Q}(\sqrt[3]{2})$ 层 108 完整 Artin 迹；**带号**多项式 $D_{S_3}(n) := a_{23}(n)^2 - a_{23}(n) - \chi_{-23}(n) - 1$ | §3.1 |
| $\kappa_p(A, B),\; \delta_p^\times(J, C)$ | $p$-进加法总进位数 $(s_p(A)+s_p(B)-s_p(A+B))/(p-1)$；乘法进位奇偶缺损 $(s_p(JC)-s_p(J)-s_p(C))\bmod 2$ | §3.2 |
| $w_-,\; w_{\mathrm{evil}},\; \Delta_{13},\; \Delta_{1234}$ | Selberg 对手 $1-\lambda(X)\lambda(Y)$；规范 `IP-55` 对手 $1-\mathbf{1}_{A\in\mathbb{P}}\mu(C)$；$(P_1, P_3)^2$ 守恒交换；5 类零核扰动 | §2, §4 |
| $a_D,\; Z_c^{(a_D)},\; \widetilde{\mu}_N$ | 单变量二次仿冒 $\mu^2\chi_D$；一致仿冒 $\sum'(\Sigma_A(d)-c)a_D(A/d)$；固定 $N$ 反射仿冒 $-\lambda(N-A)$ | §2, §4, §7 |
| $M_{\mathrm{cap}},\; \mathcal{P}_{\mathrm{zero}}$ | 动态 `Reopt` 盒界 $0 \le w \le M_{\mathrm{cap}}$ 及零哥德巴赫多胞体（$w(P_1,P_1)=0$、`DIV(1..floor(sqrt(N)))`、`PM`） | §5 |

---

## 2. 均值锁对偶定理及精确边界条件 (`[T]`，Suite 1)

在 $\mathcal{B}_N$ 上，单个条件 $\mu^2(AJC) = 1$ 结合 $A + JC = N$ 自动保证 $A, J, C$ 两两互素且 $\gcd(AJC, N) = 1$（任意公素因子 $p \mid (AJC, N)$ 必同时整除 $A$ 与 $JC$，矛盾于 $\mu^2(AJC)=1$）。对任意复值可观测量 $\Phi(A, J, C)$ 定义双线性奇偶泛函
$$S(\Phi; w, f) := \sum_{(A, J, C) \in \mathcal{B}_N} w(A, JC)\,\Phi(A, J, C)\,f(A)\,f(JC).$$

**定理 2.1（`[T]` 均值锁对偶、$q \equiv 1 \pmod 4$ 变号与非平方自由分裂）**：
1. **无条件 $w_-$ 恒等式**：在 $\mathcal{B}_N$ 上，因 $\mu^2(AJC) = 1$ 且 $w_-(A, JC) = 1 - \lambda(A)\lambda(JC) = 1 - \mu(A)\mu(JC)$，恒有
   $$\Delta_{w_-}(\Phi) := S(\Phi; w_-, \mu) - S(\Phi; 1, \mu) \;=\; -\sum_{(A, J, C) \in \mathcal{B}_N} \Phi(A, J, C).$$
2. **二次仿冒 $a_D = \mu^2\chi_D$ 的精确符号律**：若基本判别式 $D \mid N$ 且 $(D, AJC) = 1$，则 $a_D(A)a_D(JC) = \chi_D(-1)$，故
   $$S(\Phi; 1, a_D) \;=\; \chi_D(-1)\sum_{(A, J, C) \in \mathcal{B}_N} \Phi(A, J, C) \;=\; -\chi_D(-1)\,\Delta_{w_-}(\Phi).$$
   - 当 $4 \mid N$（取 $D = -4$）、$N = 2q$ 且 $q \equiv 3 \pmod 4$（取 $D = -q$），或 $N = P_6\# = 30030 \equiv 2 \pmod 4$ 时取**合法奇判别式** $D \in \{-3, -7, -11, -15015\}$（绝不可用 $\chi_{-4}$，因 $4 \nmid 30030$ 给出 $+1$ 而非 $-1$ 阻塞仿冒！），均有 $\chi_D(-1) = -1$，从而精确成立 **$S(\Phi; 1, a_D) = \Delta_{w_-}(\Phi)$**。
   - 当 $N = 2q$ 且 $q \equiv 1 \pmod 4$（例如 `20018`，Suite 1.1 $|\mathcal{B}_N|=1219$）时，$\chi_q(-1) = +1$，**精确变号为 $S(\Phi; 1, a_q) = +\sum_{\mathcal{B}_N}\Phi = -\Delta_{w_-}(\Phi)$**；并且对 $N = 2q$（$q \equiv 1 \pmod 4$），$\chi_q, \chi_{-4}, \chi_{-4q}$ 在全部互素奇对 $A + B = 2q$ 上乘积恒为 $+1$，不存在任何导子整除 $4q$ 的实特征给出 $-1$。
3. **放松 $\mu^2(AJC) = 1$ 时的精确分裂**：
   - 若放松为 $\gcd(A, C)=1, \mu^2(A)=\mu^2(C)=1$，则在 $N = 4m$ 上允许 $2 \mid A, J = 2$（如 $6 + 2\cdot 47 = 100$），给出 $a_{-4}(6)a_{-4}(94) = 0 \neq -1$；
   - 若允许非平方自由 $A, C$（Suite 1.2 在 $N = 1000$ 上共 `195` 个两两互素奇三元组，其中 `156` 个无平方因子），恒等式分裂为
     $$\Delta(w_\lambda, \mu) \;=\; S_{a_{-4}} \;=\; \Delta(w_\mu, \lambda) \;=\; -156 \;\neq\; \Delta(w_\lambda, \lambda) \;=\; -195.$$

---

## 3. 机制 1 与机制 2：非阿贝尔 $S_3$ 扭转、$p$-进进位能量与动态 `Reopt` 绕过 (`[T]/[C]/[X]`, Suites 2–3)

### 3.1 非阿贝尔 $S_3$ 尖形式（$a_{23}, a_{108}$）、$J=3$ 反例与 $D_{S_3}$ 精确矩 (`[T]`, Suite 2)

取权 1 层 23 $S_3$ 尖形式 $f_{23}(z) = \eta(z)\eta(23z) = \sum a_{23}(n) q^n$（Suite 2 经 Euler 五边形级数独立展开，与 $x^3-x-1$ 在 $\mathbb{F}_p$ 上根数 $p \le 1000$、$a_{23}(23)=1$、Hecke 律 $a(p^2)=a(p)^2-\chi_{-23}(p)$ 及互素乘性逐项吻合）以及三次域 $K_{-108} = \mathbb{Q}(\sqrt[3]{2})$ 的完整层 108 Artin 迹 $a_{108}(n)$（分歧副特征 $\chi_{108}(2)=\chi_{108}(3)=0$；$[1, 30000)$ 内共有 `244` 个非平方自由非零值如 $a_{108}(25)=+1$，且 $a_{108}(n)\neq 0 \implies n \equiv 1 \pmod 3$）。

**定理 3.1（`[T]` 经敌对反审修净的非阿贝尔 $S_3$ 三定理）**：
1. **模 3 支撑消零的充要条件（`3 \nmid J`）**：在 $N \equiv 1 \pmod 3$ 上，$a_{108}(A)a_{108}(C) \equiv 0$（甚至对非平方自由 $A, C$ 的完整 Artin 迹亦成立）**当且仅当 $3 \nmid J$**（对素数 $J > 3$ 即在 $J > N^{1/7}$ 且 $N > 3^7 = 2187$ 时自动满足）。当 **$J = 3$** 时恒等式被显式反例击破：$N = 2^8 = 256$ 上三元组 $(A, J, C) = (127, 3, 43) \in \mathcal{B}_{256}$ 给出 $a_{108}(127)a_{108}(43) = 2\cdot 2 = 4 \neq 0$；含 $J=3$ 时 $N = 2^{14}$ 有 `87` 个非零三元组、$N = 20014$ 有 `105` 个非零三元组。
2. **平方自由乘性满支撑非阿贝尔仿冒 $f_{\mathrm{na},D}^{(\mathrm{full})}$ 的 100% $L^1$ 饱和**：对任意合法奇符号二次特征（$\chi_D(-1)=-1, D\mid N$，在 $P_6\#=30030$ 上取 $D=-3$ 而非 $-4$），定义**平方自由上乘性**函数（注意 $f_{\mathrm{na}}(p^2) = 0 \neq f_{\mathrm{na}}(p)^2$，不可称为完全乘性函数）：
   $$f_{\mathrm{na},D}^{(\mathrm{full})}(n) := \mu^2(n)\chi_D(n)\prod_{p \mid n}\varepsilon_\rho(p), \qquad \varepsilon_\rho(p) := \begin{cases} \mathrm{sgn}(a_\rho(p)) & a_\rho(p) \neq 0,\\ +1 & a_\rho(p) = 0. \end{cases}$$
   则在全部素数 $J$（分裂或惰性）及所有 $a_\rho(A)a_\rho(C) \neq 0$ 的三元组上，$a_\rho(A)a_\rho(C)f_{\mathrm{na},D}^{(\mathrm{full})}(A)f_{\mathrm{na},D}^{(\mathrm{full})}(JC) = \chi_D(-1)\varepsilon_\rho(J)|a_\rho(A)||a_\rho(C)|$，逐 $J$ 精确饱和 100% $L^1$ 范数（在 $q \equiv 1 \pmod 4$ 时同步变号为 $+\varepsilon_\rho(J)$）。
3. **$D_{S_3}(n)$ 的带号性、精确 $3^k - 3$ 矩与 $N > 23^3$ 门槛**：令 $D_{S_3}(n) := a_{23}(n)^2 - a_{23}(n) - \chi_{-23}(n) - 1$。
   - 对一切素数 $p \neq 23$ 精确有 $D_{S_3}(p) = 0$（验证全部 `668` 个 $p \le 5000, p \neq 23$），而 $D_{S_3}(23) = -1$；**$D_{S_3}(n)$ 本身是带号的**（$D_{S_3}(35) = -2$，$D_{S_3}(1) = -2$），只有 **$D_{S_3}(n)^2$** 非负。
   - 在独立 Chebotarev $S_3$ 分布 $(1/6, 1/3, 1/2)$ 下，经精确有理数 `Fraction` 枚举验证，对全部 $k \ge 1$（$k=1 \dots 6$）精确成立 $\mathbb{E}[D_{S_3}(P_k)^2] = 3^k - 3$（$k=0$ 给 $D_{S_3}(1)^2 = 4 \neq 3^0 - 3$）；从而在 $\mathcal{R}(N^\kappa)$ 的 Poisson($\lambda = \log(1/\kappa)$) 模型下，相对 $w_-$ 分离以 $4\kappa^6 \to 0$ 崩塌。
   - 在 $\mathcal{R}(N^{1/3})$ 上 $w_-(X, Y) D_{S_3}(X)^2 D_{S_3}(Y)^2 \equiv 0$ 成立**必须要求 $N > 23^3 = 12167$**：反例 $N = 346 = 23 + 17 \cdot 19$（$17 > 346^{1/3}$）给出 $w_- D_{S_3}(23)^2 D_{S_3}(323)^2 = 2 \cdot 1 \cdot 4 = 8 \neq 0$。

### 3.2 2-进进位律、$E_{\mathrm{carry}}^{(3)}$ 与独立 Dykstra `PIN_B_N = 1` 绕过 (`[T]/[C]`, Suite 3)

1. **精确 2-进进位律（`[T]`）**：对全部 $k \ge 2$ 与全部 $1 \le A < 2^k$（Suite 3.1 穷举 $k = 2 \dots 13$ 全部整数验证），精确成立
   $$\kappa_2(A, 2^k - A) \;=\; k - v_2(A),$$
   故对全部奇数 $A$ 恒等于 $k$（零方差坍缩），而对偶数 $A = 2^{k-1}$ 仅产生 $1$ 次进位。单变量步进律 $c_r^{(b)}(A, N - A) = \mathbf{1}_{(A \bmod b^r) > (N \bmod b^r)}$ 对任意整数底 $b \ge 2$（含 $b^r \mid A$）均精确成立；Hensel 2-进锁定 $v_2(A-1) = v_2(JC+1)$（当 $\min < k$）恒成立。
2. **碱基 3 进位纤维能量 $E_{\mathrm{carry}}^{(3)}$ 与动态 `Reopt` 彻底绕过（`[C]/[X]`）**：在 $P_6\# = 30030$ 改用合法奇仿冒 $D = -3$ 恢复均值锁对偶后，$E_{\mathrm{carry}}^{(3)}/|\mathcal{B}_N|$ 在 `20014`（`156x/164x`）、`100046`（`360x/342x`）、`65536`（`469x/439x`）与 `30030`（`48x/37x`）上实现显著静态分离。然而，在同时施加 $d \le \lfloor\sqrt{N}\rfloor$ 全除子、精确素数边际、全部碱基 3 进位桶、$D_{S_3}^2 \otimes D_{S_3}^2$ 及**强行钉死 $w \equiv 1$ 于 100% $\mathcal{B}_N$（`PIN_B_N = 1`）**的约束下，独立 Dykstra 交替投影求解器（同时检查无序与精确有序重数）全部给出严格非负零哥德巴赫可行解：

| 偶数中心 $N$ | 家族 | 无序素数对数（注） | 钉死 $\mathcal{B}_N$ 对数 | 自由对数 | 独立 Dykstra 残差 | 权重范围 $w \ge 0$ |
|---|---|---:|---:|---:|---:|---|
| `2038` | $2q$（$q=1019$） | `33`（$r_{\mathbb{P}} = 65$ 奇数，含 $1019+1019$） | 88 | 897 | `1.82e-12` | `[0.678, 1.50]` |
| `2020` | $4M_{\mathrm{odd}}$ | `41` | 65 | 903 | `2.50e-12` | `[0.405, 1.74]` |
| `2310` | $P_5\#$ | `114` | 12 | 1,028 | `8.44e-09` | `[0.000, 15.57]` |
| `4096` | $2^{12}$ | `53` | 109 | 1,885 | `1.09e-11` | `[0.779, 1.42]` |

---

## 4. 机制 3 深化：$\mathcal{O}_{\mathrm{JLT}}(2^k; Z_c)$ 精确代数、静态同步分离与 $\Delta_{1234}$ 零核 (`[T]/[C]`, Suite 4)

### 4.1 逐点 $Z_c$ / $Z_{\mathrm{a2}}$ 精确表与奇偶投影定理 (`[T]`)

**定理 A.1（`[T]` $Z_c = Z_0 - c\tilde{\mu}$ 逐点分解与边界律）**：对全部无平方因子整数 $n \ge 2$（Suite 4 穷举全部 `42,555` 个 $2 \le n \le 70{,}000$ 核验误差 $< 10^{-14}$，并与 `SV-124` Option-B 恒等式 $p_1 = Z_c + U_c$ 误差 $< 10^{-14}$）：

| $n$ 的类别（$\mu^2(n)=1$） | $\mu(n)$ | $Z_0(n)$ | $-\tilde{\mu}(n)$ | $Z_c(n) = Z_0 - c\tilde{\mu}$ | $Z_{1/2}(n)$ | $Z_1(n)$ |
|---|---:|---:|---:|---:|---:|---:|
| $P_1$（$p$） | $-1$ | $0$ | $+1$ | $+c$ | $+1/2$ | $+1$ |
| $P_2$（$p_1 < p_2$） | $+1$ | $-x_1$ | $0$ | $-x_1$ | $-x_1$ | $-x_1$ |
| $P_3^{\mathrm{unbal}}$（$x_3 > 1/2$） | $-1$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $P_3^{\mathrm{bal}}$（$x_3 < 1/2$） | $-1$ | $+1$ | $-2$ | $1 - 2c$ | $0$ | $-1$ |
| $P_4^{\mathrm{unbal}}$（$x_4 > 1/2$） | $+1$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $P_4^{\mathrm{bal}}$（$x_4 < 1/2$） | $+1$ | $\min(2x_1, 1-2x_4) > 0$ | $0$ | $Z_0(n) > 0$ | $Z_0(n)$ | $Z_0(n)$ |

*边界说明与勘误*：
- 仅 $P_4$ 上 $\tilde{\mu}$ 恒零；在 $P_5^{\mathrm{bal}}$ 上 $\tilde{\mu}(11\cdot 13\cdot 17\cdot 19\cdot 23) = -6 \neq 0$；而在非平方自由数上原始除子式给出 $\tilde{\mu}(9) = -1/2 \neq 0$，故必须显式限定 $\mu^2(n) = 1$。
- 截断 $1/3$ 的 Atom II 标记 $Z_{\mathrm{a2}}(n) := -\sum'_{\Sigma_n(d) \le 1/3}\mu(n/d)$ 在 $P_3^{\mathrm{bal}}$ 上的**精确值域为 $\{-1, 0\}$**（$x_1 < 1/3 < x_3 < 1/2 \implies x_1 + x_2 > 1/2 > 1/3$，故 $x_2 < 1/3 \implies -1$，计 `754` 个；$x_2 > 1/3 \implies 0$，计 `2,229` 个），**绝不取 $-2$**。

**定理 A.2（`[T]` 渐近零均值与精确奇偶投影常数）**：由 $p_1 = Z_c + U_c$ 得 $\mu(A)Z_c(A) = -p_1(A) - \sum'_{\Sigma_A(d)\le 1/2}\mu(A/d)(1-c-\Sigma_A(d))$，从而与 $c$ 无关地有
$$\mathbb{E}_{A \in I_N \cap \mathcal{R}(y)}\bigl[\mu(A)Z_c(A)\bigr] \;=\; -\mathbb{E}_{A \in I_N \cap \mathcal{R}(y)}\bigl[p_1(A)\bigr] + O_c\!\left(\rho\!\left(\frac{1}{2\kappa}-1\right)\right),$$
其精确主项为：
- 在 $y = N^\kappa$ 处等于 **$-\kappa e^\gamma(1 + o_{\kappa\downarrow 0}(1))$**；
- 在 $y = 2$ 处：在全体奇数 $I_N \cap \mathcal{R}(2)$ 上主项为 **$-\frac{2}{\log N}$**（在 $2^{16}$ 实测 `-0.19235` vs $-2/\log(N/2) = -0.19237$），在奇无平方因子数上主项为 **$-\frac{\pi^2}{4\log N}$**（在 $2^{16}$ 实测 `-0.23737` vs $-\pi^2/(4\log(N/2)) = -0.23731$），而非 $-\frac{1}{\log N}$。

### 4.2 JLT $K$-壳层抬升、Siegel 零点变号律与有效中心 $2^{16}$ 的静态同步分离 (`[T]/[C]`)

1. **三项精确代数恒等式（Suite 4.1）**：
   - 反自对偶 Hermite–Gaussian Poisson 恒等式在奇无平方因子 $\ell \equiv 1 \pmod 4$ 上精确成立（最大误差 `8.9e-16`），在非平方因子 $\ell = 9$ 上失效；
   - $\mathrm{SL}_2(\mathbb{Z})$ 连分数抬升 $MC - N q_{\ell-1} = (-1)^\ell$、$N p_{\ell-1} - M A = (-1)^\ell J$ 与 Jacobi 互反律在 100% 三元组上精确成立；模 8 塌缩在 $N = 2q$ 且 $(C, 2q)=1$ 时对 $q \equiv 3,7 \pmod 8$ 给出 $\chi_{-8}(C)$、对 $q \equiv 1,5 \pmod 8$ 给出 $\chi_{+8}(C)$。
   - **Siegel 零点在 $N = 2q$ 上的精确变号律**：当 $\chi_{\mathrm{Sgl}}(p) = -1$（$p \le \sqrt{N}$）时，对一切 $(A, J, C) \in \mathcal{B}_{2q}$ 精确成立
     $$Z_c^{(\mathrm{Sgl})}(A)\,a_{\mathrm{Sgl}}(C) \;=\; -\chi_{\mathrm{Sgl}}(-1)\,\mu(A)\,Z_c(A),$$
     即在 $q \equiv 3 \pmod 4$（`20014`）取 $+\mu(A)Z_c(A)$，在 $q \equiv 1 \pmod 4$（`20018`）**精确反号为 $-\mu(A)Z_c(A)$**。
2. **精确支撑卫生与非二进 $K$-壳层 JLT 上界**：
   - 非对角项 $\mathcal{O}_{\mathrm{JLT}}$ 必须显式保留 **$\mu^2(C)\mathbf{1}_{\gcd(C, J_1 J_2 N)=1}$**（在 $2^{16}, J \in [5,17]$ 处精确整数和为 $\mathcal{O}_{\mathrm{exact}} = -100$，漏掉该支撑条件即畸变为 `-184`）。
   - 因 $C = (N-A)/J$ 跨度非单一二进区间（即使严格二进 $J \in (N^{1/7}, 2N^{1/7}]$ 且 $A \in I_N$，比值仍为 $4$，需 $K = 2$ 个二进壳层），结合 Cauchy–Schwarz，原始 JLT 常数 `25`（`arXiv:2612.48721v1`）、高斯宽度优化常数 `14.07` 与消去 $\Gamma$ 变分优化常数 `7.9988` 均以 **$C_{\mathrm{JLT}}\cdot K$** 形式进入：
     $$\sum_{d \sim D}^\flat \bigl|\mathcal{S}_d(N; b_1)\bigr|^2 \;\le\; 7.9988\,K\,(D + C_{\max})\,\Phi_{\mathrm{JLT}} \;\le\; 14.07\,K\,(D + C_{\max})\,\Phi_{\mathrm{JLT}} \;\le\; 25\,K\,(D + C_{\max})\,\Phi_{\mathrm{JLT}}$$
     （对正负平方自由 $\pm d$ 经吸收 $(-1/C)$ 同样成立；Suite 4.2 逐壳层及总和验证 `JLT(7.9988K) = 0.00004 <= 1`）。
3. **真全局质量守恒 $\Delta_{13}$ 仅在 $N_{33} \ge N_{11}$ 的合法中心有效**：真全局零哥德巴赫交换权 $w(1,3)=1+N_{11}/N_{13},\; w(3,3)=1-N_{11}/N_{33}$ 仅在 $N_{33} \ge N_{11}$ 时非负且质量守恒（`leak = 0`）。Suite 4 核验 `4096, 16384, 2310, 30030, 20014` 均满足 $N_{33} < N_{11}$（不可使用截断或玩具增量冒充 $\Delta_{13}$），唯 **`100046`**（$\mu$: `1.0615 vs 1.0170`）与 **`2^{16} = 65536`**（$\mu$ 于 `[5,17]`: `1.0355 vs 0.9722`；下表 `[5,29]` 全权同步分离）严格守恒合法：

| 中心 $N = 2^{16}$（$|\mathcal{B}_N|=4486$，真全局 $\Delta_{13}$ 零渗漏） | `true` | `w_-` | `w_evil` | 真全局 `Delta_13` | `a_{-4} / a_{-8} / a_{+8}`（自归一） |
|---|---:|---:|---:|---:|---|
| $\mu$ | 1.015 | 3.143 | 1.290 | 1.075 | `0.588 / 0.894 / 0.632` |
| $Z_{0.5}$ | 1.016 | **2.406** | **1.652** | **1.475** | **`0.678 / 0.949 / 0.815`** |
| $Z_{0.94}$ | 0.991 | **2.065** | **1.684** | **1.440** | **`0.764 / 0.963 / 0.872`** |
| $Z_{1.0}$ | 0.989 | **2.047** | **1.672** | **1.421** | **`0.770 / 0.964 / 0.876`** |
| $Z_{\mathrm{a2}}$ | 0.986 | 2.014 | 1.408 | 1.266 | `1.007 / 0.983 / 1.021` |

### 4.3 定理 A.3：精确 $\det M_4 = -2$ 与 5 类 $\Delta_{1234}$ 零核 (`[T]`, Suite 4)

**定理 A.3（`[T]` 4 类满秩刚性与 5 类 $\Delta_{1234}$ 零空间）**：
1. 当 $P_4 = \emptyset$ 时，$(P_1, P_2, P_3^{\mathrm{bal}}, P_3^{\mathrm{unbal}})$ 上针对 $(1, \mu, Z_0, -\tilde{\mu})$ 的 $4\times 4$ 类矩阵满足**精确有理行列式（与 $\bar{x}_1$ 完全无关！）**
   $$\det M_4 \;=\; \det\begin{pmatrix} 1 & 1 & 1 & 1 \\ -1 & 1 & -1 & -1 \\ 0 & -\bar{x}_1 & 1 & 0 \\ 1 & 0 & -2 & 0 \end{pmatrix} \;=\; \mathbf{-2} \;\neq\; 0$$
   （第一行加第二行即得 $(0, 2, 0, 0)$，立刻消去第二列 $\bar{x}_1$）。
2. 当 $P_4 \neq \emptyset$ 时，因 $\tilde{\mu}(P_4) \equiv 0$，5 类矩阵获得精确 1 维有理零空间 $\Delta_{1234}$：
   $$\Delta m_{3b} = +\tfrac{1}{2}\Delta m_1,\quad \Delta m_{3u} = -\tfrac{3}{2}\Delta m_1,\quad \Delta m_2 = +\frac{\Delta m_1}{2(\bar{x}_1 + \bar{z}_4)},\quad \Delta m_4 = -\frac{\Delta m_1}{2(\bar{x}_1 + \bar{z}_4)}.$$
   该代数零核在 $\mathbb{Q}$ 上零误差同时消去 $(1, \mu, Z_0, -\tilde{\mu})$（从而对一切 $c \in \mathbb{R}$ 同步消去 $\mu$ 与 $Z_c$），且随 $N \to \infty$ 渐近非负；**但必须诚实注明有限尺度边界**：在 $N = 2^{16}$ 上 $P_4$ 计数过小，施加 100% 完整零哥德巴赫亏空 $\alpha_1 = N_{11}/N_{13}$ 会严重破坏非负性（$w(P_4) = -2.932 < 0$，$w(P_3^{\mathrm{unbal}}) = -0.308 < 0$），且纯类级 $\Delta_{1234}$ 本身不保持全局 `DIV(d)`。真正无缺陷的有限尺度动态击破由下节凸二次规划给出。

---

## 5. 动态敌手 `Reopt` 凸二次规划证伪与粗糙度悬崖精确整数 Farkas 证书 (`[X]/[C]`, Suites 5–6)

### 5.1 独立 Dykstra + SPG 凸二次规划与零正则化凸对偶下界 (`[C]`, Suite 5)

在零哥德巴赫多胞体 $\mathcal{P}_{\mathrm{zero}} := \{0 \le w \le M_{\mathrm{cap}},\; w(P_1, P_1)=0,\; \mathrm{DIV}(1..\lfloor\sqrt{N}\rfloor),\; \mathrm{PM}\}$ 上直接极小化 $\Phi_{\mathrm{JLT}}(w) = \|Lw\|_2^2$。对任意可行点 $w \in \mathcal{P}_{\mathrm{zero}}$、任意 $u$ 与对偶向量 $y_d$，展开 $\frac{1}{2}\|L(w-u)\|_2^2 \ge 0$ 并加 $\langle y_d, b - Aw\rangle = 0$ 得**严格零正则化弱对偶下界**：
$$\frac{1}{2}\|Lw\|_2^2 \;\ge\; y_d^T b - \frac{1}{2}\|Lu\|_2^2 - M_{\mathrm{cap}}\sum_j \max\bigl(0,\; (A^T y_d - L^T L u)_j\bigr) \qquad \forall w \in \mathcal{P}_{\mathrm{zero}}.$$

Suite 5 用独立 Dykstra 交替投影 + Barzilai–Borwein 谱投影梯度给出全部 12 组精确证书（全部满足残差 `Ae < 1e-10`、$0 \le w \le M_{\mathrm{cap}}$ 及严格 `LB <= Phi*`）：

| 中心 $N$ | 空间 | 覆盖阶段 | 目标权 | 盒界 $M_{\mathrm{cap}}$ | $\Phi^*/\Phi_1$ | 零正则化对偶 `LB`/$\Phi_1$ | $\max w$ | 结构结论 / 非平方自由路由 |
|---|---|---|---:|---:|---:|---:|---:|---|
| `1024` | `FULL` | `S1` ($v=1/7$) | $Z_1$ | 3.0 | **`0.0000`** | `0.0000` | 1.976 | 单窗完全归零 |
| `1024` | `FULL` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | **`0.0870`** | `0.0676` | 3.000 | 非平方自由路由 **`+120%`** |
| `1024` | `PURE_SQF` | `S2` ($J \le N^{1/4}$) | $Z_1$ | 3.0 | **`0.9410`** | `0.8644` | 3.000 | 仍 $< 1$ |
| `1024` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | `1.2372` | `1.2304` | 3.000 | $P_4 = \emptyset$（$1155 > 1024$） |
| `1024` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | **10.0** | `1.1838` | **`1.1222 > 1`** | 5.450 | 严格内点，非盒界假象！ |
| `1024` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | `ALL3` | **10.0** | `1.0883` | **`1.0521 > 1`** | 4.831 | 严格内点，验证 $\det M_4 = -2$ |
| `2048` | `FULL` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | **`0.0314`** | `0.0000` | 3.000 | 非平方自由路由 **`+234%`** |
| `2048` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | **`0.6647`** | `0.6427` | 3.000 | $P_4 \neq \emptyset$ 立刻跌破 `1`！ |
| `4096` | `FULL` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | **`0.0714`** | `0.0000` | 3.000 | 非平方自由路由 **`+178%`** |
| `4096` | `PURE_SQF` | `S2` ($J \le N^{1/4}$) | $Z_1$ | 3.0 | **`0.4337`** | `0.4071` | 3.000 | 继续下滑 |
| `4096` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | $Z_1$ | 3.0 | **`0.6062`** | `0.5595` | 3.000 | 严格 $< 1$，证伪独立推出 `1+1` |
| `4096` | `PURE_SQF` | `S3` ($J \le \sqrt{N}$) | `ALL3` | 3.0 | **`0.6743`** | `0.6066` | 3.000 | 联合 $\{\mu, Z_0, \tilde{\mu}\}$ 仍严格 $< 1$ |

### 5.2 粗糙度悬崖 $\mathcal{R}(y)^2$（75/75 独立 Phase-I 单纯形与修复后的精确整数 Farkas，Suite 6）

在 $\{1024, 2048, 4096, 2038, 2310\} \times \{y = 2, 3, 5\} \times \{\mathrm{marg}, +\mu, +Z_1\mu, +Z_1 Z_1, +\mathrm{all3}\}$ 共 **75 组线性规划**上，独立 Phase-I 单纯形法给出 100% 一致的可行 / Farkas 不可行判决（全部可行误差 `< 1e-11`）：
1. **$y = 3$ 处对称双侧 $D(Z_c, Z_c)$ 决定性跃迁**：因 $5\cdot 7\cdot 11\cdot 13 = 5005 > 4096 \implies P_4 = \emptyset$，在 `2048, 4096, 2038` 上单侧 `+mu` 与 `+Z1*mu` **均保持可行**，加入对称双侧 **`+Z1*Z1`** 后三者全部翻转为 `INFEASIBLE_FARKAS`，印证 `SV-124` 必须配对对称 $D(Z_c, Z_c)$ 与 Atom II。
2. **修复 `P_5# = 2310, y = 2` `+mu` 因果机制（精确整数 Farkas）**：`+mu` 不可行的真正原因**绝非** "$N_{33} < N_{11}$"（Suite 6 用精确 `Fraction` 原始解证出 `2038` 在 $N_{33}=3 \ll N_{11}=33$ 下、`4096` 在 $N_{33}=7 \ll N_{11}=53$ 下均 `+mu FEASIBLE` 且误差严格为 `0`！）。真正障碍在于 $13\cdot 17\cdot 19 = 4199 > 2310$ 迫使 **$N_{1, \mathrm{odd}\ge 3} = 0$**，删去 $(1, +1)$ 顶点，触发精确整数 Farkas 对偶向量 **$u = (2, -4, -1)$**（作用于 `(tot, pm, 2*mu*mu)`，等价于 `(tot, pm, mu*mu)` 上的 $(1, -2, -1)$），在全部允许对上满足 $u^T A_j \ge 0$ 且 **$u^T b = -828 < 0$**（与 $N_{33}$ 完全无关）。
3. **修复 `y = 5` `marg` 因果机制（精确整数 Farkas）**：5 个中心上 $N_{3+} = \{1024:1,\; 2048:3,\; 4096:10,\; 2038:2,\; 2310:5\}$ **无一为零**（`2310` 上甚至存在双 $P_3$ 对 `1001 + 1309`）。`marg` 不可行的精确整数 Farkas 证书为 **$u = (1, -1)$**，满足 **$u^T b = N_{\ge 2, \ge 2} - N_{11, \mathrm{off}} \in \{-15, -16, -15, -14, -56\} < 0$**。

---

## 6. 奇偶相位因式分解、模 $q$ 伪装锁与 JLT $\omega(\log N)$ 稀疏惩罚 (`[T]/[C]`, Suites 7–8)

### 6.1 定理 B.1：奇偶相位因式分解与素数 $J$ 二分 (`[T]`)

在满足 $\mu^2(AJC)=1$ 的 $\mathcal{B}_N$ 上（若放松 $\mu^2(A)=1$ 则公式中的 $\mu b_1$ 在 $2^{16}$ 上有 `318` 个非平方自由反例，须改写为 $\lambda b_1$），对任意斜率权 $\beta(J)$ 精确有
$$a_C(N; b_1, \beta, w_-) \;=\; a_C(N; b_1, \beta, 1) - \sum_{J \in \mathcal{J}_C} \beta(J)\lambda(J)(\mu b_1)(N - JC).$$
代入固定 $N$ 非乘性反射仿冒 $\widetilde{\mu}_N(A) := -\lambda(N - A)$ 得精确恒等式（**计数集必须显式包含 $\mu^2(N - J_i C)=1$ 与 $N - J_i C \in I_N$**，漏写二者会使 $\mathcal{O}_{\mathrm{ref}}$ 虚增 `16.6x`：`9246 -> 153082`）：
$$\mathcal{O}_{\mathrm{JLT}}(N; \widetilde{\mu}_N, \beta) \;=\; \sum_{J_1 \neq J_2 \in \mathcal{J}} \beta(J_1)\lambda(J_1)\,\beta(J_2)\lambda(J_2)\;\#\Bigl\{C : \mu^2(C)=1,\,(C, J_1 J_2 N)=1,\, C \in \mathcal{R}(y),\, \forall i,\; A_i := N - J_i C \in I_N \cap \mathcal{R}(y),\; \mu^2(A_i)=1\Bigr\}.$$

Suite 7.1 在 $N = 2^{16}, J \in [5, 59]$ 验证（恒等式误差 `< 1e-12`）：
- **素数 $J$（$\beta = \mathbf{1}_{\mathbb{P}}$）**：$\lambda(J) \equiv -1$ 相干锁死，`ref_mimic = 2.644`；
- **严格平方自由奇 $J$**（剔除非平方自由 `[9, 25, 27, 45, 49]`）：`ref_mimic = 0.872 < 1`（全体奇 $J$ 为 `0.609 < 1`）；
- **带号奇 $J$（$\beta = \lambda$）**：恢复相干，`ref_mimic = 5.456`。

由此可见，$\mathcal{O}_{\mathrm{JLT}}(2^k; \mathbf{1}_{\mathbb{P}}, b_1)$ 之所以能把 $w_-$ 拉爆，**完全依赖素数限制 $\beta = \mathbf{1}_{\mathbb{P}}$ 锁死 $\lambda(J) = -1$**；任何现有 2015–2026 年的 Chowla 引擎（MRT 2015/2019、Tao 2016 / Tao–Teräväinen 2018–19、`openai/math` Family 007 2026 固定移位 $k=2$、`Vlado-V/ordinary-chowla` 2026 GRH 固定移位定性 $o(N)$）均无法直接绕开这一固定中心 $2^k$、增长素数斜率消除子 $J_2 m_1 - J_1 m_2 = 2^k(J_2 - J_1)$ 的反射奇偶壁垒。

### 6.2 定理 B.2：精确模 $q$ 伪装锁与 $a_{-3}$ 对 $Z_c$ 的同步放大 (`[T]`)

即使 $N = 2^k$ 消除了 Siegel 零点并压制了 2-进特征 $a_{-4}, a_{\pm 8}$，**奇素数导子 $q \nmid 2^k$ 的伪装特征依然在 $\mathcal{O}_{\mathrm{JLT}}(2^k)$ 上产生系统性偏置**：
1. **$q = 3$ 精确锁定**：在 100% 满足 $3 \nmid AJC$ 的三元组（验证 $k \in \{12, 14, 15, 16\}$）上，$A \equiv JC \equiv -2^k \pmod 3$，故 $\chi_{-3}(A) = \chi_{-3}(JC) = -(-1)^k$，乘积为 $+1$（伪装相干锁，非 $-1$ 奇偶仿冒）；而在 `3 | C` 纤维上 $\chi_{-3}(A) = +(-1)^k$ 恰好反号。剔除 `3 | C` 混入后，真单变量 $a_{-3}$ 在 $2^{16}$ 上的自归一比值为 **`1.333`**（混入 `3 | C` 虚高为 `1.668`），并且**真单变量 $a_{-3}$ 同样拉爆 $Z_c$**（`Z_1 = 1.203`，`Z_{0.5} = 1.262`），因为 $3 \nmid AJC$ 将 $\chi_{-3}(J)$ 锁死为 $-(-1)^k\chi_{-3}(C)$ 阻止 $J$-平均相消。
2. **一般奇素数推广**：对任意奇素数 $q$，精确条件期望为
   $$\mathbb{E}_{q \nmid AJC}\bigl[\chi_q(2^k - JC)\bigr] \;=\; -\frac{\chi_q(2^k)}{q - 2}$$
   （Suite 7.2 在 $2^{16}$ 上验证：$q=3 \mapsto -1.0000$ vs $-1$；$q=5 \mapsto -0.3343$ vs $-1/3$；$q=7 \mapsto -0.2034$ vs $-1/5$）。

### 6.3 JLT $\omega(\log N)$ 粗糙度稀疏惩罚与首个待证分析不等式 (`[T]/[N]`)

在 `SV-124` 要求的粗糙度 $y = N^\kappa$ 下（无论 $b_1 = \mu$ 或 $Z_c$，Suite 7.2 确认 $\mathbb{E}_{\mathcal{R}(7)}[Z_c^2] > 0.02$）：$|\mathcal{B}_N| \asymp_\kappa \mathfrak{S}(N)N/\log^3 N$，非对角 $L^1$ 尺度为 $\mathfrak{S}(N)^2 N^{8/7}/\log^5 N$。
- **普通 $C$-外层 Cauchy–Schwarz（仅 $d = 1$）**乘以 $\#\{C \in \mathcal{R}(N^\kappa)\} \asymp_\kappa N^{6/7}/\log N$，仅需任意 $o(1)$ 相对相消：$o_\kappa(\mathfrak{S}(N)^2 N^{8/7}/\log^5 N)$。
- **JLT 定理 1.1** 乘以全范围 $C_{\max} \asymp N^{6/7}$，浪费掉 $1/(\kappa\log N)$ 粗糙稀疏因子（Suite 7.2 实测 $2^{16}$ 上 $C_{\max}/|C|$ 随 $y = 2, 3, 5, 7$ 单调升至 `3.16 -> 5.39 -> 6.78 -> 8.34`，仅到 $y = 7$ 已付出 `2.64x` 惩罚），迫使相消门槛收紧整整一阶 $\log N$ 至 $o_\kappa(\mathfrak{S}(N)^2 N^{8/7}/\log^6 N)$。

**首个明确待证分析不等式（含任意单位模符号 $\varepsilon(J_1)\varepsilon(J_2)$）**：
由于 `SV-124` Atom I 要求控制绝对值和 $\sum_J J^{-1}|\mathcal{S}(1, J)|$（而非带号和 $|\sum_J J^{-1}\mathcal{S}(1, J)|$），在 $N = 2^k$ 上经 $C$-外层抬升闭合 Atom I（$u = 0, v = 1/7$，$b_1 \in \{\mu, Z_c\}$）归约到对**任意单位模符号 $\varepsilon(J) \in \{\pm 1\}$** 证明：
$$\left|\sum_{\substack{J_1 \neq J_2 \in (N^{1/7}, 2N^{1/7}] \\ J_1, J_2 \text{ 素数}}} \varepsilon(J_1)\varepsilon(J_2) \sum_{\substack{C \in \mathcal{R}(N^\kappa),\; \mu^2(C)=1,\; (C, 2J_1 J_2)=1 \\ A_i := 2^k - J_i C \in I_N \cap \mathcal{R}(N^\kappa),\; \mu^2(A_i)=1,\; (A_i, J_i C)=1}} b_1(A_1)\,b_1(A_2)\right| \;=\; o_\kappa\!\left(\frac{\mathfrak{S}(2^k)^2 N^{8/7}}{\log^{5 + \delta_{\mathrm{JLT}}} N}\right),$$
其中单点 $d = 1$ 的普通 $C$-外层 Cauchy–Schwarz 取 $\delta_{\mathrm{JLT}} = 0$，同时覆盖 $D \le N^{6/7}$ 二次扭转的 JLT 方案取 $\delta_{\mathrm{JLT}} = 1$（$K = 2$，常数 $7.9988 K = 15.9976$ 或 $14.07 K = 28.14$）。此外，Suite 8 独立确认素数阶乘 $P_5\#, P_6\#, P_7\#$ 在严格窗口 $(N^{1/7}, 2N^{1/7}]$ 上互素素数 $J$ 支撑为空，且全部 5 个奇数对照 `{95, 121, 1001, 1019}`（$r_{\mathbb{P}} = 0$）与 `105`（$r_{\mathbb{P}}/2 = 1$）均保持零误报。

---

## 7. 离线复算命令

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本完全自包含于本专题目录，零外部依赖、零网络请求、无墙钟断言，总运行时间约 `13s`（`< 18s`），退出码 `0`。

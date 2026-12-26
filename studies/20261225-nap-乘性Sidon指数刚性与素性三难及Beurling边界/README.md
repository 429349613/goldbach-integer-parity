# 乘性 Sidon 指数刚性、素性见证通用三难与 Beurling L2 相变边界

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py)

**首行状态声明：整数二元哥德巴赫猜想（固定偶数 $1+1$）仍未解决（OPEN）；本专题没有任何路线给出固定偶数的无条件 $1+1$ 下界。** 本专题在 2026 年学术基线——经典黎曼猜想（RH）与 GL(1) Dirichlet GRH 已证（Alpöge，2026 年 11 月，Lean FRO 机械验真，期刊同行评审中），以及整数 $\mathbb{Z}$ 上 $N$-平均普通 Chowla 猜想已证（`openai/math` Family 007 覆盖 $k=2$；`Vlado-V/ordinary-chowla` 在 GRH 下覆盖任意阶固定移位）——之下，建立四组自包含的结构定理与边界壁垒：（1）零 GRH 乘性 Sidon 指数刚性定理 W2.1（同步击穿全部 6 类零哥猜对手与 [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md) 的 `Enemy E**(tilt-P2/P3)`）及揭示比较刚性壁垒的 **第 7 类对手 $A_{\mathrm{del}}(N)$**；（2）统一 $(\theta, \alpha)$ 布尔–GRH 相变与 $1/\log N$ 次弧相干墙；（3）研究台公开题 `L-sieve-parity-u4-beurling-capacity-obstruction` 的 Beurling L2 唯一分解相变边界（定理 1.1–1.3 与显式无碰撞见证 $S_{\mathrm{UF}}$）；（4）覆盖 7 条非分解代数/自守素性见证路线的**通用三难元定理（Theorem M）**。

> **标签约定**：`[T]` 严格证明的定理或精确代数恒等式 · `[C]` 纯标准库精确有理/数值复算 · `[X]` 已证奇偶/解析障碍或证伪路线 · `[N]` 锐重启边界条件。

---

## 一、乘性 Sidon 指数刚性定理 W2.1 与第 7 类对手 $A_{\mathrm{del}}(N)$

### 1.1 定理 W2.1：零 GRH 对数粗糙截断刚性（击穿全部 6 类对手与 `Enemy E**(tilt-P2/P3)`）`[T]`

对任意布尔子集 $A \subseteq [2, N-1]$（指示函数 $\mathbf{1}_A \in \{0, 1\}$），定义纯组合、免因数分解的**非对角乘性能量**与**乘积三元组计数**：

$$
E_\times^{\mathrm{off}}(A) := \#\bigl\{(a,b,c,d)\in A^4 : ab = cd,\; \{a,b\}\neq\{c,d\}\bigr\} = E_\times(A) - \bigl(2|A|^2 - |A|\bigr),
$$

$$
T_\times(A) := \#\bigl\{(a,b,c)\in A^3 : a\le b,\; ab = c\bigr\}.
$$

由算术基本定理，真素数集精确满足 $E_\times^{\mathrm{off}}(\mathbb{P}) = 0$ 与 $T_\times(\mathbb{P}) = 0$。

**定理 W2.1（乘性 Sidon 指数刚性，`[T]`）**：设 $A \subseteq [2, N-1]$ 为任意布尔集合，满足非对角乘性能量 $E_\times^{\mathrm{off}}(A) \le E$ 与对数级粗糙度 $P^-(a) > y$（仅对素数 $\ell \le y$ 排除倍数；**零 GRH、零 $\mu$、零 $\zeta$-RH**）。则

$$
|A \setminus \mathbb{P}| \;\ll\; \frac{N}{y \log N} + N^{3/4} + N^{1/2}(\log N)^{3/4} E^{1/4}.
$$

特别地，当 $E = 0$（或 $E = o(N^2 / (\log N)^{11})$）、$y = C\log N$（或 $(\log N)^2$）且仅匹配总量 $|A| = \pi(N) + o(N/(\log N)^2)$ 时，立即强迫

$$
|A \triangle \mathbb{P}| = o\!\left(\frac{N}{(\log N)^2}\right) \;\Longrightarrow\; \bigl|r_A(N) - r_{\mathbb{P}}(N)\bigr| \le 2\,|A \triangle \mathbb{P}| = o\!\left(\frac{N}{(\log N)^2}\right).
$$

**自包含证明（精确 Kővári–Sós–Turán + Hölder $(\log N)^{3/4}$ 指数，`[T]`）**：将合数集 $C = A \setminus \mathbb{P}$ 分为 $C_1 = \{c \in C : P^+(c) > \sqrt{N}\}$ 与 $C_2 = \{c \in C : P^+(c) \le \sqrt{N}\}$。

1. **大素因子合数 $C_1$**：每个 $c \in C_1$ 唯一分解为 $c = mp$，其中 $p = P^+(c) \in (\sqrt{N}, N]$ 为素数且 $y < m < \sqrt{N}$。构造二分图 $H$（左部 $U = (y, \sqrt{N})$，右部 $V = \mathbb{P} \cap (\sqrt{N}, N]$，边 $(m,p) \iff mp \in A$）。$H$ 中每个 $C_4$ 环 $(m_1, p_1, m_2, p_2)$ 给出 $E_\times^{\mathrm{off}}(A)$ 中 8 个互异有序四元组 $(m_1 p_1)(m_2 p_2) = (m_1 p_2)(m_2 p_1)$。将 $U$ 分为 $J = O(\log N)$ 个二进块 $U_M = [M, 2M)$（$y/2 < M \le \sqrt{N}$），其邻域落入 $V_M = \mathbb{P} \cap (\sqrt{N}, N/M]$，满足 $|V_M| \ll \frac{N}{M \log N}$。因每条边对应规范分解，不同二进块的 $C_4$ 四元组在 $E_\times^{\mathrm{off}}(A)$ 中两两不交，故 $\sum_M T_M \le E$。由带超饱和的 Kővári–Sós–Turán 引理，
   $$
   |E(U_M, V_M)| \ll |U_M|\sqrt{|V_M|} + |V_M| + |U_M|^{1/2}|V_M|^{1/2} T_M^{1/4} \ll \sqrt{\frac{MN}{\log N}} + \frac{N}{M\log N} + \frac{N^{1/2}}{(\log N)^{1/2}} T_M^{1/4}.
   $$
   对 $J = O(\log N)$ 个块应用 $(4/3, 4)$-Hölder 不等式得 $|C_1| \ll \frac{N}{y \log N} + \frac{N^{3/4}}{\sqrt{\log N}} + N^{1/2}(\log N)^{1/4} E^{1/4}$。
2. **$\sqrt{N}$-光滑合数 $C_2$**：每个 $\sqrt{N}$-光滑合数 $c \le N$ 均存在规范分解 $c = uv$ 满足 $1 \le u \le N^{1/2}$ 且 $u \le v \le \min(N/u, N^{2/3})$（若存在素因子 $p \in (N^{1/3}, N^{1/2}]$ 则取 $u=p$，否则贪心乘素因子直至落入 $[N^{1/3}, N^{2/3}]$ 并在 $u > N^{1/2}$ 时互换）。按 $u \in [M, 2M)$ 分块，每块 $C_4$ 四元组由 $c_1 = u_1 v_1$ 唯一确定 $u_1$ 与块号 $M$，故 $\sum_M T_M \le E$。块上 KST 给出：对 $M \le N^{1/3}$ 为 $M N^{1/3} + N^{2/3} + N^{1/2} T_M^{1/4}$，对 $N^{1/3} < M \le N^{1/2}$ 为 $\sqrt{MN} + N/M + N^{1/2} T_M^{1/4}$。对 $J = O(\log N)$ 个块用 $(4/3, 4)$-Hölder 不等式：
   $$
   \sum_{j=1}^J N^{1/2} T_j^{1/4} \le N^{1/2} J^{3/4} \left(\sum_{j=1}^J T_j\right)^{1/4} \ll N^{1/2}(\log N)^{3/4} E^{1/4},
   $$
   从而 $|C_2| \ll N^{3/4} + N^{1/2}(\log N)^{3/4} E^{1/4}$。
3. **精确锐性见证 $A_{\mathrm{ext}}(y)$（`[T]` + `[C]`）**：取大于 $y$ 的最小素数 $q_0$，令
   $$
   A_{\mathrm{ext}}(y) := \bigl(\mathbb{P}\cap(y, N) \setminus (\sqrt{N}, N/q_0]\bigr) \;\cup\; \{q_0 p : \sqrt{N} < p \le N/q_0\}.
   $$
   其精确实现 $E_\times^{\mathrm{off}} = 0$、$T_\times = 0$、$P^-(a) > y$，且 $|C| = \pi(N/q_0) - \pi(\sqrt{N}) \sim \frac{N}{y \log N}$，证明主项 $\frac{N}{y\log N}$ 不可改进（在 $N=40{,}014$ 上对 $(y, q_0)=(7,11),(19,23),(50,53)$ 精确核验 `0` 非对角能量，合数个数精确为 `463, 224, 87`）。
4. **对称差收束**：由 $|A| = \pi(N) + o(N/L^2)$ 得缺失素数 $|D| = |C| + o(N/L^2) = o(N/L^2)$，于是 $|A \triangle \mathbb{P}| = o(N/L^2)$ 且 $|r_A(N) - r_{\mathbb{P}}(N)| \le 2|A \triangle \mathbb{P}| = o(N/L^2)$。$\blacksquare$

**相对已有刚性定理的指数级推进**：[IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md) 定理 T1 需模长 $\sqrt{N}/(\log N)^{22}$ + 完整 Dirichlet GRH；[IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md) 定理 2 需模长 $N^{1/3}$ + $\mu$ 奇偶 + $\zeta$-RH；下文第二节的纯 GRH 刚性改进仍需 $N^{0.45722}$ / $N^{0.47062}$ + GRH。定理 W2.1 无需任何 GRH / $\mu$ / $\zeta$-RH，仅凭 $E_\times^{\mathrm{off}} = 0$ 与对数截断 $y = C\log N$ 便**同步击穿全部 6 类对手与 `IP-30` 的 `Enemy E**(tilt-P2 / tilt-P3)`**：
- $w_-, w_+, w_{\mathrm{evil}}$ 违背 $f \le 1$ 且在合数支撑上携带巨量 $E_\times^{\mathrm{off}}$（$m \le 10^4$ 即达 `11,404–19,208`）；
- $f_{\mathrm{flip}}^{\mathrm{rand}}$ 违背 $f \le 1$（$L^2 - L^1 = r_{\mathbb{P}}(N)$）且加权乘性能量盈余为 $4\pi r + 2r^2 - O(r)$（`26.9M–418.3M`）；
- $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ 与 $S_\alpha$ 均被 $T_\times$ 与 $E_\times^{\mathrm{off}}$ 彻底击爆（$S_\alpha$ 的 $T_\times$ 达 `450–3,340`、$E_\times^{\mathrm{off}}(\le 10^4)$ 达 `102k–123k`）；
- **`IP-30` 的 `Enemy E**(tilt-P2)` 与 `Enemy E**(tilt-P3)`** 虽把修改藏在上半区间 $(N/2, N)$（从而满足 $T_\times(A) = 0$ 且逃过全部非主特征与 `tilt-P2` 的 $p \le N^{1/3}$ 主特征），但所插入的 $K = \lceil r_{\mathbb{P}}(N)/2 \rceil$ 个 $P_2/P_3$ 合数在 $N^2$ 内形成巨量四环 $C_4$，导致 $E_\times^{\mathrm{off}}(A) \gg 0$（复算脚本在 $N=40{,}014, 60{,}666$ 上实测两类上半区间替换均触发数万级非对角乘性能量碰撞）。

### 1.2 定理 W2.2（二次乘积交精确等价）与定理 W2.3（第 7 类对手 $A_{\mathrm{del}}(N)$）`[T]`/`[X]`

- **定理 W2.2（二次乘积交等价，`[T]`）**：记 $N = 2M$。由唯一分解，素数对 $a,b \in \mathbb{P}$ 满足 $ab = M^2 - t^2$（$0 \le t \le M-2$）当且仅当 $\{a,b\} = \{M-t, M+t\}$（即 $a+b=N$），故 $r_{\mathbb{P}}(N) = \#\{(a,b) \in \mathbb{P}^2 : ab \in \{M^2 - t^2\}\}$ 且严格 `0` 交叉分解（`cross = 0`）。相反，$S_\alpha$ 与 $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ 虽然 `diag = r(N) = 0`，却泄漏大量四因子交叉分解 $(q_1q_2)(q_3q_4) = (q_1q_3)(q_2q_4) = M^2-t^2$（`cross = 172, 278` 与 `68, 72`）。
- **定理 W2.3（第 7 类对手 $A_{\mathrm{del}}(N)$ 与比较刚性–存在性壁垒，`[T]`/`[X]`）**：从每个无序哥猜素数对 $\{p, N-p\}$ 中随机删去一个素数，得严格布尔纯素数子集 $A_{\mathrm{del}}(N) \subset \mathbb{P}$。其同时满足 $r_{A_{\mathrm{del}}}(N) = 0$、$T_\times = 0$、$E_\times^{\mathrm{off}} = 0$、`QuadProd cross = 0`、大于 $\sqrt{N}$ 处零合数，且由 Hoeffding 集中不等式满足全部非主 Dirichlet GRH 估计（$N=200{,}004$ 上 $\max_{q\le 47, \chi\neq\chi_0}|\Delta\chi|/\sqrt{N} = \mathbf{1.9054}$）。这与 [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md) 定理 4 完全贯通：加上 $|A| = \pi(N) + o(N/L^2)$ 排除 $A_{\mathrm{del}}(N)$ 时，定理 W2.1 仅能得到比较刚性 $|r_A(N) - r_{\mathbb{P}}(N)| = o(N/L^2)$，面对假设性的真素数例外 $r_{\mathbb{P}}(N) = 0$ 时 $A_{\mathrm{del}}(N) = \mathbb{P}$ 零删除、零矛盾。

| 目标 $N$ | 集合 $A$ | $\|A\|$ | $r_A(N)$ | $T_\times(A)$ | $E_\times^{\mathrm{off}}(\le 10^4)$ | `QuadProd` (`diag/cross`) | $\max_{q\le 47,\chi\neq\chi_0}|\Delta\chi|/\sqrt{N}$ |
| ---: | :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| `40014` | $\mathbb{P}$ | `4,205` | `1,374` | `0` | `0` | `687 / 0` | `0.0000` |
| `40014` | $S_\alpha$ (`Q=7`) | `4,059` | `0` | `450` | `102,264` | `0 / 172` | — |
| `40014` | $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ | `4,205` | `0` | `388` | `30,352` | `0 / 68` | — |
| `40014` | **$A_{\mathrm{del}}(N)$（第 7 对手）** | `3,518` | **`0`** | **`0`** | **`0`** | **`0 / 0`** | **`1.1786`** |
| `60666` | $\mathbb{P}$ | `6,116` | `1,608` | `0` | `0` | `804 / 0` | `0.0000` |
| `60666` | $S_\alpha$ (`Q=7`) | `5,963` | `0` | `891` | `122,928` | `0 / 278` | — |
| `60666` | **$A_{\mathrm{del}}(N)$（第 7 对手）** | `5,312` | **`0`** | **`0`** | **`0`** | **`0 / 0`** | **`1.0973`** |
| `200004` | $\mathbb{P}$ / $S_\alpha$ / **$A_{\mathrm{del}}$** | `17985 / 17801 / 15438` | `5094 / 0 / 0` | `0 / 3340 / 0` | `0 / 112204 / 0` | — | `0 / — / 1.9054` |

---

## 二、统一 $(\theta, \alpha)$ 布尔–GRH 相变与 $1/\log N$ 次弧相干墙

考察布尔函数 $f = \mathbf{1}_S \in \{0, 1\}^{[1, N-1]}$ 满足 $r_S(N) = 0$，并在模长 $Q = N^\eta$ 上与 $\mathbf{1}_{\mathbb{P}}$ 匹配全部 Dirichlet 特征和（含全部素数模主特征 $\chi_0^{(\ell)}$，$\ell \le Q$）至 $O(\sqrt{N} L^B)$（利用 Alpöge 2026 已证 Dirichlet GRH）。

### 2.1 构造下界 $\alpha_*$、无条件 Selberg 刚性及统一 $(\theta, \alpha)$ 相变 `[T]`

1. **显式配对耦合布尔见证 $S_\alpha / f_{\mathrm{bool}}^{\mathrm{pair}}$（下界 $\alpha_* = 0.28043831\dots$，`[T]`）**：令 $u_* = 3.56584662\dots$ 为 Buchstab 方程 $u\,\omega(u) = 2$ 的唯一根，设 $\alpha_* = 1/u_* = \mathbf{0.28043831\dots}$。对任意 $\eta < \alpha_*$，在粗糙集 $\mathcal{R}_z = \{n \in [2, N-2] : P^-(n) > N^\eta\}$ 上相对素数密度 $\alpha = \pi(N)/|\mathcal{R}_z| \sim \frac{\eta}{\omega(1/\eta)} < \frac{1}{2}$。对每对反射偶 $\{m, N-m\} \subset \mathcal{R}_z$ 独立以概率 $(\alpha, \alpha, 1-2\alpha)$ 取 $(1,0), (0,1), (0,0)$（永不取 $(1,1)$），得严格布尔零哥猜集 $S_\alpha / f_{\mathrm{bool}}^{\mathrm{pair}}$：精确满足 $S = S*S$、$\ell \le N^\eta$ 零倍数、在已证 GRH 下全部非主特征和匹配至 $O(\sqrt{N} L^C)$，同时精确保持近邻 $r(N\pm 2k)$、三素数 $r_3(N+p_0)$、四素能量 $E_4$ 与 Titchmarsh 除数和。
2. **不依赖 $\mathcal{D}_z$ 富集假设的 Selberg 上筛刚性（`0.470620` 与 `0.468791`，`[T]`）**：写 $f = \mathbf{1}_{\mathbb{P}} - a + b$，用 $\chi_0^{(\ell)}$ 消去 $P^-(n) \le N^\eta$ 的合数后，以水平 $D = N^\theta$ 的一维 Selberg 上筛 $\Lambda_D^+(N-m)$ 界定 $\sum_{p+q=N} a(p)$，对 $\eta \in (1/3, 1/2)$ 得
   $$
   r_f(N) \;\ge\; r_{\mathbb{P}}(N) - \frac{4}{\theta}\log\!\left(\frac{1-\eta}{\eta}\right)\frac{\mathfrak{S}(N)N}{L^2} - o\!\left(\frac{\mathfrak{S}(N)N}{L^2}\right).
   $$
   对 $c_{\mathrm{HL}} = 1$ 的富偶数：取 $\theta = \eta$ 得 **$\eta > 0.4706201\dots$**；保留完整 GRH 筛水平 $\theta = 1/2$（无需假设 $|\mathcal{D}_z| \sim \alpha^{-2} R$）解 $8\log\frac{1-\eta}{\eta} = 1$ 得 **$\eta > (1+e^{1/8})^{-1} = \mathbf{0.4687906\dots}$**，均较 `IP-28` T1 的 $\sqrt{N}/L^{22}$ 给出多项式幂次改进。
3. **富 $\mathcal{D}_z$ 上的统一双参数阈值 $M \ge \frac{4\alpha^2}{4\alpha-\theta}$ 与线性筛 $e^{-\gamma} s F(s)$ 修正（`[T]`）**：设 $f \in [0, M]$ 支撑于 $\mathcal{R}_z$（相对密度 $\alpha = \pi(N)/|\mathcal{R}_z|$）且在富 $\mathcal{D}_z$（$|\mathcal{D}_z| \sim \alpha^{-2} R$）上用水平 $N^\theta$ 的线性上筛 $w_{\mathrm{lin}}$ 筛去 $N-m$ 中 $\le N^\eta$ 的素因子，得 $U_{\mathrm{lin}} \sim \frac{C_{\mathrm{lin}}(s)}{\theta\alpha} R$，其中 $s = \theta/\eta$ 且 $C_{\mathrm{lin}}(s) := e^{-\gamma} s F(s)$：
   $$
   M \;\ge\; \frac{2 C_{\mathrm{lin}}(s)\,\alpha^2}{2 C_{\mathrm{lin}}(s)\,\alpha - \theta} \qquad \bigl(2 C_{\mathrm{lin}}(s)\,\alpha > \theta\bigr).
   $$
   - 当 $s \le 3$ 时线性筛精确有 $C_{\mathrm{lin}}(s) \equiv 2$，公式化为 **$M \ge \frac{4\alpha^2}{4\alpha-\theta}$**：在 $\alpha = 1$ 精确还原 `IP-28` 定理 T2（$\theta = \frac{1}{4}, \frac{1}{2}, 1 \implies M \ge \frac{16}{15}, \frac{8}{7}, \frac{4}{3}$）；在布尔情形 $M = 1$ 与已证 GRH（$\theta = 1/2$）下得 $\alpha > \frac{2+\sqrt{2}}{4} = 0.853553\dots$，即 **$\eta > 0.4572117\dots$**（此时 $s = 1.0936 < 2$，连纯 Selberg $\Lambda_D^+$ 亦严格成立，较 `IP-28` T1 节省 $N^{0.04278}$）。
   - **对 $\theta = 1$ 且 $s = \theta/\eta > 3$ 的线性筛修正注记**：在满 EH（$\theta = 1$）下进入 $\eta < 1/3$（$s = u > 3$）时，$C_{\mathrm{lin}}(u) = e^{-\gamma} u F(u) = 2 + 2\int_2^{u-1}\frac{\log(v-1)}{v}\,dv > 2$（在 $u_* = 3.56585$ 处达 `2.115423`），不再等于常数 `2`。由此严格线性上筛的布尔刚性条件 $2\alpha(1-\alpha)\,e^{-\gamma} u F(u) < 1$ 的精确根位于 $u_{\mathrm{EH,lin}} = \mathbf{3.225327\dots}$、**$\eta_{\mathrm{EH,lin}} = \mathbf{0.310046\dots}$**，与构造下界 $\alpha_* = 0.280438$ 之间仍保留小幅线性筛间隙 $[0.280438, 0.310046]$。
4. **循环性元定理 C4（`[T]`/`[X]`）**：在全部布尔刚性区 $4\alpha(1-\alpha) < \theta$（$\alpha > 1/2$）内恒有 $4\alpha > 2 \ge \theta(1+\alpha)$，等价于所需双粗糙输入 $2(1-\alpha)U = \frac{4(1-\alpha)}{\theta\alpha} R > \frac{1-\alpha^2}{\alpha^2} R = |\mathcal{D}_z| - r_{\mathbb{P}}(N)$——严格高于全部非哥猜合数质量（在 $w_-$ 下恒失败），因此不能无条件推出 $r_{\mathbb{P}}(N) > 0$。

### 2.2 次弧 $1/\log N$ 相干墙与 $L^{2k}$ 偶矩松弛 `[T]`/`[X]`

对任意满足 $f^2 = f$ 与 GRH（$\theta \le 1/2$）的零哥猜布尔集，总 Parseval 能量固定为 $S(0) \sim N/L$，主弧仅占 $\theta N/L$，次弧保留 $(1-\theta)N/L$（即使满 GRH $\theta = 1/2$ 仍有 50% 留在次弧）。抵消主弧所需的次弧平均相位相干度仅为

$$
\rho_{\mathfrak{m}}(f, N) := \frac{\left|\int_{\mathfrak{m}} S(\alpha)^2 e(-N\alpha)\,d\alpha\right|}{\int_{\mathfrak{m}} |S(\alpha)|^2\,d\alpha} = \frac{\mathfrak{S}(N)}{(1-\theta)\log N} \;\longrightarrow\; 0.
$$

对一切偶矩 $L^{2k}$（$k \ge 1$），即便取最优平方根次弧界 $\sup_{\mathfrak{m}}|S| \asymp \sqrt{N/L}$，其 $L^{2k}$ 能量仍高出 Hölder 地板 $(L/\mathfrak{S}(N))^k \to \infty$ 倍；且一切无相位 $L^{2k}$ 矩完全盲于相位，而插入非负频率磨光核 $W(\alpha) \ge 0$ 会将 $r_f(N)$ 涂抹到邻近偶数 $r_f(N\pm 2h)$（脚本在 `N = 1002, 2004, 4002` 上用精确 DFT 核验 $S = S*S$、$L^4/L^6$ 松弛与 Fejér $H=4$ 磨光涂抹 `+43.0, +59.5, +108.0 > 0` 尽管 $r_F(N) = 0$，并在 `N = 50,004, z = 11` 核验 $\max_{q\le 100}|\Delta\chi_q|/(\sqrt{N}L) = 0.0409$）。

---

## 三、公开研究台问题 `L-sieve-parity-u4-beurling-capacity-obstruction`（Beurling L2 相变边界）

承接 [研究台奇偶全检与双粗层剖解](../20261225-nap-研究台奇偶全检与双粗层剖解/README.md) 与 [U4BeurlingAndDeskObstructions.lean](../../lean/nap/NapIntegerParity/U4BeurlingAndDeskObstructions.lean) 中无条件 10 行归约，本节完整结算该公开题在 Beurling L2 层级（引入算术导数税 $W_R$、主特征亏空 $\chi_{0,q}$ 与 Beurling 半群唯一分解 $a_S(n) \le 1$）上的精确相变边界：

- **定理 1.1（三观测精确上限与半素数阴影 $M_2$ 下界，`[T]`）**：对任意 $0/1$ 零哥猜替换集 $S = (\mathbb{P}\setminus D)\cup A \subset [2, N-1]$（$H = \lceil r_{\mathbb{P}}(N)/2 \rceil$，$Q = \lfloor\sqrt{N-1}\rfloor$）：
  1. 在平衡半素数带 $\mathcal{B}_B(N) = \{p_1 p_2 < N : Q/L^B < p_1 \le Q\}$ 上，$\sum_{m\in\mathcal{B}_B(N)} W_Q(m) \ll \sqrt{N} L^{B-2} = o(N/L^A)$，永不触发 BV 矛盾（在 `N = 100,004` 上净下界已转负 `-6.25` / `-1.48`）；
  2. $\sum_{q\le Q}(\Delta_0 - \widehat\Delta(\chi_{0,q})) = \sum_{m\in A}\omega_{\le Q}(m) - |D\cap[1,Q]|$ 精确成立（`0` 整数误差），但被 `U4Beurling` 的 `(H2)` 允许误差 $\pi(Q)\sqrt{N}L^{C_0}$ 淹没 $L^{C_0+1}$ 倍；
  3. **半素数阴影下界**：记 $A_{\mathrm{free}} = \{m\in A : \forall q\mid m,\, q\notin D\}$、$D_{\mathrm{cov}} = \{d\in D : \exists m\in A,\, d\mid m\}$。若 $P^-(A) > Z$，则每个 $(p, d)$（$p \in (\mathbb{P}\cap[2, Z])\setminus D,\, d \in D_{\mathrm{cov}}$）给出互异缺失半素数 $pd < N$（$a_S(pd)=0$），迫使
     $$
     M_2(S; N) := \sum_{n<N} (a_S(n)-1)^2 \;\ge\; |D| + |A_{\mathrm{free}}| + |D_{\mathrm{cov}}|\cdot\bigl(\pi(Z) - |D\cap[1, Z]|\bigr).
     $$
     反之若外加 $M_2(S;N) = o(U)$，则由 $|D| \le M_2$ 直接同义塌回 L0 定理 A。
- **定理 1.2（显式 Beurling 唯一分解见证 $S_{\mathrm{UF}}$ 证伪 $\sqrt{N}$-PNT + $a_S \le 1$，`[T]`/`[X]`）**：取 $Z \in [N^{1/4}, Q)$（如 $Z = \sqrt{N}/L^B$），删去带状素数 $D_{\mathrm{band}} = \mathbb{P}\cap(Q, N/Z]$ 及剩余哥猜对的较大素数 $q > N/2$，再从 $\mathcal{B}(Z) = \{p_1p_2 < N : Z < p_1 \le Q < p_2 \le N/Z\}$ 补入等量半素数。则 $S_{\mathrm{UF}}$ 同时满足：（1）$[1, N-1]$ 上 **100% 唯一分解** $a_{S_{\mathrm{UF}}}(n) \le 1$（`0` 碰撞！）；（2）$\le \sqrt{N}$ 上 **严格 `0` 删除与 `0` 前缀 PNT 误差**；（3）$r_{S_{\mathrm{UF}}}(N) = 0$、$\Delta_0 = 0$，且满足线性化割 $x_m \le (1-x_{p_1}) + (1-x_{p_2})$。它同时把“$< N$ 唯一分解”与“定理 W2.1 的 $< N^2$ 乘性能量 $E_\times^{\mathrm{off}}$”清晰劈开：$S_{\mathrm{UF}}$ 在 $< N$ 处零碰撞，但在 $< N^2$ 处泄漏高达 `269k–4.07M` 的四环碰撞 $E_\times^{\mathrm{off}}(A; < N^2)$！在假设性真素数例外 $r_{\mathbb{P}}(H) = 0$ 上，研究台原 `∀ H ≥ H_0` 题面的 $\frac{\log H}{\log\log H}$ 缺口即便加上 $a_S \le 1$ 依然存在。
- **定理 1.3（越过 $\sqrt{N}$ 至 $N/Z$ 前缀 $\beta$-PNT 的幂次节省闭合，`[T]`）**：一旦将前缀 $\beta$-PNT 推进过 $\sqrt{N}$ 至 $x \le N/Z$（$Z = N^\eta, \eta \in (1/3, 1/2]$，此时 $N/Z < Z^2 \implies A \cap [1, N/Z] = \varnothing$），结合 $a_S(n) \le 1$ 与分部求和**无条件**（甚至不需假设 $r_{\mathbb{P}}(N) > 0$！）强制幂次节省
  $$
  |A| \;\ll\; \frac{C_1}{1-\beta}\,\frac{N^{1 - \eta(1-\beta)}}{\log N}, \qquad |D| \;\ll\; \frac{C_1}{1-\beta}\,\frac{N^{1 - \eta(1-\beta)}}{\log N} + C_1 N^\beta.
  $$
  在 RH 尺度 $\beta = \frac{1}{2} + \varepsilon$ 与 $Z = \sqrt{N}/L^B$ 下得 **$|A|, |D| \ll N^{3/4+\varepsilon}$**，以整整 $N^{-1/4+\varepsilon}$ 幂次节省闭合 Beurling L2 容量障碍（但作为比较刚性定理，在 $r_{\mathbb{P}}(N) = 0$ 时仍不排除 $S = \mathbb{P}$ 本身）。

| 目标 $N$ (`Q, H`) | 模型 | $r_S(N)$ | $\|D\|/\|A\|$ | $W_{Q,\mathrm{net}}$ | $\chi_0$-def | $M_2(S;N)$ | `< N` 碰撞 | `prefErr(Q)` | $E_\times^{\mathrm{off}}(<N^2)$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `40014` (`200, 687`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `687/687` / `850/850` | `+5.42 / +23.52` | `+934 / +850` | `1,773 / 12,455` | `1,086 /` **`0`** | `0 /` **`0`** | `— / 269,152` |
| `50004` (`223, 693`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `693/693` / `861/861` | `+2.00 / +12.90` | `+929 / +861` | `1,719 / 15,268` | `1,026 /` **`0`** | `0 /` **`0`** | `— / 361,368` |
| `60666` (`246, 804`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `804/804` / `1002/1002` | `+1.88 / +14.22` | `+1098 / +1002` | `1,961 / 18,726` | `1,157 /` **`0`** | `0 /` **`0`** | `— / 492,624` |
| `100004` (`316, 627`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `627/627` / `894/894` | **`-6.25 / -1.48`** | `+882 / +894` | `1,327 / 29,112` | `700 /` **`0`** | `0 /` **`0`** | `— / 638,128` |
| `200004` (`447, 2547`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `2547/2547` / `2883/2883` | `+11.57 / +29.29` | `+3434 / +2883` | `6,458 / 57,471` | `3,911 /` **`0`** | `0 /` **`0`** | `— / 4,071,720` |
| `200004` (`447, 2547`) | **`A_del^hi`（第 7 对手）** | **`0`** | `2547 / 0` | `-16414` (`W_Q=0`) | **`0`** | **`2,547 = H`** | **`0`** | **`0`** | **`0`** |

---

## 四、7 条跨领域非分解素性见证总结算与通用三难元定理（Theorem M）

将 7 条反模板跨领域/非分解素性见证路线置于统一的 6+1 对手电池（$w_-, w_+, w_{\mathrm{evil}}, f_{\mathrm{flip}}^{\mathrm{rand}}, f_{\mathrm{bool}}^{\mathrm{mod}\,N}, S_\alpha, A_{\mathrm{del}}$）下做完整代数与解析解剖：

| # | 路线与登记号 | 判定 | 核心正向定理 / 精确恒等式 (`[T]`/`[C]`) | 致命奇偶 / 解析死锁 (`[X]`) |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Kronecker–Hurwitz 类数与 Gauss 属论 2-进赋值** $D(t)=-4(M^2-t^2)$ | `KILLED_WITH_LESSON` | 精确模 8 Gauss 属论 + 导子 2 分离（无平方因子零合数泄漏）；精确奇偶对闭式 $S_{\mathrm{op}}(M)$（零尖点误差，`M=1..16` 与 5 目标精确有理 `0` 误差）；精确模 8 Rédei 4-秩表（`234/234` 哥猜对零误差） | **偶平方 Rédei 全归零**（$N=400=20^2$ 命中 `0/28`）；单侧锚定在 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 下精确 `0` 误差不变；$\Theta(N)$ 非无平方因子 $d^2\mid M^2-t^2$ 淹没（`170` vs `52` at `4002`）；奇 Hecke $T_{\ell^2}\equiv 0\pmod 2$（`90/90`）；Dirichlet $L(1,\chi)$ 的 $O(1/N)$ 阿基米德精度墙 |
| **2** | **权一 $S_3$ 水平 23 Artin 尖点形式** $f_{23}(z)=\eta(z)\eta(23z)$ (`g-s3-artin-value-filter`) | `KILLED_WITH_LESSON` | 双重核验至 `20,004` 零差；移位卷积落入 $S_2(\Gamma_0(23))$ 且 $23\mid N$ 恒零（`4002` 零例外）；精确 $S_3$ 特征环化归 $\mathbb{E}_j[F_{S_3}]=9-3^j$；精确模 3 塌缩 $\mathbf{1}_{a\equiv 2(3)}=\frac{1}{2}J_{-23}(1-\mu)$（`11,657/11,657` 零误差） | $F_{S_3}$ 退化为奇偶锁死的 3 维筛 $9-\tau_3$（$a=+8$ 首次出现于 $59\cdot 101\cdot 167 = 995{,}153$）；模 3 指示器把非阿贝尔 $S_3$ 彻底剥为移位素数 $\mu J_{-23}$；$H_{S_3}, F_{S_3}$ 被 $f_{\mathrm{flip}}^{\mathrm{rand}}$（`~100%`）与 $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$（`~50%`）击穿；`GL_2` 继承 [IP-27](../20261225-nap-B22分离短因子与广义奇偶障碍/README.md) 的 $L^1/\text{Target} \ge X^{1/2}$ |
| **3** | **反射底 Artin 乘法阶隙** $\rho_{-N}, \rho_{-N^2}$ (`g-reflection-artin-order-gap`) | `KILLED_WITH_LESSON` | 无平方因子 `1/2` 与 `1/4` 硬隙（`40014, 60666, 200004` 零违例）；三次共振 $N=20^3$（`0/60`）与奇根修复 | **素数幂漏洞**（$\rho_{-N}(q^2)=\frac{q}{q+1}\to 1$，$\rho_{-N^2}(q^3)\to 1$）；**$4\mid N$ 双侧全归零**（`0/792` at `200004`）；`sym_diff^2` 在 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 下精确 `0` 误差不变；**$\ell=2$ GL(1) 截断 100% 放过半素数**（`3285/3285`）；Lock-2 指数模长与 Hooley 循环性 |
| **4** | **分裂/非分裂双环面 Fermat–Lucas** $W_{\mathrm{FL}}^{(N)}$ (`g-torus-orthogonal-fermat-lucas`) | `PROVED_TOOL`（定理 A/B）/ `KILLED`（`1+1`） | 两项纯初等伪素数上界严格核验：半素数 $O(N^{3/5}(\log N)^{13/5})$ 与粗糙合数 $O_\alpha(N^{1-2\alpha/3}+N^{1/2})$；三目标全区间 **`0` 合数泄漏**；击杀 `SV-44` 强 MR 反例 | 证书悖论 `G6.b`（$w_-, w_{\mathrm{evil}} \equiv 0$）；单侧盲于 $f_{\mathrm{flip}}^{\mathrm{rand}}, S_\alpha$（`~100%`）与 $f_{\mathrm{bool}}$（`~50%`）；$N\equiv 2,3\pmod 5$ 双侧全归零；柔化 $R_{\mathrm{2tor}}$ 需因数分解；Lock-2 指数模长墙 |
| **5** | **二元二次范数差** $\Phi_D = r_D - \frac{1}{4}r_D^2$ (`g-normform-quad-annihilator`) | `KILLED_WITH_LESSON` | 精确**双线性陈氏切换恒等式** $\Phi_D = \frac{1}{2}r_D - \frac{1}{4}\sum_{d_1d_2=m>1} r_D(d_1)r_D(d_2)$（`24,585/24,585` 无平方因子零误差）；精确 Buchstab 零点 $u_{\mathrm{zero}} = 5.1247$ | 四元几何完全退化为分裂数上的陈氏切换；$w_- = w_{\mathrm{evil}}$ 在 $u \le 4$ 恒 `0`、$u > 4$ 恒 $-6 w_4 < 0$；即便满 EH（$\theta=1$）切换上界仍 $\le 0$（$\forall u > 2$）；单侧盲于 $f_{\mathrm{flip}}, S_\alpha$；$D=-3$ 在 $N\equiv 1\pmod 3$ 全盲 |
| **6** | **模 3 算术导数与三阶特征** $f_{1,2}^{(3)}$ (`g-arith-deriv-order3-prime-identity`) | `KILLED_WITH_LESSON` | 精确 $X_N^{(4)}$ 恒等式（`err < 1.1e-15`）与双侧 $N\equiv 1\pmod 3$ 恒等式（`err = 8.3e-16`）；**真素数有限 $N$ 反例**（`N=40014` 处 `|S_T|/M = 0.5182 > 0.5`！） | **未粗糙化 Halász 奇偶失明**：$\lambda f_{1,2}^{(3)}$ 素数均值为 $+\frac{1}{2} \neq 1$ 故亦衰减 $O(X/\sqrt{\log X})$；在 $X_N^{(4)}$ 上 $\operatorname{Re}(\omega^2 S) > -\frac{1}{2}M$ 同义重述 $r_{\mathbb{P},2(3)} > 0$（$w_- = w_{\mathrm{evil}}$ 锁死 `|S|/M == 1`）；双侧相关项在 $w_-$ 下精确抵消主项至 `0`；$N\equiv 2\pmod 3$ 全盲 |
| **7** | **联合乘积 Euler 与双环面见证** $W_{\mathrm{Euler}}^{(a)}(t), W_{\mathrm{JointFL}}(t)$ on $Q(t)=M^2-t^2$ | `KILLED_WITH_LESSON` | 单变量免分解同余命中 100% 哥猜对且中央窗 $\Delta_\varphi \ge \frac{N}{3}(\sqrt{N/3}-1)$；**联合 Korselt 半素数爆炸** $L_c \mid (N-c-1)$（`200004` 处 `132/155` 为全底联合 Carmichael 对！）；双环面 $W_{\mathrm{JointFL}}$ 在三目标全区间实现 **`0` `PS` 与 `0` `SS` 泄漏** | $w_-, w_{\mathrm{evil}}$ 令 $W_{\mathrm{JointFL}} \equiv 0$；单侧锚定在 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 下精确 `0` 误差不变，在 $S_\alpha$ 下仍保 $\rho(\alpha) \approx 43\%$ 正信号；Lock-2 的 $h=0$ 傅里叶主项以 $\frac{2\log N}{N} \to 0$ 衰减（`0.000031` vs `r=5094`），100% 质量埋藏于 $h \asymp N^2$ |

### 通用三难元定理（Theorem M：`[T]`）

上述全部 7 条路线、Beurling 边界与前期仓库壁垒统一服从以下不可逃避的三重困境——**任何试图用非分解素性见证证明固定偶数 $r_{\mathbb{P}}(N) > 0$ 的方案，必落入以下三类失效模式之一**：

1. **模式 I（单侧与对称 Lock-1 失明：$f_{\mathrm{flip}}^{\mathrm{rand}}$ 与 $S_\alpha$）**：对任意单侧见证 $\Phi_N$（即便 $\Phi_N = \mathbf{1}_{\mathbb{P}}$ 本身），素数锚定泛函 $\sum f(n)\Phi_N(N-n)$ 在零哥猜对手 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 与严格布尔 $S_\alpha$（$\alpha < 0.28044$）下均保持 $(1+o(1))$ 满信号；对任意对称双侧见证 $\Psi_N(m,n)=\Psi_N(n,m)$，单侧锚定在 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 下精确 `0` 误差不变，并在 $S_\alpha$ 下保持 $\rho(\alpha) > 0$ 宏观正信号。
2. **模式 II（Lock-1 / Lock-2 证书–模长两难）**：凡将合数泄漏压至 $o(r_{\mathbb{P}}(N))$ 的见证，在 $w_-$ 与 $w_{\mathrm{evil}}$ 下自动归零（证书悖论 `G6.b`）。在解析端（Lock 2）必分裂为两条死路：
   - **（IIa）指数模长 / 自指墙**（Fermat、Lucas、Artin、联合 Euler）：模数进入指数导致 $h=0$ 加性傅里叶主项仅为 $O(1)$ 或 $O(\frac{\log N}{N})$，100% 哥猜质量锁死于 $h \asymp Q \ge N$；而一旦截断至小导子 $D \ll N^{1/2-\varepsilon}$，合数隙立即塌缩（如 $\ell=2$ Artin 放过 100% 半素数）。
   - **（IIb）固定导子粗糙支撑塌缩**（$r_{-4}, f_{1,2}^{(3)}, f_{23}$）：改用固定导子函数避开 IIa，却必须施加硬粗糙截断 $P^-(m) > N^{1/u}$；去掉截断即对 $w_-$ 失明（Halász 衰减或 Eisenstein 主导），保留截断则代数塌缩为受 $w_-$ 锁死的陈氏切换或 $\mathbf{1}_{\mathbb{P}}$ 的仿射拷贝。
3. **模式 III（比较刚性 vs 存在性墙：第 7 类对手 $A_{\mathrm{del}}(N)$）**：即便构造出同步击穿全部 6 类对手与 `Enemy E**(tilt-P2/P3)` 的全局非分解公理（如定理 W2.1 的 $E_\times^{\mathrm{off}}(A) = 0$ + 对数粗糙度），仍只能给出比较刚性 $|r_A(N) - r_{\mathbb{P}}(N)| = o(N/L^2)$，无法排除纯素数子集 $A_{\mathrm{del}}(N)$ 而不隐含假定 $r_{\mathbb{P}}(N) > 0$；跨越此壁垒必须直接从 $|A| = \pi(N) + o(N/L^2)$ 导出单偶数次弧相位非相干性（打破 $\rho_{\mathfrak{m}} \sim \frac{\mathfrak{S}(N)}{(1-\theta)\log N}$）。

---

## 五、离线复核与关联文档

运行 `python -E -S -B -X utf8 verify.py`（纯 Python 3 标准库，零外部依赖，无网络、无外部文件读写），一次性复核全篇 4 大部分（乘性 Sidon 刚性与 `Enemy E**` / $A_{\mathrm{del}}$、$(\theta,\alpha)$ 相变与线性筛修正及 DFT 次弧墙、Beurling L2 `S_UF` 与半素数阴影下界、以及 7 条跨领域素性见证路线的全部精确恒等式与 6+1 对手矩阵）。

- 配套 Lean 4.36.0 形式化（含 `U4BeurlingAndDeskObstructions.lean` 18 条定理及总计 117 条标准公理定理）：[lean/nap/README.md](../../lean/nap/README.md)
- 主攻线四与未认领 A 层奇偶壁垒总收束卡：[20261225-nap-主攻线四与未认领A层奇偶壁垒总收束.md](../../obstructions/20261225-nap-主攻线四与未认领A层奇偶壁垒总收束.md)
- 前序对抗壁垒参考：[IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md) · [IP-29](../../obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md) · [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)

> **后续锐化注记（详见 `SV-85` 与 `IP-36`）：** 后续全阶重标度同构与普适非模型删点下界证明，对任意零哥德巴赫素数子集 $A\subseteq\mathbb P_N$，通过已证 GRH（$\theta=1/2$）须删去 $>12.509\%$ 素数（全 EH $\theta=1$ 须删去 $\ge 25\%$，由 $A_{\mathrm{quarter}}(N)$ 取紧），同时修正了原渐近删点台阶的定量下界表述。

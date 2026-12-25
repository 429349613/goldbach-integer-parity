# `B22Separated` 纯双 Type-II 无条件突破 `[X14]` 至 `233/192`、光滑角点零 $\theta_{\mathrm{KS}}$ 恢复与双门（F1/F2）完整封堵（SV-76）

2026-12-25 · 作者：`429349613` · 关联总账：`SV-76` · 独立复算脚本：[verify.py](verify.py)

本专题接续 [SV-72](../20261225-429349613-B22分离短因子的无条件一类突破/README.md)（闭三角形无条件闭合）、[SV-74](../20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/README.md)（`[X14]=153/128` 跨侧谱封堵与无色散 `B22-A/B`）与活跃脑洞 [双阿廷 Zariski–Plethystic 与 B22 无色散互反](../../notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md)，整合第 5–7 轮全部经**两轮独立敌对反审（Hostile Referee）拷打并打全强制补丁**的 `B22Separated` 双 Type-II 正反定理，交付四项实锤成果：

1. **无条件突破 `[X14] = 153/128`（`Theorem S2`：零 $\zeta$-RH / 零 GRH / 零 Ramanujan / 零 Hoffstein–Lockhart）**：
   - 通过纯 Maass 逆 Kuznetsov–Weil 均方（`Lemma S1`）+ 精确消去 $\nu_f(1)$ 的非对称三元 Hölder $(2r/(r-1), 2r, 2)$ + Hecke $r$ 次幂 Sato–Tate $\|c^{(r)}\|_2^2$ + Deshouillers–Iwaniec (1982, Thm 2)，**首次在真 `B22Separated` 双 Type-II 核心（$m_1,m_2\ge 1/2$、任意 $h$-权 $|\eta_h|\le 1$，含完全对称 $m_1=m_2$）上无条件打穿 `[X14]=153/128`**，将全通用天花板严格推至
     $$m_1 + m_2 < \frac{5}{4} - \frac{\theta_{\mathrm{KS}}}{3} = \mathbf{\frac{233}{192}} \approx 1.213542 \qquad (\text{较 }\frac{153}{128}\text{ 净增 }+\frac{7}{384}),$$
     对称显式胜点 $m_1=m_2=\frac{29}{48}, u_1=\frac{161}{768}, h=\frac{5}{24}$（对角、$k=0$、非对角全部余量 $\ge +\frac{1}{1536}$）；非对称固定阶 $r\ge 3$ 给出逐级逼近 `5/4` 的无条件天花板层级 **$m_1+m_2 < \frac{5}{4} - \frac{\theta_{\mathrm{KS}}}{r+1}$**（$r=3$: `313/256`，$r=4$: `393/320`，$r=5$: `473/384` $\to 5/4$）。
   - 该 `233/192` 机制同步被 [SV-75](../20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md) 中的 `B7-AFE-Hecke4` 独立验证并复现。
2. **全 6 个 `TR/TL/BL` 光滑权角点无条件彻底消除 $\theta_{\mathrm{KS}}=7/64$（`Theorem S3`）与邻接 `Case C2` 破 `4/3` 至 `97/64`**：
   - 经 Smooth-Mellin 长度 $Q_1(1+|t|+|t_f|)^2$ 的 $L(s,f)^2$ 近似函数方程 + Hölder $(2,4,4)$ + **反审强制补丁**（CS 前将 $u_1\in[U_1,2U_1]$ 划为 $O(1)$ 段宽 $U_1/100$ 子区间，将原 $u_1=h$ 处 `1.17e+17` 的 $r=-1$ 共振爆炸压杀至 `< 1e-65`），在全部 6 个 `TR/TL/BL` 角点上无条件恢复精确 $\theta=0$ 指数（`TR sym 1/4`、`TR asym 7/24`、`TL sym 13/48`、`TL swap 7/24`、`BL sym 5/16`、`BL worst 23/64`；诚实注明物理空间平凡界须 $\sigma>h$，故 `Theorem S3` 严格锐化光滑指数和 $W_{h,h'}$，仅 `Theorem S2` 在 $\sigma>h$ 处击败 $|\Sigma_{B22}|\ll N^{1+\varepsilon}$）。
   - 对 3-光滑邻接型 `Case C2`（Type-I$_2\times$Type-II，$u_1$ 光滑），无条件击穿 $[2/3, 13/16]^2$ 直达 **$m_1+m_2 < 97/64 = 1.515625 > 4/3$**。
3. **Door F1（非 CS 谱族互反）精确 `5/4` 守恒律（`Theorems R1–R3`）**：证明 Motohashi/Voronoi $D^-\leftrightarrow D^+$ 对合、Blomer–Khan $Q\leftrightarrow N$ 反转（在 $m_1+m_2<3/2$ 中恒有 $Q<N\implies\sqrt{N/Q}>1$）、DI82 跨层平均、GL(1) GRH 与二阶色散（精确坍塌至 Door F2 Schatten-4）全部在 $\theta=0$ 处锁死于 **$m_1+m_2 = 5/4$（$\delta_0=0$）**；跨过 `5/4` 与 `4/3` 的唯一剩余瓶颈是把定系数二元加性除数误差项 $O(N^{1/2})$ 打出幂次节省 $U_1^{-\delta_0}$（$\theta=0$ 需 $\delta_0>1/2$ 破 `4/3`；联合 `Lemma S1` 后无条件阈值从 `53/64` 降至 `85/128`）。
4. **Door F2（整体不拆圈循环迹 `Tr((MM^*)^k)`）局域代数几何大胜与全局短区间完备化壁垒（`Theorems F2-A/B/C` + 确定性 Bonami–Beckner `U4`）**：
   - **局域 $\bmod\,p$ 完胜（`Theorem F2-A`）**：不拆圈直接算 $2k$-变量耦合 Kloosterman 循环迹 $\mathcal C_k^{\mathrm{Kl}}$ 拿到满额平方根抵消——$k=2$ 的 4 维 Newton 多面体 $\Delta(f)$ 具精确 7 面、Ehrhart `[1,9,40,124,306]`、$4!\operatorname{Vol}(\Delta(f))=15\implies |\mathcal C_2^{\mathrm{Kl}}|\le 15 p^2$（仅在余维 2 奇异面跳至 $\Theta(p^{5/2})$），比 Frobenius 拆圈多省 $p^{k/2}$；$3k$-变量迹单靠 1D Weil 即得 $O_k(p^{3k/2})$。
   - **全局 $\mathbb Z$ 81-划分完备化壁垒（`Theorems F2-B/C`）**：因 `B22Separated` 中 $H,U_1,V_1\sim N^{1/3}\le Q^{1/2}$，全局多维 Poisson+Deligne 天花板仅 **`16/15`**，双 Poisson + 完美 $\vec a$-预言机与 Gauss+GL(1)-GRH 仅 **`1`**，内部 CS（$T^{5/6}$）封于 **`10/9`–`7/6`**，Weyl/$q$-vdC（$T^{3/4}$）封于 **`7/6`–`5/4`**，单侧满额预言机封于 **`5/4`**；另有确定性 **Bonami–Beckner 超压缩 `U4`（$8/5 < 13/8$）**、修正 $g$-拆分 `U3` 与 `A-Wall/B-Wall` 共同封死全部一阶 CS/Poisson/拆圈杂交。

**范围界定：** 主定理 `Lemma S1`、`Theorem S2`、`Theorem S3`、`Case C2`（`97/64`）与 `Theorems F2-A/B/C`、`U4` 均为 **100% 无条件 ZFC + 教科书解析数论/代数几何**（零 $\zeta$-RH / 零 GRH / 零未证 $\mathrm{GL}_2$ 猜想）；**未突破** $m_1+m_2 = 5/4$（在真双 Type-II 核心 `4/3` 上仍差 `1/12`），**未解决** `B22Separated` 纯双 Type-II 核心与整数 $1+1$ 哥德巴赫猜想；尚未作 Lean 形式化。

---

## 一、`Lemma S1` 与 `Theorem S2`（无条件 `233/192` 及 8 项反审补丁）

### 1.1 `Lemma S1`（纯 Maass 逆 Kuznetsov–Weil 均方）
取 $h(t)=(t^2+1/4)e^{-t^2}$（在 $[-1,1]\cup i[-7/64,7/64]$ 上 $>0.24$ 且 $h(\pm i/2)=0$）及倍段窗 $h_T(t)=\frac{t^2+1/4}{T^2+1/4}(e^{-(t-T)^2}+e^{-(t+T)^2})$，直接施**纯 Maass 逆 Kuznetsov 公式**（Iwaniec 2002, Thm 9.3——**反审补丁**：严禁写“用 Petersson 减去全纯形式”，因 $h(i(k-1)/2)$ 按 $-e^{k^2/4}$ 超指数爆炸；纯 Maass 逆公式由 Weber–Schafheitlin 自动令 $\int_0^\infty J_{k-1}\Phi_+ dx/x\equiv 0$，零全纯项！）。移围道至 $\operatorname{Im}(r)=-1$ 证得 $|\Phi_+(x)|\ll \min(x^3, x^{-1/2})$，结合 Weil 界 $|S(N,N;cQ)|\le (N,c)^{1/2}(cQ)^{1/2}\tau(cQ)$ 对一切互素 $(N,Q)=1$（含全部例外特征值）无条件得：
$$\sum_{|t_j|\sim T,\, j\in\mathcal B(Q)} \frac{|\rho_{j,\infty}(N)|^2}{\cosh(\pi t_j)} \;\ll_\varepsilon\; T^B\!\left(1 + \frac{N^{1/2}}{Q}\right) N^\varepsilon.$$

### 1.2 `Theorem S2`（无条件突破 `[X14]=153/128` $\to$ `233/192` 与 `5/4 - \theta_{\mathrm{KS}}/(r+1)`）
在 `Engine K-H`（$Q = r_0 g_1^{\mathrm{rad}}$，舍弃旧版失效的 $g_2$-拆分）中按新形式层 $Q_1\mid Q$ 展开，分解 $N_{\mathrm{eff}}=N_{\mathrm{cop}}N_{\mathrm{new}}$（全部 $p\mid N_{\mathrm{new}}$ 满足 $p\| Q_1\implies |\lambda_f(N_{\mathrm{new}})|=N_{\mathrm{new}}^{-1/2}\le 1$ 精确满足 Ramanujan！），并补全敌对反审 5 项强制补丁：
1. **五对角逆 Gram 旧形式展开（尖点对 $(\infty,0)$）**：在正交基 $\mathcal V_f(Q)$ 上用 $W_Q(\tilde f_d)=\eta_f\tilde f_{L/d}$ 与五对角 $G_f^{-1}$ 严格消去 $\nu_f(1)$（零 Hoffstein–Lockhart），全部 $(g,a,b,c)$ 指数为 $(-\frac{1}{2r}, -1-\frac{1}{2r}+\theta_{\mathrm{KS}}, -\frac{25}{64}, -\frac{1}{2}) < 0$；
2. **固定阶 $r\ge 2$ Hecke 幂次 $\|c^{(r)}\|_2^2$**：在完整区间 $1\le m\le K^r$（倍段拆分处理 $m=1$ 尖峰 $|c_1^{(2)}|^2=K^2$）上由 Sato–Tate 测度正交性证 $\|c^{(r)}\|_2^2 \ll_r K^r(\log K)^{\binom{2r}{2}}Q_1^\varepsilon$；
3. **修正 $d$ 与 $g_1$ 衰减指数**：补入 $\|b\|_2$ 碰撞因子 $(1+dg_1 H/U_1)^{1/2}$ 与 $g_1^{\mathrm{rad}}$-旧形式因子后，在 $|\mathcal E_{g_1}|^2$ 中真实衰减为 $d^{-3/2}$ 与 $g_1^{-151/128}$（$|\mathcal E_{g_1}|$ 中 $g_1^{-151/256}$ 仍对素数阶乘收敛）；
4. **任意 $|\eta_h|\le 1$ 精确适用域**：在 $k=0$ 处 Ramanujan 界给出 $s_{k=0}^{\mathrm{Ram}}=m_2/2$，故任意 $|\eta_h|\le 1$ 需 $2m_1+m_2<2$（反审反例 $(41/50, 39/100)$ 证此条件必要；在全部双 Type-II 核心 $m_1,m_2\ge 1/2, m_1+m_2<5/4$ 上自动满足；光滑 $\widehat\psi$ 无此限）；
5. **小 $N_0'$ 例外特征值压制**：顶盒 $X\equiv 1$ 无例外惩罚；小盒经 $(\tilde u_1,\tilde u_1')$-平均 CS 得 $(N_0')^{25/64}$ 严格在顶盒取最大。

由此对一切固定整数 $r\ge 2$ 无条件给出：
$$|W_{k\neq 0}| \;\ll_{r,\varepsilon}\; H(M_2 V_1)^{1/2} Q^{1/2}\!\left(1+\frac{N^{1/2}}{Q}\right)^{\frac{r-1}{2r}}\!\left(1+\frac{K^r}{Q}\right)^{\frac{1}{2r}}\!\left(1+\frac{N_0}{Q}\right)^{\frac{1}{2}} N^{\frac{\theta_{\mathrm{KS}}}{r}+\varepsilon},$$
取 $r=2$（对称/通用）得 **`m_1 + m_2 < 233/192`**，非对称 $m_1-m_2\ge \frac{r-2}{r}h$ 得 **`m_1 + m_2 < 5/4 - \theta_{\mathrm{KS}}/(r+1)`**。

---

## 二、`Theorem S3`（全 6 角点零 $\theta_{\mathrm{KS}}$ 恢复与 $U_1/100$ 补丁）与 `Case C2`（`97/64`）

- 在 $u_1\le h$ 的光滑权角点，将 $A_j$ 与 $B_j^{\mathrm{smooth}}$ 均写成 $L(\frac{1}{2}\pm it, f)$，对其平方 $L(s,f)^2$ 的长度 $Q_1(1+|t|+|t_f|)^2$ 近似函数方程施 DI82 Thm 2，再与 `Lemma S1` 施精确消去 $\nu_f(1)$ 的 Hölder $(2,4,4)$，无条件彻底消去 $\theta_{\mathrm{KS}}=7/64$：
  - `TR sym (u1=1/3)`: `25/128 -> 1/4`；`TR asym (u1=1/4)`: `203/768 -> 7/24`；
  - `TL sym (u1=3/8)`: `83/384 -> 13/48`；`TL swap (u1=1/3)`: `91/384 -> 7/24`；
  - `BL sym (u1=3/8)`: `33/128 -> 5/16`；`BL worst (u1=13/32)`: `39/128 -> 23/64`。
- **关键反审补丁（`TR sym` $u_1=h$ 处）**：原稿仅对 $\psi$ 做 $N^{\varepsilon_0}$ 光滑单位分解时，恢复真移位相位 $e(-t_j h/H)$ 会令频率 $\xi_r=R(rH/u_1-t_j(u_1-u_1')/u_1)$ 在 $r=-1$ 精确共振（$|I_{-1}|/|I_0|=1.17\times 10^{17}$）。在 CS 前先将 $u_1\in[U_1,2U_1]$ 剖分为 $O(1)$ 段宽 $U_1/100$ 的短子区间，使 $|u_1-u_1'|/u_1\le 0.01\implies |\xi_r|\ge 0.48 R$，把一切 $r\neq 0$ 模式一致压杀至 `< 10^{-65}`！
- **邻接 `Case C2`（3-光滑 Type-I$_2\times$Type-II）**：当 $u_1$ 为光滑变量时，直接 1D/2D Poisson + 无条件谱估计在 $[2/3,13/16]^2$ 上无条件击穿 `4/3` 直达 **$m_1+m_2 < 97/64 = 1.515625$**。

---

## 三、双门完整封堵：Door F1（`5/4` 守恒律）与 Door F2（局域胜 / 全局 $X\le Q^{1/2}$ 壁垒）

1. **Door F1（`Theorems R1–R3`）**：
   - `R1`（Atkin–Lehner 与 Motohashi $D^-\leftrightarrow D^+$ 对合）：对新形式 $\phi_j\in\mathcal B^{\mathrm{new}}(Q)$ 精确加权 $\eta_{u_1'}(\phi_j)$（尖点对 $(\infty,1/u_1)$，Kloosterman 和 $S(m,N\overline{u_1'};q_1 u_1)$），对偶仅把 $D^-$ 映为同层同主项 $N/Q$ 的 $D^+$，在 $Q>N^{1/2}$ 仅恢复平凡主项；
   - `R2`（Blomer–Khan $Q\leftrightarrow N$ 反转）：因 `B22Separated` 中 $Q\le N^{m_1}<N$，反转恒失 $\sqrt{N/Q}>1$；
   - `R3`（跨层平均 / GL(1) GRH / 二阶色散）：DI82 跨层平均因 $K\le U_1\ll U_1^2$ 饱和；双 GL(1)-GRH 给 $N^{1+m_2-1/2}>N$（$m_2>1/2$）；二阶色散精确坍塌为 $(D^2)_{u_1',u_1''}$（Door F2 Schatten-4 `B-Wall`）。
2. **Door F2（`Theorems F2-A/B/C` + `U4`）**：
   - **局域大胜（`F2-A`）**：无扭 $2k$-变量迹精确等于 $1-p^k$（非共振）或 $p^{k+1}-2p^k+1$（共振 $\prod\alpha_j\equiv\prod\beta_j$）；$k=2$ 的 4 维 Newton 多面体 $\Delta(f)$ 具 7 面、Ehrhart `[1,9,40,124,306]`、$4!\operatorname{Vol}(\Delta(f))=15\implies |\mathcal C_2^{\mathrm{Kl}}|\le 15 p^2$，完胜 Frobenius 拆圈 $p^{k/2}$；$3k$-变量迹由 1D Weil 即得 $O_k(p^{3k/2})$。
   - **全局 81-划分短区间壁垒（`F2-B/C`）**：分数阶整体抵消主公式 $m_1+m_2 < 1 + \frac{\eta k}{2(k+1)}$ 给出严格封堵链：
     $$1 < \underbrace{\frac{16}{15}}_{\text{HolPois+Deligne}} < \underbrace{\frac{10}{9} < \frac{9}{8} < \frac{7}{6}}_{\text{IntCS }(T^{5/6})} < \underbrace{\frac{19}{16}}_{\text{Weyl }k=3} < \underbrace{\frac{153}{128}}_{\text{[X14]}} < \frac{6}{5} < \underbrace{\frac{11}{9} < \frac{16}{13} < \frac{5}{4}}_{\text{1-Side Oracle / Weyl}} < \frac{4}{3},$$
     外加确定性 **Bonami–Beckner 超压缩 `U4`（$8/5<13/8$）** 与修正 $g$-拆分 `U3`（离散门槛 $k\ge 12$ TL、$k\ge 16/24$ TR），说明 Door F2 若要越过 `153/128` 乃至 `4/3`，必须找到不经 $\bmod\,Q\ge M_2$ 完备化、不经 CS/Weyl 差分的**不完备双侧同时抵消**（$k=3$ 需 $\eta>25/48$ 破 `153/128`，$\eta>8/9$ 破 `4/3`）。

---

## 四、离线复算

```sh
python -E -S -B -X utf8 verify.py
```
纯 Python 3 标准库独立复算 5 套校验（`< 10s`）：
1. `Lemma S1` 精确复积分 $\Phi_+(x)$ 与 $\operatorname{Im}(r)=-1$ 移围道（`<1e-9`）、$O(x^3)/O(x^{-1/2})$ 界及 $h(i(k-1)/2)$ 超指数爆炸检验；
2. `Theorem S2` 对称胜点 `29/48`、全通用 `233/192`、$r\ge 3$ 层级、五对角 $G_f^{-1}$（`Ginv[0,3]==0` 至 `1e-13`）、$d^{-3/2}/g_1^{-151/128}$ 衰减与 `(41/50,39/100)` 任意权反例；
3. `Theorem S3` 6 角点 $\theta=0$ 指数、复现 `r=-1` 共振爆炸（`>1e15`）并验证 $U_1/100$ 补丁压杀至 `<1e-60`，以及 `Case C2` `97/64 > 4/3`；
4. Door F1 `Theorems R1–R3` 的 $\Gamma_0(Q)$ Atkin–Lehner 尖点恒等式、Blomer–Khan $Q<N$ 与 $\delta_0$ 门槛（`53/64 -> 85/128`）；
5. Door F2 `Theorems F2-A/B/C` 精确无扭循环迹、4D Newton 多面体 Ehrhart `[1,9,40,124,306]`（$4!\operatorname{Vol}=15$）、81-划分严格天花板链与 `U4` `8/5 < 13/8`。

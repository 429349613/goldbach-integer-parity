# 光滑 $\Lambda_2$ 超临界推进（$1101/1072$）、纯合数 $S_{2,2}(N)$ 幂次节省与 B22 跨侧谱封堵

> **[IP-37 勘误 · BUG-13–16](../../obstructions/20261225-lXiaoSel1-基线5702ae6六十四项实测勘误与回归验证.md)**　定理 4 的特征例更换了六列权，不能据此断言原 Möbius 权无相消。专题脚本第 6 组只复算互反与 $\mu/\lambda$ 恒等式。特征对照见 [IP-37 复算](../../tools/spectral/check_5702ae6_64bug_errata.py)。

2026-12-25 · 作者：`429349613` · 独立复算脚本：[verify.py](verify.py)

本专题联动活跃脑洞 [光滑 $\Lambda_2$ 克洛斯特曼–莫比乌斯超临界恒等式](../../notes/ideas/20261225-429349613-光滑Lambda2克洛斯特曼莫比乌斯超临界恒等式.md)（Key C）、[平方根光滑纤维谱测度与无莫比乌斯纯合数对偶](../../notes/ideas/20261225-429349613-平方根光滑纤维谱测度与无莫比乌斯纯合数对偶.md)（Key B）与 [B22 无条件一类突破](../20261225-429349613-B22分离短因子的无条件一类突破/README.md)（`SV-72`），并经独立敌对反审逐行核查与补丁加固，交付三项紧密咬合的成果：
1. **Key C 超临界界严格推进**：在 $\zeta$-RH 与 GL(1) Dirichlet GRH 下，通过新建的 Mellin–GRH 区域 $Z_1^+$ 与 **100% 无条件**谱区域 $Z_3^{\mathrm{spec}}$（经反审化简为确定性 $K=2$ Vaughan 分解），把全长宽比超临界门槛从 `44/43`（$\approx 1.02326$）严格推进至 **`39/38` $\to$ `1101/1072`**（$\approx 1.02705$），三角形 $T=\{0\le\alpha\le\beta\le 1\}$ 覆盖面积由 `70.0705%` 增至 **`75.0413%`**。
2. **纯合数首条未证矩 $S_{2,2}(N)$（对 $w_{\mathrm{evil}}$ 敏感度精确为 `0`）**：在四维超立方体 $(\pi_1,\pi_2,\rho_1,\rho_2)\in[0,1/2]^4$ 上，经 7 把武器（补全反审强制补丁 #1 与 #2）在 $32^4=1{,}048{,}576$ 精确有理网格上证出 **`79.35%`** 区域的真幂次节省（无条件白盒 `W6` 可达 $\alpha+\beta\to 409/256\approx 1.5977$），同时精确定位余下 `20.65%` 角落的两堵壁垒：$(\frac13)^4$ 与 `B22` 顶角双 Type-II 精确尺度同构，顶角 $I_{2,2}(N)$ 被 $w_-$ 精确归零。
3. **`B22Separated` 纯双 Type-II 核心的跨侧谱封堵 `[X14]` 与无色散 Bézout 二分律**：证明跨侧谱二类对一切拆分存在统一天花板 **$\alpha_{\mathrm{KC}}+\beta_{\mathrm{KC}} < (5-2\theta_{\mathrm{KS}})/4 = 153/128$**（与 `[X12]` 满足精确 2 倍守恒律 $\frac{153}{128}=2\times\frac{153}{256}$，即便满 Ramanujan $\theta=0$ 仍严小于 `4/3`）；并给出无色散 ZFC 定理 `B22-A/B`（精确 `{0,1}` Bézout 互反消元 $(a,b)$ 为四变量模逆和 $\mathcal S(h;N)$，而 $c=\mu$ 时等价于加权二点 Liouville–Chowla）。

**范围界定：** 仅使用无条件数学 + Lean 已形式化的 $\zeta$-RH 与 GL(1) Dirichlet GRH，**未使用**未证 $\mathrm{GL}_2$ GRH/Ramanujan/EH/Chowla；**未解决** `B22Separated` 纯双 Type-II 核心与整数 $1+1$ 哥德巴赫猜想；由书面推导、独立敌对反审与纯标准库复算支撑，尚未作 Lean 形式化。

---

## 一、Key C 超临界前沿：`44/43` $\to$ `39/38` $\to$ `1101/1072`

在排序倍段三角形 $T=\{0\le\alpha\le\beta\le 1\}$（$a\sim N^\alpha, b\sim N^\beta$，物理空间截断 $r\mid N$ 于 $r\le N^\rho$，尾误差 $O(N^{1-\rho+\varepsilon})$）上，新增两块核心区域与 $Z_0$（$\alpha+\beta<1$）、Bettin–Chandee（2018，Adv. Math. 324, Thm 1）$Z_{2B}$（$14\alpha+19\beta<17,\,7\alpha+8\beta<8$）拼接：

### 定理 1（$Z_1^+$：Mellin–GRH 对偶围道偏移，$\zeta$-RH + GL(1) Dirichlet GRH）
采用光滑倍段分解 $\psi_B(b/B)$，以模 $a$ 特征检测 $b e_2'\equiv N_r\pmod a$ 并对 $W_j(u)=W(1-u)(\log(u(1-u)))^j$ 作 Mellin 反演至 $\mathrm{Re}(s)=1/2$：
$$T(A,B) = \mathcal K_0^W(A,B) + O_\varepsilon(N^{1/2+\varepsilon}) + \sum_{a\sim A}\frac{\mu(a)}{\varphi(a)}\sum_{\chi\neq\chi_0\pmod a}\overline\chi(N_r)\frac{1}{2\pi i}\int_{(1/2)}\widetilde{W_j}(s) N_r^s L(s,\chi) M_{B,k}(s,\chi)\,ds.$$
在 GL(1) Dirichlet GRH 下，由逐点 Lindelöf $|L(1/2+it,\chi)|\ll_\varepsilon (a(1+|t|))^\varepsilon$ 与非本原 Euler 因子界 $\prod_{p\mid aN,p\nmid a^*}(1-\chi^*(p)p^{-1/2-it})^{-1}\ll_\varepsilon (aN)^\varepsilon$（对素数阶乘 $N$ 与合数模 $a$ 同样成立），得 $|M_{B,k}(1/2+it,\chi)|\ll_\varepsilon (aBN(1+|t|))^\varepsilon$（零隐藏 $B^{1/2}$ 损耗），从而 $|T_{\neq 0}(A,B)|\ll_\varepsilon r^{-1/2} N^{\alpha+1/2+\varepsilon}$。主特征 $\chi_0$ 余项由 $\zeta$-RH 控制。故 $Z_1^+$ 完整覆盖**一切 $\alpha < 1/2$、任意 $\beta \in [\alpha, 1]$**（连续面积 $3/8 = 75.00\%$ of $T$），单与 $Z_{2B}$ 拼接即把门槛推至 **`39/38`**（瓶颈 $(1/2, 10/19)$）。

### 定理 2（$Z_3^{\mathrm{spec}}$：100% 无条件确定性 $K=2$ Vaughan + 谱 Type-II + Weil Type-I）
在 $\mu(a)$ 上施 $K=2$ Vaughan 分解。对任意子集拆分 $a=uv$，将 $(b,u)$ 置于 Cauchy–Schwarz 外侧，**丢弃 $|\mu(b)\alpha_u|^2$ 并以非负光滑函数 $\Phi(u/U)$ 放大 $\mathbf 1_{u\sim U,(u,b)=1}$**（合法光滑化，绝不对 $\mu$ 变量直接做 Poisson！），再对 $u\bmod b$ 做 1D Poisson 并对 $\Gamma_0(r_0)$（$r_0=\mathrm{lcm}(v_1,v_2)\sim V^2/g$）施 Kuznetsov + Deshouillers–Iwaniec（1982, Thm 2）+ Blomer–Harcos–Michel $T^{-5/2}$ 衰减与无条件 Kim–Sarnak 界 $\theta_{\mathrm{KS}}=7/64$。对一切 $g\ge 1$、$m_0\mid N_r^\infty$ 精确验证 $X_{\max} \equiv 1$ 且 $(N_r m_0)^{\theta_{\mathrm{KS}}} X^{-2\theta_{\mathrm{KS}}}(M_1/M_0)^{1/2}(K'/K)^{1/2} \le N_r^{\theta_{\mathrm{KS}}} m_0^{-25/64}$（$\sum_{m_0\mid N_r^\infty} m_0^{-25/64}\ll_\varepsilon N^\varepsilon$ 收敛）。结合初等 Weil Type-I（$M_a > h+\beta/2$），经精确有理顶点枚举确认 $\max(3h/\alpha)=81/157 < 1$，故 **$K=2$ Vaughan 确定性覆盖整个无条件区域**：
$$Z_3^{\mathrm{spec}}:\quad 5\alpha + 2\beta < 4 - 4\theta_{\mathrm{KS}} = \frac{57}{16},\qquad \frac{1}{2}\alpha + \beta < \frac{57}{64},\qquad 2\alpha + 5\beta < 4.$$
在 $\alpha=1/2$ 处 $Z_3^{\mathrm{spec}}$ 直达 $\beta = 17/32 = 0.53125$（$\alpha+\beta=33/32$），彻底消除 $(1/2, 10/19)$ 瓶颈；与 $Z_{2B}$ 的精确交点为 $(\frac{539}{1072},\frac{281}{536})$，从而全长宽比超临界界无条件联动 GRH 推进至
$$ab < N^{1101/1072 - \varepsilon} \approx N^{1.027052 - \varepsilon},$$
三角形 $T$ 覆盖面积从 `9943/14190`（`70.0705%`）升至 `849491/1132032`（`75.0413%`）。

---

## 二、纯合数首条未证矩 $S_{2,2}(N)$ 的 79.35% 幂次节省（含反审补丁 #1–#2）

对 $S_{2,2}^{\mathrm{core}}(N)=\sum_{x p_1 p_2 + y q_1 q_2 = N,\, p_i,q_j\le\sqrt N} W(\cdots)(\log p_1)(\log p_2)(\log q_1)(\log q_2)$（100% 合数+合数，对 $w_{\mathrm{evil}}$ 差值恒为精确 `0.0`），记 $\alpha=\pi_1+\pi_2,\beta=\rho_1+\rho_2$。在 $32^4=1{,}048{,}576$ 精确有理网格上，经敌对反审加固后的 7 把武器覆盖 **`79.35%`**（其中主项归约为光滑积分需 $\zeta$-RH；若仅用无条件 PNT 误差为 $O(\exp(-c\sqrt{\log N}))$）：
- **`W0`（次临界 Poisson，$\alpha+\beta<1$）** + **`W1`（$Z_1^+$，$\min(\alpha,\beta)<1/2$）**：合占 `75.00%` 连续体积。**反审澄清**：在 $S_{2,2}$ 中 $M_B^{\mathrm{prime}}(1/2,\chi_0)\asymp 0.686 B^{1/2}$，故不得对 $\chi_0$ 朴素偏移至 $\mathrm{Re}(s)=1/2$，而是直接保留 $\chi_0$ 为精确算术主项，由 PNT+$\zeta$-RH 在 $\max(q_1,q_2)\ge N^{1/4}$ 上给出 $O_\varepsilon(N^{7/8+\varepsilon})$ 误差。
- **`W2`（BC18）** + **`W3`（$Z_3^{\mathrm{spec}}$）**：一致覆盖 $\alpha+\beta < 1101/1072$，平衡射线 $\pi_i=\rho_j=t$ 达 $t < 17/66$（$\alpha+\beta<34/33$）。
- **`W4`（单侧预分解谱二类 `B4`）**：无条件达 $\alpha+\beta < 153/128$。
- **`W5`（跨侧预分解谱二类 `B7`，含强制补丁 #1）**：反审指出原稿在 $V_1\asymp V_2$ 处遗漏交叉重合 $v_{11}=v_{22}$ 破坏 $\Gamma_0(r_0 s_0)$ 尖点互素条件 $(r_0,s_0)=1$。**补丁 #1**：在 Cauchy–Schwarz 前按两异素数 $(v_1,v_2)$ 最低不同二进制位 $k\in\{0,\dots,\lfloor\log_2 N\rfloor\}$ 剖分为 $\le 2\log_2 N$ 块，使每块内自动有 $v_{1i}\neq v_{2j}\implies (r_0,s_0)=1$，零幂次损耗。
- **`W6`（白盒 Lichtman `Prop 5.2`，含强制补丁 #2）**：反审指出对光滑变量 $y$ 黑盒引用 `Prop 5.2` 在 $\gcd(y_1,y_2)>1$ 处会因 Bézout 除以零失效（且原稿仅给 $O_A(NL^{-A})$）。**补丁 #2（白盒修复）**：分解 $y_i=g_i y_i''$（$\mathrm{rad}(g_1)=\mathrm{rad}(g_2)$），在物理空间以 Rankin 界截去 $g_1 g_2 > N^\eta$，对 $g_1 g_2 \le N^\eta$ 作精确 CRT 拆分送入 Drappeau $q_0=\mathrm{lcm}(g_1,g_2)\le N^\eta$ 层级 `thm:DI12`，得无条件真幂次节省直达 **$\alpha+\beta \to 409/256 = 1.59765625$**；另对单素变量 $u\in\{q_1,q_2\}$ 自动有 $\gcd(n_1,n_2)=1$，由 GRH BDH 给出 `+1.255%` 独占体积（删去贡献 `0.000%` 的合数候选）。不含白盒光滑 $y$ 补丁的纯 GRH 覆盖率为 **`79.09%`**，全 7 武器为 **`79.35%`**。

**余下 `20.65%` 角落的两堵精确壁垒：**
1. $(\frac13,\frac13;\frac13,\frac13)$ 与 `B22` 顶角双 Type-II 精确 1-1 尺度同构（受阻于 `[X14]`）；
2. 顶角 $I_{2,2}(N)$（$x=y=1$: $p_1 p_2 + q_1 q_2 = N$）**严格受 $w_-$ 奇偶锁封死**（$w_- \equiv 0,\, w_+ \equiv 2\cdot\mathrm{TRUE}$），而内点 $S_{2,2}-I_{2,2}$ 不受 $w_-$ 湮灭。

---

## 三、`B22Separated` 纯双 Type-II 核心：跨侧谱封堵 `[X14]` 与无色散定理 `B22-A/B`

### 定理 3（`[X14]` 跨侧谱二类统一上限与精确 2 倍守恒律）
对 `B22Separated` 纯双 Type-II 核心 $(e_1 u_1 v_1)a' + (e_2 u_2 v_2)b' = N$（$\alpha_{\mathrm{KC}}=1-\beta+\eta_2\in[2/3,13/16],\,\beta_{\mathrm{KC}}=1-\alpha+\eta_1\in[2/3,13/16],\,\alpha_{\mathrm{KC}}+\beta_{\mathrm{KC}}\in[4/3,13/8]$），跨侧谱二类（`B7`）的对偶线性规划乘子 $(\frac34, 0, \frac14, 0)$ 对**一切因子拆分**强制给出统一紧天花板：
$$\alpha_{\mathrm{KC}} + \beta_{\mathrm{KC}} < \frac{5 - 2\theta_{\mathrm{KS}}}{4} = \frac{153}{128} \quad\left(\theta_{\mathrm{KS}}=0 \text{ 时仍为 } \frac{5}{4}\right),$$
与单侧 `Prop 5.2` 封条 `[X12]` 满足精确 2 倍守恒恒等式：
$$\frac{153}{128} = 2\times \frac{153}{256},\qquad \frac{53}{384} = 2\times \frac{53}{768} \qquad \left(\theta=0:\; \frac{5}{4}=2\times\frac{5}{8},\; \frac{1}{12}=2\times\frac{1}{24}\right).$$
即使假设满 GL(1) GRH + 满 $\mathrm{GL}_2$ Ramanujan（$\theta=0$），全部单侧与跨侧 Cauchy–Schwarz 色散在 `B22` 最优顶角 $(1/3,1/3), e=1$ 处仍分别亏损 `+1/24` 与 `+1/12`——**破解 `B22` 双 Type-II 必须跳出色散框架**。

### 定理 4（ZFC 无色散 Bézout–互反二分律 `B22-A` 与 $c=\mu$ Chowla 障碍 `B22-B`）
1. **`B22-A`（精确 `{0,1}` 消元，零色散）**：因 $m_1=u_1v_1>\sqrt N$ 与 $m_2=u_2v_2>\sqrt N$ 强制 $m_1m_2>N$，对一切互素且 $m_1,m_2\nmid N$ 的对，满足精确 `{0,1}` 二分：
   $$\rho_N(m_1,m_2) := \left\{\frac{N\overline{m_1}}{m_2}\right\} + \left\{\frac{N\overline{m_2}}{m_1}\right\} - \frac{N}{m_1 m_2} \in \{0, 1\},$$
   $\rho_N=0 \iff$ 存在唯一正整数解 $(a,b)$ 使 $a m_1 + b m_2 = N$（且 $a=m_2\{N\overline{m_1}/m_2\},\,b=m_1\{N\overline{m_2}/m_1\}$）。在光滑 $c\equiv 1$ 区域（无奇偶锁），此式完全绕开 $(a,b)$ 色散，将 `B22` 双 Type-II 等价归约为四变量模逆和 $\mathcal S(h;N)=\sum\alpha_{u_1}\beta_{v_1}\gamma_{u_2}\delta_{v_2}e(hN\overline{u_1v_1}/(u_2v_2))$ 突破单侧 $N^{-1/6}$ 地板至 $N^{-1/3-\delta}$。
2. **B22-B 的权与支撑**　取 $c=\mu$、$\alpha=\beta=\gamma=\delta=\lambda$，则 $\mu(a)\lambda(u)\lambda(v)=\mu^2(a)\lambda(auv)$。因此 $\Sigma_{B22}(N;\mu,\mu,\lambda^4)=\sum_{m+n=N}\lambda(m)\lambda(n)W_{\alpha,\beta}(m,n)$，其中 $W_{\alpha,\beta}\ge0$ 按两侧无平方短因子的分解计重。若沿用 B22-A 的 $(m_1,m_2)=1$，等号两侧都要保留此约束。专题脚本第 6 组的第二个算例没有该约束。原题的 $c_U(a)\lambda(a)$ 在 $U$-粗糙整数上仍可变号。
3. **实特征对照**　另取 $q\mid N$ 的实特征 $\chi$，六列均用 $\chi$。在 $(mn,q)=1$ 的非空支撑上，$\chi(m)\chi(n)=\chi(-1)$。以同一支撑的质量归一，得到带号比值 $\chi(-1)$。例如 $N=2038$ 没有导子 $q>1$ 且 $q\mid N$ 的实偶本原特征。

---

## 四、离线复算

```sh
python -E -S -B -X utf8 verify.py
```
纯 Python 3 标准库覆盖 6 套精确校验：(1) $Z_1^+$ 合数模 29 个非本原特征的 Euler 积与 $\mathrm{Re}(s)=1/2$ 围道偏移精确校验；(2) $Z_3^{\mathrm{spec}}$ 精确顶点、`K=2` Vaughan 覆盖、`1101/1072` 门槛与面积 `849491/1132032`；(3) 反审强制补丁 #1（1332 素数对二进制位互素剖分）与 #2（`y1=9,y2=3` 黑盒反例 + 7968 组 $(g_1,g_2)$-CRT 精确恒等式）；(4) $S_{2,2}$ 精确有理网格、`w_evil=0` 与 $I_{2,2}$ $w_-=0$ 奇偶锁；(5) `[X14] = 153/128` 对偶 LP 与 `B22` 6 组角点亏损；(6) ZFC 无色散 `B22-A` Bézout `{0,1}` 二分与 `B22-B` $\mu/\lambda$ 恒等式。

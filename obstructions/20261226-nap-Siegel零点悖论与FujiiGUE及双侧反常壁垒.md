# Siegel 零点悖论、Fujii–GUE 显式公式与双侧反常壁垒（IP-44）

2026-12-26 · 作者：nap · 关联总账：IP-44 · 离线复算：[check_siegel_gue_regime4_gmc_barriers.py](../tools/spectral/check_siegel_gue_regime4_gmc_barriers.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本卡在 2026 年已证经典 RH 与 $\mathrm{GL}(1)$ Dirichlet GRH 基线（见 [RH 与狄利克雷 GRH 的 Lean 定理及引用范围](../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)；整数上 $N$-平均普通 Chowla 亦已建立于 $k=2$ 及固定移位，而 Montgomery 对关联、全阶 GUE 与 Ratios 猜想仍为公开猜想）下，系统收束五组跨领域奇偶与谱方法壁垒——Siegel 零点着色相图悖论、Fujii–Goldston–Yang 显式公式与 GUE 短区间壁垒、割圆模 $m$ 唯一性与 Maier 矩阵四区精确守恒、Rényi-$\alpha$/全变差（TV）信息相变、以及固定模零点同谱、乘性混沌（GMC）二重锁与反例解剖边界。全文所有定量结论均经逐项反审校正，明确剔除并证伪了若干常见近似误判，全部关键常数、反例与恒等式均由配套标准库脚本离线复算认证。

---

## 0. 符号约定

| 符号 | 含义与约定 | 所在节 |
|---|---|---|
| $D,\,\chi_D,\,P_{\mathrm{split}}(D)$ | 基本判别式与实二次原特征 $\chi_D(n)=\left(\frac{D}{n}\right)$；最小非惯性（分裂）素数 | §1 |
| $\varepsilon,\,\delta,\,\Lambda_S$ | 分裂素数占比 $\varepsilon\in[0,1/2]$，偏置 $\delta:=1-2\varepsilon$，分裂倒数和 $\Lambda_S(X^\nu,X):=\sum_{X^\nu<p\le X,\ \chi_D(p)=+1}1/p$ | §1 |
| $\Delta,\,\Pi,\,\mathbb{P}_n,\,\Pi_n$ | 连续分割单纯形 $\Delta$；素数归一化测度 $\Pi$（$\Pi(P_1)=1$）；$\mathrm{Ewens}(n)$ 概率测度 $\mathbb{P}_n$ 与缩放测度 $\Pi_n:=n\mathbb{P}_n$ | §1, §3, §4, §5 |
| $\mathcal{V}_\theta,\,\mathcal{V}_\theta^{\mathrm{col}},\,\mathcal{F}_0(\theta)$ | 水平 $\theta$ 的无着色与着色 Type-I 除数空间；无素数非负密度锥 $\{f\ge 0: f(P_1)=0,\ f-1\in\mathcal{V}_\theta^\perp\}$ | §1, §3, §4, §5 |
| $T_3(\theta),\,\theta_*,\,\omega_z(u),\,\rho(u)$ | 核心三部三角形 $\{x_1,x_2,x_3<1-\theta\}\subset P_3$；阈值 $2\mu(T_3(\theta_*))=1$；广义 Buchstab 函数与 Dickman 函数 | §1, §3, §4 |
| $G(X),\,G_1(X),\,B_m(\rho_1,\rho_2)$ | 累积金巴赫和 $\sum_{n\le X}r_{\Lambda,\Lambda}(n)$、Cesàro-1 和 $\sum_{n\le X}(X-n)r_{\Lambda,\Lambda}(n)$ 及双零点 Beta 核 $\frac{\Gamma(\rho_1)\Gamma(\rho_2)}{\Gamma(\rho_1+\rho_2+m)}$ | §2 |
| $\Sigma^2_{\mathrm{GUE}}(L),\,K_H,\,F_H$ | GUE 零点数方差；Fejér 核 $K_H(\alpha)$（总窗长 $2H$）与偶整数 Fejér 核 $F_H(2\alpha)$（总窗长 $4H$） | §2, §5 |
| $\mathfrak{S}(N),\,P(z),\,\Phi(y,z),\,\Phi_2(y,z)$ | 二元奇异级数；素数阶乘 $\prod_{p\le z}p$；$z$-粗糙计数与孪生 $z$-粗糙计数 $\#\{3\le b\le y:P^-(b)>z,\ P^-(b-2)>z\}$ | §3, §5 |
| $\psi_\alpha(u),\,\mathcal{R}_\alpha^*(\theta),\,\mathcal{T}^*(\theta)$ | 归一化 Amari–Bregman 生成元 $\frac{u^\alpha-1-\alpha(u-1)}{\alpha-1}$（$\psi_\alpha(0)\equiv 1$）；素数归一化最优能与全变差下界 | §4 |
| $V_2^{\mathrm{St}},\,\Psi_{\mathrm{chaos}},\,V_2^{\mathrm{Dir}},\,V_2^{\mathrm{Arch},G}$ | Steinhaus 双线性方差；粗糙集混沌阶见证；Dirichlet 特征均值与高斯平滑阿基米德二阶矩 | §5 |

---

## 一、Siegel 零点悖论、着色 $(\theta,\varepsilon)$ 相图与已证 GRH 中线锁定

### 1.1 偶/奇二次特征极性二分与精确倍增律

设 $D\neq 1$ 为基本判别式，素基本判别式唯一分解为 $D=\prod_{i=1}^r D_i$（$D_i\in\{(-1)^{(q-1)/2}q\}\cup\{-4,+8,-8\}$）。

**定理 1.1（极性反转、Jacobsthal 分解与 Friedlander–Iwaniec 恒等式）**：
1. 对任意 $(n,D)=1$ 恒有 $\lambda(n)\chi_D(n)=(-1)^{\Omega_{\mathrm{split}}(n)}$。特别当 $D\mid N$ 且 $(p,D)=1$ 时，
   $$\lambda(N-p)=\chi_D(-1)\chi_D(p)(-1)^{\Omega_{\mathrm{split}}(N-p)}.$$
   - **偶特征（$D>0,\ \chi_D(-1)=+1,\ D\mid N$）**：每个惯性素数 $p$ 迫使全惯性 $N-p$ 满足 $\lambda(N-p)=-1$，彻底禁止 `IS` 素数对，独立 $\varepsilon$-分裂模型倍率为 $1+\delta^2=2-4\varepsilon(1-\varepsilon)\xrightarrow{\varepsilon\to 0} 2$。
   - **奇特征（$D<0,\ \chi_D(-1)=-1,\ D\mid N$）**：每个惯性素数 $p$ 迫使全惯性 $N-p$ 满足 $\lambda(N-p)=+1$（天然形成 $w_-$ 奇偶合谋），同时禁止 `II` 与 `SS` 素数对，全部互素素数对必为 `IS`；其倍率为
     $$\frac{P_{\mathrm{biased}}(N)}{P_{\mathrm{unif}}(N)}=1-\delta^2=4\varepsilon(1-\varepsilon)\xrightarrow{\varepsilon\to 0} 0,$$
     压制按**线性阶 $O(\varepsilon)$** 衰减（非启发式 $\varepsilon^2$，因每个存活对含一惯一裂）。
2. Jacobsthal 和严格乘性分解：$J_D(N)=\sum_{a\bmod |D|}\chi_D(a)\chi_D(N-a)=\prod_{i=1}^r J_{D_i}(N)$（含 2-adic 因子 $J_{-4},J_{\pm 8}$；配套脚本在全部 49 个 $|D|\le 80$ 基本判别式上完成 441 项零误差核验）。对奇素数模 $q\nmid N$（无论偶奇），倍率为 $1+O(1/q)$，且惯性类等分为 $2\times$ 增强的 $\mathcal{A}_{--}(N)$ 与 $0\times$ 压制的 $\mathcal{A}_{-+}(N)$。
3. 设 $g_D=\mathbf{1}*\chi_D\ge 0$。对一切无平方因子且 $\chi_D(n)=-1$ 的正整数 $n$，精确成立
   $$2\sum_{\substack{d\mid n\\ d<\sqrt{n}}}\chi_D(d)\log\frac{\sqrt{n}}{d}=-\sum_{d\mid n}\chi_D(d)\log d=\begin{cases}2^{\omega_{\mathrm{split}}(n)}\log p_0 & (n \text{ 恰有唯一惯性素因子 } p_0),\\ 0 & (n \text{ 有 }\ge 3\text{ 个惯性素因子}).\end{cases}$$

### 1.2 着色 $\mathrm{PD}(1)$ 无上界悖论与精确临界值 $\theta_*\in[0.5243975, 0.5243988]$

在着色 $\mathrm{PD}(1)$ 空间 $\Delta_{\mathrm{col}}$ 的 $\chi=-1$ 切片 $\Delta_{\mathrm{col}}^-$（惯性部数 $n_I$ 为奇数）上，已知 $\mathcal{V}_\theta$（或 $\mathcal{V}_\theta^{\mathrm{col}}$）及其 $\chi$-扭转决定如下三区相变：

**定理 1.2（三区相变与 $\theta=1/2$ 着色无上界悖论）**：
1. **亚 GRH 免疫（$\theta<1/2$）**：对一切 $\theta<1/2$ 与一切 $\varepsilon\in[0,1/2]$（包括理想 Siegel 零点 $\varepsilon=0$），选取 $m\in(\theta,1/2)$ 构造有界无素数密度 $f_m(\mathbf{x}_{\mathrm{col}})=\frac{1}{\ln((1-m)/m)}\sum_{(x,c)}\mathbf{1}_{(m,1-m)}(x)$ 即可满足全部 $\mathcal{V}_\theta^{\mathrm{col}}+\chi\mathcal{V}_\theta^{\mathrm{col}}$ 约束；而在 $\varepsilon=0,\ \theta=1/2$ 处，$W_{\mathrm{odd}}^{(1/2)}=2\sum_{\sigma(S)<1/2}(-1)^{|S|}(\frac12-\sigma(S))\equiv\mathbf{1}_{P_1}$ 在全部奇分拆上恒等成立，故精确有 $\theta_{\mathrm{crit}}(\varepsilon=0)=1/2$。
2. **无着色空间与帽 $M$ 边界（$\theta\in[1/2,1)$）**：无上界帽时，$f_-^{\mathrm{even}}(\mathbf{x})=\frac{1+\lambda(\mathbf{x})}{1-\lambda(\mathbf{x})\delta^{|\mathbf{x}|}}$ 对全部 $\varepsilon\in(0,1/2]$ 存活；施加 Brun–Titchmarsh 上界 $0\le f\le M$（$M\ge 2$）后，精确原问题存活阈值为
   $$\varepsilon\ge\varepsilon_{\mathrm{primal}}^{\mathrm{uncol}}(M):=\frac{1-\sqrt{1-2/M}}{2}\qquad\bigl(M=2\Rightarrow 0.500000,\ M=3\Rightarrow 0.211325,\ M=4\Rightarrow 0.146447\bigr).$$
3. **着色无上界悖论与精确关停阈值 $\theta_*$**：即使赋予完整着色约束 $\mathcal{V}_\theta^{\mathrm{col}}+\chi\mathcal{V}_\theta^{\mathrm{col}}$，只要**不附加点态上界 $0\le f\le M$**，在隐蔽分裂半素数 $P_2^{\mathrm{hid}}(\theta)=\{(x_0,I),(1-x_0,S):x_0\in(2\theta-1,1-\theta)\}$ 与三惯性核心三角形 $T_3^{\mathrm{III}}(\theta)$ 上置 $h((1,I))=-1$、$h|_{T_3^{\mathrm{III}}}\equiv -c_3=-[2(1-\varepsilon)^2\mu(T_3(\theta))]^{-1}$、$h|_{P_2^{\mathrm{hid}}}=c_3\frac{(1-\varepsilon)^2}{\varepsilon}\ln\frac{1-\theta}{\theta-x_0}$，即在
   $$0<\varepsilon\le 1-\frac{1}{\sqrt{2\mu(T_3(\theta))}}$$
   上构造出无素数非负存活者（在 $\theta=1/2$ 处 $h$ 当 $x_0\to(1/2)^-$ 具 $L^p$ 可积对数发散，在 $\theta\in(1/2,\theta_*)$ 一致有界）。
   - 在已证 GRH 水平 $\theta=1/2$ 处，$2\mu(T_3(1/2))=\pi^2/6$，严格区间 **$\varepsilon\in\bigl(0,\,1-\frac{\sqrt{6}}{\pi}\bigr]=(0,\,0.22030319]$** 均存在无素数存活者（注意 $\varepsilon=0$ 必须排除，因其由 $W_{\mathrm{odd}}^{(1/2)}$ 刚性强制 $f(P_1)=1$）。
   - 经 50 位 `Decimal` 严格凸性切线/割线外扩区间认证，关停方程 $2\mu(T_3(\theta_*))=1$ 的唯一根锁定于
     $$\theta_*\in[\mathbf{0.5243975},\,\mathbf{0.5243988}]$$
     （脚本认证下界 $2\mu(0.5243975)\ge 1.000008>1$，上界 $2\mu(0.5243988)\le 0.999985<1$）。这从第一性原理说明 Friedlander–Iwaniec 与 Heath-Brown 在 $\theta=1/2$ 处**必然**须将着色权与上界筛 $0\le f\le M$ 耦合。

### 1.3 着色对偶 $W_{\mathrm{FI}}^{(1/2)}$、固定 $\nu$ 泄漏边界与反事实 $\mathrm{Ein}$ 截断修正

在 $\Delta_{\mathrm{col}}^-$ 上，着色权重 $W_{\mathrm{FI}}^{(1/2)}(\mathbf{x}_{\mathrm{col}})=2\sum_{\sigma(S)<1/2}\chi(S)(\frac12-\sigma(S))\in\mathcal{V}_{1/2}^{\mathrm{col}}$ 满足精确全 $k$ 恒等式
$$W_{\mathrm{FI}}^{(1/2)}(\mathbf{x}_{\mathrm{col}})=\mathbf{1}_{P_1}(\mathbf{x}_{\mathrm{col}})+\mathbf{1}_{n_I=1,\ n_S\ge 1}(\mathbf{x}_{\mathrm{col}})\cdot 2^{n_S}x_0\ge 0.$$
在 $\nu$-粗糙集 $\Omega_\nu=\{P^-(\mathbf{x})>\nu\}$ 上配 $0\le f\le M$ 可得 $f(P_1)\ge 1-(M-1)\int_1^{1/\nu-1}\omega_{2\varepsilon}(u)\,du$。但须严格纳入以下两项核验边界：

1. **固定大 $\nu$ 条件化的非 $\mathcal{V}_{1/2}^{\mathrm{col}}$ 信息泄漏**：在固定 $\nu$ 下，上述不等式即使在**已证 GRH 中线 $\varepsilon=1/2$** 处，只要 **$\nu>0.28041$**（$M=2$）或 **$\nu>0.41743$**（$M=4$）便已强迫 $f(P_1)>0$。因此固定大 $\nu$ 的 $\Omega_\nu$ 条件化已夹带超出 $\mathcal{V}_{1/2}^{\mathrm{col}}$ 的筛选信息；唯有基本引理极限 $\nu\to 0^+$（固定 $\Lambda_S=\varepsilon\ln(1/\nu)$）对应纯 $\theta=1/2$ 筛法边界：
   $$\Lambda_S<\frac{1}{2}\ln\frac{M}{M-1}\qquad\bigl(M=4:\ \mathbf{0.143841},\quad M=2:\ \mathbf{0.346574}\bigr).$$
2. **反事实 Siegel 零点 $\mathrm{Ein}$ 渐近式的小素数反例与截断修正**：未截断和 $\sum_{p\le D^c,\ \chi_D(p)=+1}1/p$ **并不**满足 $\sim\frac12\mathrm{Ein}(c/\eta)$——假想 Siegel 零点并不禁止 $\chi_D(2)=+1$（如 $D\equiv 1\pmod 8$），而只要 $\chi_D(2)=+1$ 便恒有 $\Lambda_S^{\mathrm{untrunc}}\ge 1/2>0.346574>0.143841$，对一切 $c/\eta>0$ 击穿全部阈值！精确表述必须采用与 $\Omega_\nu$ 匹配的**粗糙截断分裂和**
   $$\Lambda_S(X^\nu,X)=\sum_{\substack{X^\nu<p\le X\\ \chi_D(p)=+1}}\frac{1}{p}\;\sim\;\frac{1}{2}\mathrm{Ein}\!\left(\frac{c}{\eta}\right)\qquad\Bigl(X=D^c,\ c/\eta\text{ 固定},\ \nu c\to\infty,\ \nu c/\eta\to 0\Bigr)$$
   （或显式附加 $P_{\mathrm{split}}(D)\to\infty$ 以使 $L(1,\chi_D)/(1-\beta_1)\sim\zeta(2)$ 精确抵消 $\pm\log\zeta(2)$ 常数），其破壁阈值 $\mathrm{Ein}(c/\eta)<\ln\frac{M}{M-1}$ 的 50 位认证根为 $c/\eta<0.310167$（$M=4$）、$0.451771$（$M=3$）、$0.841748$（$M=2$）。
3. **2026 已证 GRH 量化反讽**：由于经典 RH 与 $\mathrm{GL}(1)$ Dirichlet GRH 已获 Lean 证明，Landau–Siegel 零点不存在；Ankeny–Bach 界与 GRH 误差将一切真实高惯性基本判别式（如 $D=+214037,\ -1333963,\ -163$ 及 84 位全惯性至 199 的 CRT 素数判别式）拖离破壁区并钉死于对称中线 $\varepsilon_{\mathrm{eff}}(X)\to 1/2$、$\Lambda_S(X)\to+\infty$。

---

## 二、Fujii–Goldston–Yang 显式公式、同号 Beta 核发散与 GUE 短区间壁垒

### 2.1 精确 Stieltjes 分解、$s=0$ 极点留数与同号 Beta 核相变

记 $E(u)=\psi(u)-u$，对任意 $X>0$ 精确成立无近似 Stieltjes 恒等式（脚本在 $X=400$ 认证相对误差 $<10^{-14}$）：
$$G(X)=\frac12 X^2+2\int_0^X E(u)\,du+\int_0^X E(X-u)\,dE(u),\qquad G_1(X)=\frac16 X^3+2\int_0^X(X-u)E(u)\,du+\int_0^X E(u)E(X-u)\,du.$$
代入显式公式并保留 $s=0$ 极点留数 $-2\ln(2\pi)X$（$G$）与 $-\ln(2\pi)X^2$（$G_1$），以独立 Euler–Maclaurin 引擎加 Backlund 辐角原理补齐 $N(10.0)=0$ 零遗漏认证 60 个活零点（$\max|Z|<2\times 10^{-13}$），在 $X\in[10000,60000]$ 上真实素数波与零点波相关系数达 $r(G)=0.99574$、$r(G_1)=0.999865$、双零点 $B_2$ 残差 $r(B_2)=0.98791$。

**定理 2.1（精确反射恒等式、Stirling 相位修正与平滑临界阶）**：
令 $s=\gamma_1+\gamma_2$。由欧拉反射公式，对任意整数 $m\ge 0$ 与任意实数 $\gamma_1,\gamma_2$ 精确成立（脚本 30×30 同/异号零点对 $m=0,1,2$ 最大对数误差 $1.46\times 10^{-13}$）：
$$\bigl|B_m(\tfrac12+i\gamma_1,\tfrac12+i\gamma_2)\bigr|=\sqrt{\frac{\pi\sinh(\pi s)}{s\cosh(\pi\gamma_1)\cosh(\pi\gamma_2)}}\prod_{j=1}^m(j^2+s^2)^{-1/2}$$
（$s=0$ 取光滑极限 $\frac{\pi}{m!\cosh(\pi\gamma)}$）。三角亏损指数 $\Delta(\gamma_1,\gamma_2)=|\gamma_1|+|\gamma_2|-|\gamma_1+\gamma_2|$ 导致锐二分：
- **同号象限（$\gamma_1\gamma_2>0$）**：$\Delta\equiv 0$，**零指数衰减**，纯幂律 $\sqrt{2\pi}(\gamma_1+\gamma_2)^{-1/2-m}$；其二元香农熵相位展开精确满足
  $$\arg B_0(\tfrac12+i\gamma_1,\tfrac12+i\gamma_2)=-\,s\,H\!\left(\frac{\gamma_1}{s}\right)-\frac{\pi}{4}+\frac{1}{24\gamma_1}+\frac{1}{24\gamma_2}+\frac{1}{12s}+O(\gamma^{-3})$$
  （注意 $O(1/\gamma)$ 主项恒为正号，已修正旧注释中的反号笔误）。
- **异号象限（$\gamma_1\gamma_2<0$）**：$\Delta=2\min(|\gamma_1|,|\gamma_2|)$，压制达 $e^{-\pi\min(|\gamma_1|,|\gamma_2|)}$（$|s|\gg 1$ 时两象限幂律指数皆为 $-\frac12-m$；$m=0$ 处同/异号幅度分离超 $10^{17}\times$）。
- **临界平滑阈值 $m_c(L^1)=\frac32,\ m_c(L^2)=\frac12$**：
  - $m=2$（$G_1$）：$L^1$（尾项 $T^{-1/2}\log^2 T$）与 $L^2$ 双收敛；
  - $m=1$（$G$）：$L^1$ 发散（$T^{1/2}\log^2 T$），仅在无穷时间 Besicovitch $B^2$ 意义下 $L^2$ 收敛（有限 $\log X$ 窗受零点和 $\gamma_1+\gamma_2$ 密度 $\asymp\omega\log^2\omega$ 频率拥挤放大）；
  - **$m=0$（单点 $r_2(N)$）**：$L^1\asymp T^{3/2}\log^2 T$ 与 $L^2\asymp T\log^2 T$ 同时按 $T$ 正幂彻底发散。

### 2.2 双通道短区间 $H$-级联壁垒（总窗长对齐与方法 I 的 $(\log X)(\log\log X)$ 地板）

统一按**总区间长度 $L_{\mathrm{int}}$** 度量每处大偶数附近保证存在哥德巴赫数的最短窗口（方法 I 区间 $(X,X+H]$ 长 $H$；Fejér 核 $K_H$ 覆盖 $(X-H,X+H)$ 长 $2H$；仅偶核 $F_H(2\alpha)$ 覆盖 $(N-2H,N+2H)$ 长 $4H$，含 $2H$ 个偶数）：

**定理 2.2（方法 I 的 $(\log X)(\log\log X)$ 地板与方法 II 的 $K_H$-加权 Parseval 墙）**：
1. **方法 I（物理空间 $2k$ 阶矩 Hölder）停在 $(\log X)(\log\log X)$ 而非 $\log X$**：在高斯 $2k$ 阶矩 $M_{2k}(X,H)\sim(2k-1)!!\,X(H\log(X/H))^k$ 下，因子 $((2k-1)!!)^{1/k}\sim 2k/e$ 迫使阈值满足 $H>(1+\varepsilon)\frac{2k}{e}(\log X)^{1+1/k}$。对 $k\approx\ln\log X$ 优化后，极限地板锁定于
   $$H\;\gg\;(\log X)(\log\log X)$$
   （脚本认证 $X=10^{10},10^{50},10^{100},10^{500}$ 时 $\min_k H/\log X=7.01,10.17,11.57,14.80\to\infty$，绝不可误写作 $\log X$！）。同时，仅凭素数计数 $N_u\in\mathbb{Z}_{\ge 0}\implies N_u^{2k}\ge N_u$（无需区间不相交假设），当 $H\le\frac14\log X$ 时无条件有亚逾渗下界 $M_{2k}(X,H)\ge c_k X H(\log X)^{2k-1}$。
2. **方法 II（非负 Fourier 核 $\widehat{w}\ge 0$ 与严格 $K_H$-加权优弧剥离）**：由精确 Fejér–Parseval 恒等式与尖锐 Fejér–Riesz 界 $\widehat{w}(0)\le H$，已证 RH 得 $L_{\mathrm{int}}\gg(\log X)^2$，RH + 对关联得 $L_{\mathrm{int}}>(2+\varepsilon)\log X$。在已证 GRH 下向优弧 $\mathfrak{M}(Q)$（$Q=X^{1/2^-}$）剥离时，**必须保留核权重 $K_H$**：由 Gallagher–Montgomery 奇异级数均值相消得
   $$\int_{\mathfrak{M}(Q)}|S(\alpha)|^2 K_H(\alpha)\,d\alpha\;\sim\; H X+X\max\bigl(0,\,\log(Q/H)\bigr)$$
   （脚本在 $X=4096$ 经 FFT 认证：$H=32$ 在 $Q=1\to 16$ 几乎不动，而 $H=8$ 在 $Q=8\to 32$ 清晰抬升 `8.08 -> 9.70`），仅当 $Q>H$ 才释放对数增益，最终将总窗长推至 **$L_{\mathrm{int}}>(1+\varepsilon)\log X$**（即 $2H>(1+\varepsilon)\log X$，等价于 §5 偶核 $4H>(1+\varepsilon)\log X\iff H>(\frac14+\varepsilon)\log X$）。在单点 $H=1$ 处（精确方差常数 $\log X - 2$，而非大 $H$ 的 $\log X-\gamma-\ln(2\pi)$），$\widehat{w}\equiv 1$ 留下无条件劣弧 Parseval 地板 $(1-\theta)X\log X\gg\mathfrak{S}(X)X$，独立于全阶 GUE 与 Ratios 猜想。

### 2.3 精确 GUE 数方差（剔除 GOE 误植）与归纳型凸偶极子零点同谱

1. **精确 GUE 数方差（严禁混入 GOE 的 $-\pi^2/8$）**：GUE（$\beta=2$）的精确数方差由正弦核给出
   $$\Sigma^2_{\mathrm{GUE}}(L)=L-2\int_0^L(L-u)\,\mathrm{sinc}^2(\pi u)\,du=\frac{1}{\pi^2}\bigl(\ln(2\pi L)+\gamma+1\bigr)+O(L^{-2})$$
   （$L=1,2,3,5$ 处精确值为 **`0.3442, 0.4157, 0.4571, 0.5090`**）。常数项 $-\pi^2/8$ 属 GOE（$\beta=1$），误植入 GUE 会导致全范围系统性低估 `-0.125`（低高度实测数方差偏低源自 Berry 饱和效应，而非 $-\pi^2/8$）。
2. **归纳型凸偶极子 $S_{\mathrm{global}}^{(30),\mathrm{dip}}$ 的 $\mathrm{Re}(s)>-1$ 全纯零点同谱**：在稀疏双指数塔 $\{N_j\}$ 上，若沿用非归纳上界删点集 $D_{\mathrm{hi}}(N_j)$ 会在新旧层间漏出交叉对（脚本在 `(2000, 10000, 50000)` 上复现漏值 `r(50000) = 3034.5 > 0`）。改为**按 $j$ 归纳定义** $D_{\mathrm{hi}}(N_j):=\{m\in[N_j/2,N_j):f^{(j-1)}(m)f^{(j-1)}(N_j-m)>0\}$，将每个 $\Lambda(m)\delta_m$ 替换为保零阶与一阶矩的非负同余凸偶极子 $\frac{b}{a+b}\Lambda(m)\delta_{m-a}+\frac{a}{a+b}\Lambda(m)\delta_{m+b}$（$c_\pm\equiv m\pmod{30}$），由无条件 Brun–Titchmarsh 常值块界 $a_m,b_m\le B(30)=O(1)$，塔和微扰 $E(s,\chi)$ 在 $\mathrm{Re}(s)>-1$ 上对 $\chi=\mathbf{1}$ 与一切 $\chi\pmod{30}$ 绝对一致收敛全纯——100% 保持全部非平凡零点、全阶 GUE 统计与 $s=0$ 极点留数，同时严格实现全塔 $r(N_j)\equiv 0$（脚本认证 $M_0,M_1,\bmod 30$ 误差 $<10^{-7}$）。须诚实注明：该权重为分数加权（非整数欧拉积），且在首个排除素数 $q=7\nmid 30$ 处暴跳 `326.8x` 失稳。

---

## 三、割圆模 $m$ 唯一性与 Maier 矩阵 Regime IV 精确守恒

### 3.1 模 2 奇偶性 $z=-1$ 的全 $\theta$ 唯一性与无条件模 4 强分裂

在 `Ewens(L)` 上，精确 Chu–Vandermonde 恒等式与欧拉反射公式给出 $\lim_{L\to\infty}L\mathbb{E}_{\mathrm{Ewens}(L)}[W_{\mathrm{step}}^{(\lfloor\theta L\rfloor/L)}z^\ell]=\frac{\sin(\pi z)}{\pi}\bigl(\frac{1-\theta}{\theta}\bigr)^z$。

**定理 3.1（有界 $\ell$-仅函数唯一性与模 4 无条件强分裂）**：
1. 设 $h\in\ell^\infty(\mathbb{Z}_{\ge 1})$（注意：因 $W_\psi$ 在无穷测度 $(\Delta,\mathbb{E})$ 上未必属 $L^1$，配对严格定义为 $\lim_{L\to\infty}L\mathbb{E}_{\mathrm{Ewens}(L)}[W_\psi h(\ell)]=\sum_{k\ge 1}h(k)\mathbb{E}[W_\psi\mathbf{1}_{P_k}]$）。只要对某 $\theta_0>0$ 满足全部平滑阶跃权正交，Laurent 级数 $H(z)=\sum_{k\ge 1}h(k)z^{-k}$ 经 Liouville 定理唯一迫使 $h(k)=c_1+c_{-1}(-1)^k$；零均值唯一留下 **$z=-1$（模 2 奇偶性）**。有界性条件不可省去：无界序列 $h(k)=2^k$ 在全部 $r\ge 2$ 上即被 $W_{\mathrm{step}}^{(r/L)}$ 精确湮灭（脚本以精确有理数核验）。此外 $W_{\mathrm{ramp}}^{(1/2)}(\mathbf{x})=-2\min(2x_1,1-2x_4)_+\le 0$ 在全体 $P_4$ 上精确成立。
2. 对任意部数依赖密度，残余平移抬升给出 $\theta_{\mathrm{crit}}(m,r)\le\theta_{\mathrm{gap}}(m-1)$；外扩区间 Richert 加权筛认证 $\theta_{\mathrm{gap}}(2)\in[1/2,0.53664]$、**$\theta_{\mathrm{gap}}(3)\in[1/3,0.35331]<1/2$**、$\theta_{\mathrm{gap}}(4)\in[1/4,0.26165]$、$\theta_{\mathrm{gap}}(5)\in[1/5,0.20785]$。由 Bombieri–Vinogradov 立即无条件推出：大偶数移位素数 $\{N-p\}$ 必发生模 4 强分裂，且 $w_-$ 内全体偶层 $P_2,P_4,P_6,\dots$ 均须携带严格正密度。
3. 复相位形变 $f_\phi(n)=e^{i\phi\Omega(n)}$ 的 Granville–Soundararajan 伪装距离 $\mathbb{D}(f_\phi,1;X)^2=(1-\cos\phi)\sum_{p\le X}1/p$ 在 $\phi=\pi/2$ 处转折，但 `f_flip` 对全部 $\Omega(N-p)\bmod m$ 直方图与复相位和 $\mathcal{G}_N(\phi)$ 零误差保真，伪装距离无法打破固定偶数奇偶壁垒。

### 3.2 Maier 矩阵四区规律与 Regime IV 精确守恒（证伪 $u>2$ 偏离假说）

对素数阶乘 $P(z)=\prod_{p\le z}p$，精确有理恒等式 $\mathfrak{S}(M\cdot P(z))=\frac{P(z)}{\phi(P(z))}\mathfrak{S}_{>z}(M\cdot P(z))$ 表明局部奇异级数仅含**一次** $P(z)/\phi(P(z))$。取短窗 $y=z^u$（$u>1$），四区 Maier 倍率严格如下：

| 区间 | 构型定义 | 精确渐近 Maier 倍率 | 认识论状态与说明 |
|---|---|---|---|
| **Regime I** | 无限制 $r_2(M\cdot P(z))$ | $M_{\mathrm{Gold}}^{\mathrm{I}}\equiv 1$ | 无短窗粗糙约束，无 Maier 振荡 |
| **Regime II** | $N=M\cdot P(z)$，$p_1\in(kP(z),kP(z)+y]$ | $M_{\mathrm{Gold}}^{\mathrm{II}}(u)=e^\gamma\omega(u)$ | $P(z)\mid N\implies b$ 仅受单侧粗糙约束 |
| **Regime III** | 2D 短盒乘积 $\pi(I_1)\pi(I_2)$（无固定 $N$ 约束） | $M_{\mathrm{Gold}}^{\mathrm{III}}(u)=(e^\gamma\omega(u))^2$ | 100% 无条件（纯 Gallagher PNT in AP） |
| **Regime IV** | $N=M\cdot P(z)+2$，$p_1\in(kP(z),kP(z)+y]$ | **$M_{\mathrm{Gold}}^{\mathrm{IV}}(u)\equiv(e^\gamma\omega(u))^2$（$\forall u>1$）** | **证伪"$u>2$ 偏离 $(e^\gamma\omega(u))^2$"的朴素筛预测！** |

**定理 3.2（Regime IV 精确守恒定理，证伪朴素 $\kappa=2$ 偏离）**：
在 Hardy–Littlewood / Bateman–Horn 猜想下，对任意 $u>1$，孪生 $z$-粗糙计数 $\Phi_2(z^u,z)$ 的每一分解型 $(\Omega(b),\Omega(b-2))=(k_1,k_2)$ 均共享局部奇异级数 $2C_2(1+O(1/z))$，而对数体积独立分解为 $\rho_{k_1}^{\mathrm{rough}}(u)\rho_{k_2}^{\mathrm{rough}}(u)$（等价地，在 $b(b-2)$ 上应用 Buchstab 恒等式每次仅缩放单侧因子，满足 $\frac{d}{du}(u^2\omega_2(u))=2u\,\omega(u)\omega(u-1)=\frac{d}{du}(u^2\omega(u)^2)$）。于是 $\Phi_2(z^u,z)\sim 2C_2\frac{z^u}{(\log z)^2}\omega(u)^2$，乘以 $P(z)/\phi_2(P(z),2)\sim\frac{1}{2C_2}(e^\gamma\log z)^2$ 精确消去 $2C_2$，对**全部 $u>1$** 恒有
$$M_{\mathrm{Gold}}^{\mathrm{IV}}(u)\;\equiv\;\bigl(e^\gamma\omega(u)\bigr)^2.$$
脚本在 $z=179,\ u=2.5$（$y=428679$）直接枚举证实：Regime IV 实测倍率 **`0.96140`** 与 1D 平方 **`0.96150`** 吻合至 `diff = 0.00009`（渐近值 `1.00259`），彻底证伪朴素 $\kappa=2$ 筛预测 `1.25752`。此外因 $\omega(u)\ge 1/2\implies e^\gamma\omega(u)\ge 0.89054>0$，Maier 矩阵既不会造成零表示，也因依赖行平均且不变于 $w_-$ 而无法证明固定偶数 $1+1$。

---

## 四、Rényi-$\alpha$ / TV 信息相变、$\alpha>2$ 反例与上极点更新漂移证伪

### 4.1 归一化 Amari–Bregman 对偶、Pieri–Hook 精确 1-Bit 塌缩与 Catalan 抬升

定义 $\psi_\alpha(u)=\frac{u^\alpha-1-\alpha(u-1)}{\alpha-1}$（$\alpha\neq 1$）、$\psi_1(u)=u\ln u-u+1$，恒满足 $\psi_\alpha(0)\equiv 1$ 且关于 $\alpha>0$ 严格递增，经精确恒等式 $D_\alpha(Q_f\|\mathbb{P}_n)=\frac{1}{\alpha-1}\ln\bigl(1+\frac{\alpha-1}{n}\mathcal{R}_\alpha^{(n)}(f)\bigr)$ 桥接概率测度 $\mathbb{P}_n$ 与素数归一化测度 $\Pi_n=n\mathbb{P}_n$。

**定理 4.1（Pieri–Hook 精确公式、1-Bit 塌缩与 Catalan 非负抬升）**：
1. 对一切整数 $n\ge 2$（含奇偶数）与 $0\le r\le n-2$，$\mathcal{V}_r^{(n)}=\bigoplus_{\mu_1\ge n-r}\mathbb{R}\chi_\mu$，无约束 $L^2$ 下界在 $\mathbb{Q}$ 上精确等于 $\mathcal{E}_{2,\mathrm{uncon}}^*(n,r)\equiv\frac{n}{n-r-1}\to\frac{1}{1-\theta}$。在 $r=n-2$ 处唯一余下符号表示 $(1^n)$，强制 $w_-=2\mathbf{1}_{\Omega\text{ 偶}}$，将全部 Rényi-$\alpha$ 谱（$\alpha\in(0,\infty]$）塌缩为平坦的 **`1.0000 bit`（$\ln 2$）**（脚本在 $n=2..9$ 精确有理核验）。注：在 $\mathbb{P}_n$ 下 $w_-$ 具固定有界 $\chi^2=1,\ \mathrm{KL}=\ln 2$，而在 $\Pi_n=n\mathbb{P}_n$ 下 $\mathcal{R}_\alpha^{(n)}(w_-)=n\psi_\alpha(w_-)\to+\infty$，两者完全自洽无矛盾。
2. 在 $\theta=1/2$ 处，$\Lambda^{(1/2,1)}((1/2m)^{2m})=(-1)^{m-1}C_{m-1}$（精确带号 Catalan 数），对全部 $\theta\in(0,1)$ 严格推出非负抬升 $\mathcal{E}_2^*(\theta)>\frac{1}{1-\theta}$。在 $\theta\to 0^+$ 时，上界 $1+\frac{\alpha}{2}e^\gamma\theta+O(\theta^2)$ 与 $\alpha=2$ 下界 $1+\theta+O(\theta^2)$ 精确成立（$\alpha\neq 2$ 的小 $\theta$ 紧下斜率尚未证明）。

### 4.2 三项关键反审证伪与精确修复（TV 跃变、$v=-2$ 反例、Dickman 漂移）

**定理 4.2（$\theta=1/2$ 处全变差 TV 的不连续跃变——证伪连续密度上 $\mathcal{T}^*(1/2)=1$）**：
在开区间 $(0,1/2)$ 上，粗糙存活者 $f_{\mathrm{rough}}^{(\theta)}\ge 1$ 给出 $\mathcal{T}^*(\theta)\equiv 1$（左极限 $\mathcal{T}^*(1/2^-)=1$）。然而在连续密度锥 $\mathcal{F}_0(1/2)$（乃至开约束 $\mathcal{V}_{1/2^-}$）上，**$\mathcal{T}^*(1/2)=1$ 为假**！令 $t=\Lambda^{(1/4,1)}\in\mathcal{V}_{1/4}$、$S_{1/2^-}=\sum_{x_i<1/2}x_i\in\mathcal{V}_{1/2^-}$，显式对偶见证
$$U_a(\mathbf{x}):=1+a\,t(\mathbf{x})-\frac{a}{4}t(\mathbf{x})^2-4a\,S_{1/2^-}(\mathbf{x})\;\in\;\mathcal{V}_{1/2^-}\qquad\bigl(a\in(0,1/4]\bigr)$$
满足 $U_a(1)=1+\frac34 a$、$U_a|_{\mathrm{comp}}\le 1$ 处处成立，结合精确四阶矩 $z\mathbb{E}_\Pi[(\Lambda^{(z,1)})^4]=\frac56+\frac{1}{6m^2}\implies M_4(\mathrm{comp},1/4)=\frac73$，在 $a=1/4$ 经 Markov 界立得无条件不连续跃变
$$\mathcal{T}^*(\theta)\;\ge\;\mathcal{T}^*(1/2)\;\ge\;\frac{133}{128}=1.0390625\;>\;1\qquad(\forall\,\theta\in[1/2,1))$$
（脚本在 $\mathrm{Ewens}(8,12,16)$ 上直接评估 $U_a$ 得对偶下界 `1.1371 -> 1.1502 -> 1.1513`，而 $f_\triangle$ 给上界 $\mathcal{T}^*(1/2)\le 3/2$）。

**定理 4.3（$\alpha>2$ 无条件极点下界的 $v=-2$ 精确反例）**：
对于 $\alpha>2$（记 $q=\frac{\alpha}{\alpha-1}\in(1,2)$），Fenchel 共轭余项 $g_q(v)=(1+v/q)_+^q-1-v$ 满足 $\frac{-1-v}{v^2}\le\frac{q-1}{q^2}=\frac{\alpha-1}{\alpha^2}$ 对所有 $v<-q$ 成立的断言是**错误的**：取 **$v=-2<-q$**，精确有理计算给出
$$\frac{-1-(-2)}{(-2)^2}=\frac{1}{4}\;>\;\frac{\alpha-1}{\alpha^2}\qquad(\forall\,\alpha>2;\text{ 如 }\alpha=3:\ \tfrac14>\tfrac29,\ \alpha=10:\ \tfrac14>\tfrac{9}{100}).$$
全实轴上 $g_q(v)/v^2$ 的真正尖锐全局上界恒为 $\frac14$，因此 $\Lambda^{(\theta,1)}$ 对偶对一切 $\alpha\ge 2$ 仅给出 $\mathcal{R}_\alpha^*(\theta)\ge\frac{1}{1-\theta}$（已由单调性 $\mathcal{R}_\alpha^*\ge\mathcal{E}_2^*$ 平凡蕴含）。真正成立的加强极点下界属于 $f\le 2$ 奇偶包络：$\mathcal{I}_{\mathrm{KL}}\ge 1+(2\ln 2-1)\frac{\theta}{1-\theta}$、$\mathcal{H}^2\ge 1+(3-2\sqrt{2})\frac{\theta}{1-\theta}$、$\mathcal{T}\ge\max(1,\frac{1}{2(1-\theta)})$。

**定理 4.4（Dickman 更新上极点漂移证伪与单模障碍修复）**：
对阶跃核 $G(t)=-\mathbf{1}_{t\in[a,1]}$（$a=1/U$），精确 Volterra 核确为负 Dickman 导数 $M(v)=-\rho(v/a-1)/v$；但因其平均步长 $\mu_1=\int_a^1 v(-M(v))\,dv\approx e^\gamma/U$，实际更新解 $G(T)=\int_a^1 G(T-v)(-M(v))\,dv$ 在 $T=1/c$ 处的漂移按 $\sim\frac{U\rho(U)}{e^\gamma c}$ 放大，而非 $c^{-1}\rho(U)$。脚本以精确套叠权重在 $c=0.05$（$T=20$）直接求解，对 $U=4,5,6,7$ 分别违背朴素上界 $20\rho(U)$ 达 **`2.03x / 2.77x / 3.36x / 3.93x`**；且残余 $\delta>0$ 无法通过重缩放化为非负 $f\in\mathcal{F}_0(\theta)$（奇层变负），能量标度亦高于 $O(\frac{1}{1-\theta})$。因此**在 $\theta\in(1/2,1)$ 上尚未证明任何 $O(\frac{1}{1-\theta})$ 匹配上极点**。同时，单模无残余障碍（不存在 $G\in[-1,0]$ 使 $M\le 0$ 且 $\int_0^1 M=-1$）的严格证明来自更新守恒极限 $\lim_{T\to\infty}G(T)=\frac{1}{\mu_1}\int_0^1 G(t)\bigl(\int_t^1(-M(v))\,dv\bigr)\,dt>-1$，而非有限 $T$ 极值原理。

**附注（$\theta=1/2$ 帕累托交叉值与整数三层级熵分层）**：收敛细化积分给出零 Chowla 对手 `f_Uncond5_rep` 的连续能为 $(\mathcal{H}^2,\mathcal{I}_{\mathrm{KL}},\mathcal{E}_2,\mathcal{R}_3,\mathcal{T})=(1.8535,2.6430,4.2639,6.1577,5.1646)$；$\mathrm{Ewens}(16)$ 上 `f_MaxEnt` 精确交叉值为 $(1.2014,1.4328,2.0301,2.9241,1.4694)$。在真实偶数 $[1,N-1]$ 上，全局 Bregman KL 比特代价将零表示敌手严格劈为三层：$\Theta(N/(\ln N)^2)$（`A_del` $1.4427K_0$、`f_flip`/$S_{\mathrm{global}}$ 精确 $2K_0$）$\ll\Theta(N/\ln N)$（`Lock`、$f_\triangle$、`Uncond5`、$f_{\mathrm{MaxEnt}}^{(1/2)}$）$\ll\Theta(N)$（$w_-$ 精确 $1\text{ bit/整数}$、含全 $k$ 尾部的 $L^\infty$ 敌手）。

---

## 五、固定模零点同谱、乘性混沌二重锁与反例解剖边界

### 5.1 固定模零点同谱、50%/50% 优劣弧劈裂与 `A_del` 的 $+\theta^2/8$ 自作用项

1. **固定模全右半平面零点同谱**：对任意固定偶模 $M=P(Q_0)$，经无条件 Brun–Titchmarsh 常值块长 $B(M)=O_M(1)$ 在双指数塔 $N_k=2^{2^k}$ 上构造的 `S_global^{(M)}` 满足 $r(N_k)=0$，且对一切 $q\mid M$ 与一切 $\chi\pmod q$，其形式 Beurling 积（注：非整数乘性 Dirichlet 级数）满足 $\zeta_{S^{(M)}}(s,\chi)=L(s,\chi)E_M(s,\chi)$（$E_M\in\mathcal{O}^\times(\{\mathrm{Re}(s)>0\})$），100% 复刻全部零点与全阶 GUE 统计；逐点 Lindelöf 最坏比落于多项式高度 $t\asymp N_k$。而在首个未纳入素数 $q\nmid M$ 处收敛横坐标骤跳至 $\sigma_a=1$；增长模临界墙为 $M_{\mathrm{abs}}\asymp\sqrt{N}\log N$、$M_{\mathrm{bal}}\asymp N^{3/4}\sqrt{\log N}$、$M_{\mathrm{geom}}=N/2$（Mertens 饱和仅在小尺度有效，当 $Q_0\ge 17$ 即被 $M_{\mathrm{geom}}=N/2$ 严格覆盖）。
2. **GRH 极限 50%/50% 相干能量劈裂与无条件 $L^4$ 地板**：在窄不相交优弧（$W\to\infty,\ WQ^2/N\to 0$，如 $Q=\sqrt{N}/(\log N)^B$；线性 $W$ 误差界依赖 Selberg/Saffari–Vaughan 均方 GRH 方差）下，相干优弧 Parseval 能量精确占 $\frac{\theta\log N+c_{\mathrm{MV}}+o(1)}{\log N-1}$（$c_{\mathrm{MV}}=\gamma+\sum_p\frac{\log p}{p(p-1)}\approx 1.332582$），于已证 GRH 边界 $\theta=1/2^-$ 严格劈裂为 **50% 优弧 / 50% 劣弧**（字面 $Q=c\sqrt{N}$ 因优弧占正测度 $m_0$ 会额外混入 $+m_0/2$ 背景白噪声）。由此无条件导出劣弧 $L^4$ 地板 $\int_{\mathfrak{m}}|S|^4\ge(\frac14-o(1))N^2(\log N)^2$ 与 Bessel 例外集下限 $\ge\frac{(\log N)^2}{4\mathfrak{S}(N)^2}$。
3. **`A_del` 的 $+\theta^2/8$ 二次自作用项（修正原 $1-\theta$ 公式）**：对于随机选边删点 `A_del^{rand}`（$S_D=\frac12 S_G+\frac12 S_\xi$），因精确欧拉留数恒等式
   $$H_N(0):=\frac12\prod_{\substack{p\mid N\\ p>2}}\frac{p-1}{p}\prod_{\substack{p\nmid N\\ p>2}}\frac{(p-1)^2}{p(p-2)}\;\equiv\;\frac{1}{\mathfrak{S}(N)},$$
   二次自作用项 $\int_{\mathfrak{M}}S_D^2 e(-N\alpha)\,d\alpha$ 并非 $o(N)$，而是精确贡献 $+\frac{\theta^2}{8}\mathfrak{S}(N)N$，故
   $$I_{\mathfrak{M}}(A_{\mathrm{del}}^{\mathrm{rand}})\;\sim\;\left(1-\theta+\frac{\theta^2}{8}\right)\mathfrak{S}(N)N$$
   （仅单侧上半区间删点 `A_del^{hi}` 满足 $(1-\theta)\mathfrak{S}(N)N$；脚本在 $N=16384,\ \theta=0.35$ 经 FFT 认证 `S_D^2` 贡献 `0.0447` 对比单侧 `0.0086`），而 `f_flip^rand` 精确抵消交叉项并保真 $I_{\mathfrak{M}}\sim+\mathfrak{S}(N)N$。另由 445 个 Backlund 零遗漏认证活零点，`Lock \eta_1^{dbl}`（$N=2M$）因 $\mathcal{Z}_\zeta\sqcup\mathcal{Z}_{L(\cdot,\chi_M)}$ 触发 `GUE \oplus GUE` 三重杀灭（$N^+(T)$ 翻倍、$R_2(0)=P(0)=2w_1w_2\to\frac12$、一般形状因子 $K^{\mathrm{sup}}(\alpha)=1-(w_1-|\alpha|)_+-(w_2-|\alpha|)_+$、Parseval 能量翻倍）。

### 5.2 乘性混沌（GMC）与确定性去随机化二重锁（修正三项误判）

1. **精确 Steinhaus 恒等式与 `f_flip` 逐点盲区**：对任意实权 $w$，$V_2^{\mathrm{St}}(w;N)=\|w\|_2^2+r_w(N)-\mathbf{1}_{2\mid N}w(N/2)^2$（含素中点情形精确成立），而对**一切**完全乘性函数 $f$ 均逐点满足 $S_{\mathrm{bil}}(f_{\mathrm{flip}};f)\equiv S_{\mathrm{bil}}(\mathbf{1}_{\mathbb{P}_N};f)$，分离 `f_flip` 严格依赖布尔性；完全乘性 Rademacher 互素非对角素碰撞服从 $(kp_1+1)(kp_2+1)=kN+1=s^2$（$N=2^r$ 奇素数碰撞精确为零）。
2. **粗糙集混沌见证 $\Psi_{\mathrm{chaos}}$ 的 $M=N^{4/3}$ 截断证伪**：在零素数神谕粗糙集 $R_{N^{1/3}}^{\mathrm{sqf}}$ 上，$\Psi_{\mathrm{chaos}}(W;N)=4\mathbb{E}[S_{\mathrm{rough}}(W)\overline{S_{\mathrm{rough}}(1)}]-\mathbb{E}[S_{\mathrm{rough}}(W)\overline{D_M^2}]=4R_{PP}(W)-8R_{S_2 S_2}(W)$ 仅在 **$M\ge N^2/4$**（若排除 $u,v=1$ 则需 $N^{5/3}/4$）时成立。原"可锐截断至 $M=N^{4/3}$"为**假**：在 $N=1000,\ M=10000$ 处因丢失因子对 $(1,m)$ 与 $(p_1,pp_2)$，直接使 $\Psi_{\mathrm{chaos}}(w_-)$ 由 `0` 破坏为 **`+288`**（脚本精确复现）。无论如何，其去随机化锁死于超临界粗糙除数相关 $\sum\tau(x)\tau(N-x)$。
3. **Harper GMC 低矩双区符号反转**：经保测对合 $f\mapsto\lambda f$，$w_-$ 与 $\nu_-$ 共享反相关平均 $\frac12(F_y\pm F_y^{(-)})$，使精确无噪 $L^4$ 在素数阶乘 $N=2310$ 上呈 `nu_- (E_off=0) < TRUE < w_- < ODD`，而在典型渐近偶数（$N=1000,4096,10000$）上**反转**为奇偶杀灭三明治 **`w_-, nu_- < TRUE < ODD`**（对应 $L^1/L^2$ 的 `ODD < TRUE < w_-, nu_-`），证伪 Harper 低矩破奇偶。
4. **四族确定性去随机化二重锁（修正合数模与阿基米德常数）**：
   - **素数模 Dirichlet 特征**：精确 Tent-Cusp 闭式 $T_q^{\mathrm{even}}(N)-T_q^{\mathrm{odd}}(N)=r$（$2\mid m$）或 $q-r$（$2\nmid m$）$\in[0,q]$（$N=mq+r$）锁定奇偶分离阈值 $Q_{\mathrm{crit}}^{\mathrm{Dir}}=N$（$q\ll N/(\log N)^2$ 时 `A_dark^{res}(q)` 零误差伪装）。
   - **合数模 $q=q_1 q_2$ 阈值修复（证伪 $\min(q_1,q_2)\le N/2$ 与一般 $q>N^2/4$ 锁）**：奇集合上 $(b-a)(a+b-N)\equiv 0\pmod{q_1 q_2}$ 蕴含模 $\max(q_1,q_2)$ 同余，故精确 Steinhaus 相等的充要条件为 **$\max(q_1,q_2)>N/2$**，而非 $q_1,q_2>N/2$！脚本在 $N=4096$ 给出直接反例 $q=3\cdot 2053=6159$（仅 $1.50N$，比 $N^2/4$ 小 `681x`）以及 $5\cdot 2053,17\cdot 2053$，均精确满足 $V_2^{\mathrm{Dir}}\equiv V_2^{\mathrm{St}}$（$q>N^2/4$ 仅适用于平衡模 $q_1\approx q_2$）。
   - **二次特征 $\chi_p$**：偏置 $-\chi_p(-1)|A|/(p-1)$，奇偶分离锁死于 $D_{\mathrm{crit}}^{\mathrm{quad}}=N$ 及 $\gg(\log N)^2$ 抽样地板。
   - **阿基米德特征 $n^{it}$ 与精确常数 $C_{\mathrm{Arch}}\approx+1.022$**：高斯平滑连续积分满足 $I(T)=\frac{\sqrt{2\pi}}{4T}(\log T+C_{\mathrm{Arch}})+O(T^{-2})$，其中精确常数为 **$C_{\mathrm{Arch}}\approx+1.022$**（脚本测得 `+1.025`，修正旧误估 $-\log 4-1=-2.386$）；临界高度为 $T_{\mathrm{crit}}^{\mathrm{exc}}=\Theta(N)$、$T_{\mathrm{crit}}^{\mathrm{full}}=\Theta(N\log N)$、$T_{\mathrm{exact}}=\Theta(N^2/(\log N)^2)$，分析上等价于全劣弧二元圆法。

### 5.3 反例解剖：零半素数规避、局部反冲、von Mises 相位熵与 $E_+$ 可见性

1. **零半素数规避与离散 `Ewens(14)` 边界伪影警示**：在连续 $\mathrm{PD}(1)$ 无上界 Type-I 锥中，奇隙密度 $f_\psi^{\mathrm{odd}}$ 严格证明对一切 $\theta<1/2$ 有 **$S_2^{*,\mathrm{noH}}(\theta;z)\equiv 0$**（全局奇偶平衡 $\alpha=0$ 下仍有 $S_2^{*,\alpha=0}\le 1$ 于 $\theta<1/2$ 及 $\equiv 0$ 于 $\theta<1/3$）。**严禁将有限离散 `Ewens(14)` 上 $r=6/14$ 的值（`0.410`）引用作连续 $\theta=1/2^-$ 下界**：该正值纯系 $r=L/2-1$ 处剩余 $R'=1$ 的离散量化伪影（同模型在 $r=5/14\le\lfloor(L-3)/2\rfloor$ 精确给出 `0.000`，脚本核验）。强迫半素数飙升须借助上界帽 $f\le M$、跨过 $\theta>1/2$（如 $W_{\mathrm{even}}^{(\theta)}$ 与线性筛趋于 $2$）或双线性切换，但全范围仍锁死于奇偶夹逼 $S_2^*\le 2\le U_2^*$。（连续空间使用 `W_all` 守恒律须显式附可积条件 $\sum_{k\ge 4}2^{k-1}\int_{P_k}|f-1|\,d\mu<\infty$。）
2. **局部反冲二分与总窗长统一**：偶核 $F_H(2\alpha)$ 总窗长 $4H$，存在窗 $4H>(1+\varepsilon)\log N\iff H_{\mathrm{exist}}^{\mathrm{GRH+PC}}\sim\frac14\log N$ 与 §2.2 的 $2H>(1+\varepsilon)\log N$ 完全一致；而无符号强制局部正反冲锁死于 $H_{\mathrm{recoil}}^{\mathrm{unsigned}}=\Theta(N)$（`S_global^{(2)}` 局域反冲 $+1.00\times$，`f_flip^rand` 将 $\sum\xi^2\ge r_\Lambda(N)$ 全局传质至对角 $2p$，`Lock \eta_1^{dbl}` 由精确 Jacobsthal 和 $\sum_{x\bmod M}\chi_M(x(x-2h))\equiv -1$ 致零宏观局部反冲）。
3. **Bessel-MGF von Mises 相位熵与 $E_+$ 相对移位修复**：由逐项级数 $I_0(\kappa)\le e^{\kappa^2/4}$ 经 Legendre 对偶立得精确相位熵地板
   $$D_{\mathrm{KL}}(P_\psi\|U)\;\ge\;\kappa\rho-\log I_0(\kappa)\;=\;\rho^2+\frac14\rho^4+O(\rho^6)\;\ge\;\rho^2\;\sim\;\frac{4\mathfrak{S}(N)^2}{(\log N)^2},$$
   且 Bohr 集秩受限于 $d\log(1/\varepsilon)\le\log\log N+O(1)$（集中测度 $|B|\asymp\eta^2\mathfrak{S}(N)^2/(\log N)^2$ 需尖锐 `PC` $L^4$ 界）。在加性能量侧，单点穿孔的全局相对改变量 $\Delta E/E_+$ 为 **$\Theta(1/N)$**（而非 $O(1/N^2)$！当 $3\mid N$ 使 $\mathfrak{S}(N)>2$ 时甚至转负——脚本实测 $N=4096$ 为 `+0.58/N`，而 $N=4098$ 为 **`-1.12/N`**；仅纯 $\ell^2$ 差能量比 $\sum_{m\neq N}\Delta(m)^2/E_+$ 为 $\Theta(1/N^2)$），而局域反冲压过背景方差的锐阈值恰为 $H\ll\sqrt{N}/\log N$。

---

## 六、离线复算与可重现命令

在 `tools/spectral/` 目录下执行（纯 Python 3.12+ 标准库，离线、确定性、零 Monte Carlo，实测耗时约 `5.2s < 20s`）：

```sh
py -3 -E -S -B -X utf8 check_siegel_gue_regime4_gmc_barriers.py
```

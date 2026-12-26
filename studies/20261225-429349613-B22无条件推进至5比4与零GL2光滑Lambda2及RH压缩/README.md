# B22 的分离光滑指数、六顶点区域和半程除数塔（SV-77）

2026-12-25 · 作者 `429349613` · 2026-12-26 依 [IP-37](../../obstructions/20261225-lXiaoSel1-基线5702ae6六十四项实测勘误与回归验证.md) 第 34–40、59 项及支撑反例修订 · [专题复算](verify.py) · [独立有限证书](../../certificates/finite/b22/README.md)

这里把指数计算、算术估计和整条替换所需的输入分开。D1 的 $5/4$ 是**已有合格分解和下列谱估计时的严格上界**。SR-2 的 $16/15$ 是候选区域的对角和。E1 的 $2$ 倍界还需要同一支撑上的反射矩界。E2 有不依赖 RH 的单变量平方误差证明。E3 是有限恒等式，F1 是粗糙集的上界。本文没有证明逐偶数 $1+1$，也没有把整篇归入无条件或零 $\mathrm{GL}_2$ 的层级。

## 一、分离系数和光滑权

### D1 的输入与严格内域

沿用 [SV-76](../20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md) 的记号。在
$$
 \sum_{a u_1 v_1+bq=N}\alpha_{u_1}\beta_{v_1}\gamma_q\,
 \psi(a u_1 v_1/N),\qquad \psi\in C_c^\infty((\epsilon_0,1-\epsilon_0))
$$
中，$u_1v_1$ 和 $q$ 的倍段尺度分别记为 $M_1=N^{m_1},M_2=N^{m_2}$。设 $0<m_2\le m_1<1$，$h=m_1+m_2-1>0$，$H=N^h$，$U_1=N^u$，$V_1=N^v$，$v=m_1-u$。使用本节前须有真实的 $M_1$ 良因子分解，系数能按相应 $u,v$ 分离，且满足原估计所需的除数、光滑与互素限制。仅凭 $M_1$ 的总长度不能任选 $u$。

设 $h<1/4$，并能实现
$$
 t=\delta_u=\min\left(\frac{1-4h}{10},\frac{1-m_1}{2}\right),\qquad
 u=h+t,\qquad v=1-m_2-t.
$$
假定平方后归一化的八类贡献各有下表给出的指数上界，额外损失合计 $N^{O(\eta)+\varepsilon}$，剔除部分另有同精度界。**待验证的输入是这些对原和的上界及坏层处理**。表中后两列是对给定表达式的代数计算。

| 项 | 比值的指数 | 代入后的上界 |
|---|---|---|
| 对角 | $h-u$ | $-t$ |
| $k=0$ | $\max(u-m_2,h-u)$ | $-t$ |
| Maass 第一项 | $(5u-h-1)/2$ | $-t$ |
| Maass 第二项 | $(3u-h)/2-1/4$ | $-t$ |
| 全纯和 Eisenstein | $2u-1/2$ | $-3t$ |
| $m_0=0$ | $(3m_2-2+t)/2$ | $-t$ |
| 交叉项 | $(1-3v)/2$ | $-t$ |
| $m'=0$ | $m_2-1$ | $-t$ |

确有 $2t\le1-m_1$、$10t\le1-4h$。前者控制 $k=0$ 和 $m'=0$。后者给 Maass 两项分别至多 $-5t/2,-t$，以及 $2u-1/2\le-3t$，最后一个等号只在第一支取到最小值时成立。又 $3m_2+5t\le5/2-2m_1+m_2<2$，这同时控制 $m_0=0$ 和交叉项。开方后得到候选节省
$$
 \delta_{\rm phys}=t/2=\min\left(\frac{5/4-m_1-m_2}{5},\frac{1-m_1}{4}\right).
$$
实际结算须扣去所有额外损失。若这些损失可任意缩小，固定严格内点可取任意略小于 $\delta_{\rm phys}$ 的节省。$m_1\le4m_2$ 时第一支生效。$h=1/4$ 时 $t=0$，没有正余量。

* 在 $(m_1,m_2)=(99/100,11/50)$，未截顶的 $u=113/500$ 导致 $k=0$ 指数 $+3/500$。截顶后 $2u-1/2=-7/100<-3/200$。在 $(9/10,11/50)$，未截顶的实际预算为 $3/125$，小于原先声称的 $13/500$，截顶后为 $1/40$。
* 在 $m_1=m_2=31/50$，取 $u=61/250$ 给出账面节省 $1/500$。即使只要求严格为负，对角和两项 Maass 也已要求 $6/25<u<37/150$。均分 $u=31/100$ 时第一项为 $31/200>0$。三个指数 $(.21,.21,.20)$ 总和正确，但所有子和都脱窗。
* 在 $m_1=m_2=2/3$，代入 $u=1/3$、$1/4$，由光滑和标度 $h-\max e_i/2$ 分别得到 `TR sym` 的 $1/4$ 和 `TR asym` 的 $7/24$。两点都不在上述正节省的内域。第二点还须在原倍段关系给 $|m_0|\ll U_1/H=o(1)$ 时剔除非零 $m_0$，不能消去 $m_0=0$ 本身。

### 从物理和到指数表时必须保留的条件

1. **平方满部与逆元。** 在对 $(v_1,q)$ 用 Cauchy–Schwarz 前，按 $s=\mathrm{sq}(u_1)$ 拆分。这里 $s$ 为所有指数至少二的整素数幂之积。$u_1=s u_1^*$，$u_1^*$ 无平方因子且与 $s$ 互素。$s\le N^\eta$ 有 $O(N^{\eta/2})$ 个可能值（写成 $a^2b^3$，$b$ 无平方因子）。大 $s$ 的尾部须另估。在同层关系 $a u_1-a'u_1'=m_0q$ 中，只有 $(q,s)=1$ 才能直接推出 $s\mid m_0$。类似地，提取 $d^*=(u_1^*,(u_1^*)')$ 后需 $(q,d^*)=1$。再令 $\delta'=((u_1^*)'/d^*,m_0/(s d^*))$，$u_1''=(u_1^*)'/(d^*\delta')$。由约化同余和无平方性得 $(u_1'',a u_1)=1$。原先未经拆分的 $(u_1,u_1',a,m_0)=(3,25,5,5)$ 会给 $u_1''=5$，模 $15$ 无逆元。
2. **Poisson 与层数。** 在上述互素支，$a u_1^*-a'(u_1^*)'=(m_0/s)q$，$|m_0|\ll U_1/H$。先取 $v_1$ 的 Poisson 和，再在 $q$ 上按 CRT 提取固定类相位。完整和为 $S(m',kN\overline{u_1''};a u_1)$。专题脚本使用 $(s,d^*,\delta',u_1'')=(4,3,5,7)$ 检验一组高斯权，比较容差 $10^{-10}$。这不验证一般尖点的谱估计。对 $Q_{\rm eff}\asymp U_1^2/(s d^*)$、$M'_{\rm eff}=M'/(d^*\delta')$ 且归一化 $X_{\rm eff}=1$ 的预算，两类系数的求和分别为 $\zeta(3)\zeta(5/2)$ 和 $\zeta(5/2)^2<1.80$，无须把 $t$ 算成一次额外损失。
3. **密度与旧形式。** 写 $g_q=(q,N)$，$\widetilde q=q/g_q$，$\widetilde N=N/g_q$。对 $v\equiv1\bmod\widetilde q$ 且 $(v,q)=1$，容斥密度为 $\sum_{e\mid g_q,\ (e,\widetilde q)=1}\mu(e)/(e\widetilde q)$。去掉互素条件，在指定的 240 组中错 71 组。$g_q=g_{q,a}g_{q,u}g_{q,v}$ 的分拆数至多 $\tau_3(g_q)$。再展开 $\mathbf1_{(\widetilde q,\widetilde N)=1}=\sum_{c\mid\widetilde N,\ c\mid\widetilde q}\mu(c)$ 和 $\mathbf1_{(\widetilde a,c)=1}=\sum_{r\mid c,\ r\mid\widetilde a}\mu(r)$。在层 $reQ$、长 $ceM'$ 的模型中，两项系数分别是 $g_q^{-1/2}e^{1/4}r^{-1/4}\le g_q^{-1/4}$ 和 $g_q^{-3/4}e^{-1/4}c^{-1/4}r^{-3/4}$。固定 $(u_1,u_1')$ 的旧形式对角 $L_2$ 峰为 $-1/2+3/4=+1/4$，必须实际取得外层 $u_1'$ 的 $L_2^{-1}$ 收缩后才是 $-3/4$。
4. **解耦与 Hecke 平方。** 目标是在 $y=AU_1/(a u_1)$ 上用固定光滑窗做 Fourier 反演，再以 Mellin 反演分开 $(a,k,m')$ 及 $X_{m',k}$，保留 $m',k$ 的四种符号与零频。对 $|c_i|\le1$、$i\le M'$，Hecke 平方的粗上界遍历**全部** $d\mid(i,j)$。令 $i=dr_1,j=dr_2,r_1r_2=m$，则 $d\le M'/\max(r_1,r_2)\le M'/\sqrt m$。因此 $|c_m^{(2)}|\le 2M'\tau(m)/\sqrt m$，配合 $\sum_{m\le(M')^2}\tau(m)^2/m\ll\log^4(2M')$ 给出平方范数上界。只取 $d=(i,j)$ 会漏项。该粗计数不能替代坏素数处的 Hecke 关系、$(k_{\rm cop},N_{\rm cop})$ 提取、$e_{2,N}\le N^{2\eta}$ 的限制及旧形式 Gram 逆的分析。
5. **谱输入。** 使用 SV-76 的 `Lemma S1` 时保留 $(N,Q)=1$。小参数围道移至 $\operatorname{Im}r=-1$ 仅给 $O(x^2)$，要 $O(x^3)$ 须移至 $-2$ 并处理越过的 $-3i/2$ 留数。若这些层的估计均可用，且 $(2,4,4)$ Hölder 中 $\nu_f(1)$ 的归一化一致，则 Maass 项除以 $N/(HU_1)$ 后使用的预算为
$$
 \frac{U_1H}{N^{1/2}}\left(1+\frac{N^{1/4}}{U_1}\right)
 \left(\frac{U_1}{H}\right)^{3/2}
 =N^{(5u-h-1)/2}+N^{(3u-h)/2-1/4}.
$$
这解释了表中两项指数的来源。这里未从有限检验推出整套解析输入对任意系数成立。

### D2 的矩阶限制

非光滑 $|\eta_h|\le1$ 的 Hölder 模型取 $(2/(1-2s),1/s,2)$。仅有四阶矩时 $0\le s\le1/4$，零点处按极限理解。设 $\theta=7/64$，
$$
 h_{\max}(s;\beta)=\frac{1/4+s(1/2-2\theta)}{1+2\beta+2s(1-4\beta)}.
$$
导数分子是 $-2\theta+(3-4\theta)\beta$。在 $\beta=1/6$ 时该区间最大值为 $41/192$，故 $1+h_{\max}=233/192$。原模型的两个阈值为 $\beta_{\rm crit}=7/82$ 与 $\gamma_{6,\rm crit}=2\beta_{\rm crit}=7/41$。若只作代数替换，$s=1/3,\beta=1/6$ 给 $99/448>41/192$，但须另有六阶矩输入。这里的最优性仅针对给定矩阶及预算。

## 二、光滑 $\Lambda_2$ 的 SR 两个步骤

### SR-1 的互反相位与输入

给定 $q\sim Q,u\sim U,v\sim V$ 且 $(uv,N)=1$。对相关的 $u_1,u_2$ 记 $g=(u_1,u_2)$，$M_q=v u_1u_2/g$。只要 $(q,M_q)=1$，
$$
 \frac{\overline q_{u_1v}}{u_1v}-\frac{\overline q_{u_2v}}{u_2v}
 \equiv \frac{(u_2/g-u_1/g)\overline q_{M_q}}{M_q}\pmod1.
$$
即使 $(u_i,v)>1$ 也成立，因为公共逆元可约化到两个小模。将 $(q,v)$ 放在 Cauchy–Schwarz 外层，按 $q$ 作 Poisson，单个完整和用 Estermann 界 $|S(m,b;M)|\le\tau(M)\sqrt{M(m,b,M)}$。该相位步骤不需要 $\mathrm{GL}_2$。在零频、非零频及对角按原三线性预算得到相应上界后，候选节省为
$\sigma_{\rm SR1}(u)=\min(u/2,(2\beta-\alpha-u)/4)$，此式中的 $u$ 表示 $U$ 的指数。完整和的点态界单独不保证总和满足该预算。

### SR-2 的分解和剥离

沿用 [SV-75](../20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md) 的角色互换。设 $z=\lfloor\sqrt{2A}\rfloor$，$1\le a\le2A$。精确的 $K=2$ Heath-Brown 恒等式为
$$
 \mu(a)=2\mu(a)\mathbf1_{a\le z}
 -\sum_{\substack{d_1d_2m=a\\d_1,d_2\le z}}\mu(d_1)\mu(d_2).
$$
令 $b=\mu\mathbf1_{n>z}$，展开 $(\mu-b)*(\mu-b)*\mathbf1$。因 $(z+1)^2>2A$，$b*b$ 在本段为零。故短修正项不能在 $a\le z$ 时省去。

此恒等式**不保证**子积指数落在 $[\min(\delta,\alpha/3),\alpha/2]$。例如 $N=10^6,A=1000,\alpha=1/2,a=1009$，唯一三元组为 $(1,1,1009)$。所有子积等于 1 或大于 $\sqrt A$。因此在有合格分解时才可调用 SR-1。无合格分解的大 $m$ 支须另证 Type I 上界，并把主项与重数接回原和。

候选区域在 $0\le\alpha\le\beta\le1$ 中的上边界由
$$
 (0,1),\quad(2/5,4/5),\quad(4/9,2/3),\quad
 (1/2,4/7),\quad(32/61,34/61),\quad(8/15,8/15)
$$
依次连成。五条边的斜率均为负。剥离 $(g_0,r_a,r_b)\mid N$ 到 $(a^*b^*,N)=1$ 时，归一基数也改变。仅剥离 $r_b=N^{\rho_b}$，就得到 $(\alpha^*,\beta^*)=(\alpha,\beta-\rho_b)/(1-\rho_b)$。在 $(\alpha,\beta,\rho_b)=(.524,.555,.015)$，原点在域内且 $11\alpha+4\beta=998/125<8$，新点却有 $11\alpha^*+4\beta^*=7924/985>8$。

如距边界有固定余量，足够小的剥离指数可由连续性控制。大剥离部分仍要证明截断余项。不能以向下闭代替重标度或删去该尾部。$\beta<2/3$ 时 $1-3\beta/2>0$，而 $\beta\ge2/3$ 所需的原 $Z_{2A}$ 估计仍须单独检查。

故对角和 $16/15$、角点和 $66/61$ 与 $\alpha=1/2$ 时的 $4/7$ 是**几何参数**。区域占有序三角形的比例为 $2332/3843$，并入假定可用的 $\alpha<1/2$ 整条带后为 $4822/6405$。这两数由相邻顶点的梯形和得出，均不能标成已经取得的无条件解析覆盖比例。

### 与 IP-32 的关系

在筛–筛块给定分解中，$\theta/8>2\theta-1$ 当且仅当 $\theta<8/15$。该指数比较不能为 [IP-32](../../obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 中的另一块补足分布输入。[BFI 1986 第 207 页](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=5)、[第 209 页定理 10](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=7) 和 [第 249 页](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=47) 涉及自守谱与良分解权，固定剩余类 $a$，常数依赖 $a$。引用它的步骤不能称零 $\mathrm{GL}_2$，也未由此获得 $a=N$ 增长时的一致界。

## 三、Selberg 权与半程除数塔

固定 $Q\ge2$。令 $R$ 为支撑模数，$R=1$ 表示不附加互素条件。用同一套权
$$
 T_R=\{d\le Q:\mu^2(d)=1,\ (d,R)=1\},\qquad
 G_R=\sum_{r\in T_R}\frac1{\varphi(r)},\qquad
 \rho_d=\frac{\mu(d)d}{G_R}\sum_{\substack{r\in T_R\\d\mid r}}\frac1{\varphi(r)}
 \quad(d\in T_R).
$$
其余 $\rho_d=0$。记 $\beta_{Q,R}(n)=(\sum_{d\mid n}\rho_d)^2$。内和已含 $1/\varphi(d)$。有 $\rho_1=1$ 且 $|\rho_d|\le1$，因为 $G_R$ 中包含 $r=ak$ 的全部项，其中 $a\mid d$，$k\le Q/d$、$k\in T_R$、$(k,d)=1$，而 $\sum_{a\mid d}1/\varphi(a)=d/\varphi(d)$。

对 $j\in T_R$ 交换求和，$\sum_{j\mid d}\rho_d/d=\mu(j)/(G_R\varphi(j))$，这里用了 $\sum_{j\mid d\mid r}\mu(d)=\mu(j)\mathbf1_{r=j}$。用 $(d,e)=\sum_{j\mid d,e}\varphi(j)$ 展开便得
$$
 \sum_{d,e}\frac{\rho_d\rho_e}{[d,e]}=\frac1{G_R}.
 \tag{S}
$$
这是单变量二次型，不包括两端交叉相关。

### E1 的同支撑恒等式

令 $N$ 为充分大偶数，$L=\log N$，$Q=\lfloor N^{1/4}/L^B\rfloor$。取 $R=N$ 并显式限制
$$
 I(n)=\mathbf1_{Q<n<N-Q}\mathbf1_{(n,N)=1},\qquad
 f(n)=I(n)\mathbf1_{\mathbb P}(n),\qquad b(n)=I(n)\beta_{Q,N}(n).
$$
$h=f-b/4$ 满足 $|h|=b/4+f/2$，因为在 $f=1$ 处 $b=1$。记 $\langle g,k\rangle_N=\sum_{n=1}^{N-1}g(n)k(N-n)$，$M_2=\langle b,b\rangle_N$，$M_1=\langle f,b\rangle_N$，$r_I=\langle f,f\rangle_N$。于是
$$
 \mathcal A_N(h)=\langle |h|,|h|\rangle_N
 = M_2/16+M_1/4+r_I/4.
$$
只有 $r_I\le r_{\mathbb P}(N)$ 可直接用于全窗。单在 $\rho_d$ 上限制 $(d,N)=1$ 而漏掉 $I$ 中的互素条件，$Q=100$ 时 $N=20000,30030$ 的 $M_2$ 分别变为原来的约 $2.435,5.398$ 倍。

以 $K_0=\mathfrak S(N)N/L^2$ 记通常的有序素对主项尺度。原来的 $2$ 倍上界**另须证明** $M_2/16+M_1/4\le(2+o(1))K_0$，例如在上述支撑上分别给出 $(16+o(1))K_0$ 与 $(4+o(1))K_0$ 的上界。式 (S) 不能给出该联合结论。分组模数 $[d,e]$ 的重数上界 $\tau_3$ 与 $\sum_{k\le X}\tau_3(k)^2/k\ll\log^9(2X)$ 只说明需要预留额外对数余量。若调用 Bombieri–Vinogradov，应在给定误差参数 $A$ 后按定理取足够大的 $B=B(A)$，并核对支撑及坏模。撤回最小 $B=10$ 和无条件 $2$ 倍的说法。参见 [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)。

### E2 的单变量平方误差

本节 **$R=1$**，写 $\beta_Q=\beta_{Q,1}$，$\lambda(n)=(-1)^{\Omega(n)}$，
$$
 b_-(n)=\frac{1-\lambda(n)}2\beta_Q(n),\qquad
 w(n)=\min(1,b_-(n)).
$$
仅在素数 $p>Q$ 有 $w(p)=1$ 的保证。$p\le Q$ 时 $w(p)=(1+\rho_p)^2<1$。例如 $Q=p=2$ 时为零，$Q=48,p=2$ 时为 $36756174961/11179767955456$。可把这些小素数上的 $w$ 改回 1，或按下面的证明另计损失。

**命题。** 对充分大整数 $N$，令 $L=\log N$，$\ell=\log L$，$D=\ell^{5/3}(\log\ell)^{1/3}$。固定足够大的绝对常数 $C$，取 $Q=\lfloor\sqrt N\exp(-CD)\rfloor$。在 $1\le n\le N$ 上有
$$
 \sum_{n\le N}|w(n)-\mathbf1_{\mathbb P}(n)|^2 \ll_C ND/L^2.
 \tag{E2}
$$
同一上界适用于补回小素数后的权。这里无需 RH。

**证明。** 取 [D. Suryanarayana，Pacific J. Math. 72 (1977)，第 549 页引理 2.1，式 (2.1)–(2.2)](https://msp.org/pjm/1977/72-2/pjm-v72-n2-p23-s.pdf#page=4) 引用的 Walfisz 界（原书第 191 页 Satz 3）。该式用 Vinogradov–Korobov 型零点估计，对实 $x\ge3$ 和某个绝对常数 $c>0$ 给出
$$
 M(x)=\sum_{m\le x}\mu(m)\ll x\exp(-c F(x)),\qquad
 F(x)=\frac{(\log x)^{3/5}}{(\log\log x)^{1/5}}.
$$
这是全整数区间上的无扭估计，不涉及增长模数的级数。另可对照 [Lee–Leong，arXiv:2208.06141v5，第 2–3 页定理 1.1 式 (11)](https://arxiv.org/pdf/2208.06141v5#page=3)，其显式版从 $x\ge\exp(e^{10.01})$ 开始，带 $\log x$ 前因子。下文只用上述期刊引理。由 $\lambda(n)=\sum_{a^2\mid n}\mu(n/a^2)$，在 $a\le x^{1/4}$ 时 $F(x/a^2)\ge 2^{-3/5} F(x)$。余下 $a$ 用 $\sum_{a>x^{1/4}}x/a^2\ll x^{3/4}$，所以
$$
 \left|\sum_{m\le x}\lambda(m)\right|
 =\left|\sum_{a\le\sqrt x} M(x/a^2)\right|\ll x\exp(-c' F(x))
$$
对某个 $c'>0$ 成立。对 $d,e\le Q$ 置 $k=[d,e]$。由于 $N/k\ge\exp(2CD)$，且 $F$ 最终递增，
$$
 F(N/k)\ge \frac{(2CD)^{3/5}}{(\log(2CD))^{1/5}}
 \sim (2C)^{3/5}(3/5)^{1/5}\ell.
$$
先取 $C$ 令右端渐近系数乘 $c'$ 严格大于 $7$，再取足够大的 $N$。利用完全乘性与 $|\rho_d|\le1$，
$$
 \begin{aligned}
 \left|\sum_{n\le N}\lambda(n)\beta_Q(n)\right|
 &=\left|\sum_{d,e\le Q}\rho_d\rho_e\lambda(k)\sum_{m\le N/k}\lambda(m)\right|\\
 &\ll NL^{-7}\sum_{d,e\le Q}\frac1{[d,e]}\ll NL^{-4}.
 \end{aligned}
$$
最后一步写 $d=ga,e=gb,(a,b)=1$，以 $\sum_{g,a,b\le Q}1/(gab)$ 控制。

不带 $\lambda$ 的和由 (S) 及取整得 $N/G_1+O(Q^2)$。按根基 $r=\operatorname{rad}(n)$ 分组，$\sum_{\operatorname{rad}(n)=r}1/n=1/\varphi(r)$，故 $G_1\ge\sum_{n\le Q}1/n\ge\log Q$。在 $n\le Q$ 的素数上单独计费，在合数上用 $w^2\le b_-$，由 [Rosser–Schoenfeld 1962，第 69 页推论 1 式 (3.5)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) 对 $N\ge17$ 的下界 $\pi(N)>N/L$ 得
$$
 \begin{aligned}
 \sum_{n\le N}|w(n)-\mathbf1_{\mathbb P}(n)|^2
 &\le\sum_{n\le N}b_-(n)-\pi(N)+2\pi(Q)\\
 &\le\frac{N}{2\log Q}-\frac NL+O(N/L^4+Q^2+\pi(Q))
 \ll_C ND/L^2 .
 \end{aligned}
$$
这里 $\log Q=L/2-CD+O(1)$，$D/\ell\to\infty$ 而 $D=o(L)$。补回小素数只会减少损失。证毕。

同一证明在原来较小的 $Q=\lfloor\sqrt N\exp(-C\ell^2/\log\ell)\rfloor$ 下给出原误差 $O_C(N\ell^2/(L^2\log\ell))$，因为 $D=o(\ell^2/\log\ell)$。两种结论用的筛长不同。平方误差相对 $N/L^2$ 仍多一个增长因子，不能由此得到反射素对下界。

### 原 Log-Gaussian 计算的适用范围

保留原来的变换核作对照，不把它当作 (E2) 的证明输入。取 $\eta=L^{-2}$、$\delta=1/L$、$\Delta=1/(10L^{5/2})$、
$$
 \Phi(x)=(1+N^{-10})\int_{\log(\eta/2)}^{\log(1+\eta)}
 \frac{\exp(-(\log x-y)^2/(2\Delta^2))}{\sqrt{2\pi}\Delta}\,dy .
$$
在 $[\eta,1]$ 上，两端距离至少 $5\sqrt L$ 个标准差，故两尾总量至多 $2e^{-25L/2}$，足够由 $N^{-10}$ 补偿。总变差不超过 $2(1+N^{-10})$。若只用此区间控制截断权，$n<\eta N$ 的平方损失另付 $O(\eta N)$。变换为
$$
 \widehat\Phi(s)=(1+N^{-10})\frac{(1+\eta)^s-(\eta/2)^s}{s}\exp(\Delta^2s^2/2).
$$
在 $s=1/2+\delta+it$ 上，$|t|\ge1$ 的绝对值至多 $4|t|^{-1}\exp(-t^2/(200L^5))$。$|t|=L^3$ 时指数为 $-L/200$。原紧支窗的固定次数分部积分不足以处理原估计在 $t=L^4$ 处的损失。

从 $\Re s>1$ 展开 $\sum\lambda(n)\beta_Q(n)n^{-s}$，得到 $\zeta(2s)P_Q(s)/\zeta(s)$，其中
$$
 P_Q(s)=\sum_{d,e\le Q}\rho_d\rho_e\,\lambda([d,e]) [d,e]^{-s}.
$$
按最大公因子分组，在 $\Re s\ge1/2$ 上用 $\sum_{a\le Q/g}a^{-1/2}\le2\sqrt{Q/g}$，得 $|P_Q(s)|\le4\zeta(3/2)Q$。移至上述直线时须计入 $|\zeta(2s)|\le\zeta(1+2/L)\ll L$，不能取 $\delta=0$。若走 RH 路线，[仓内的零点输入](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md) 并不直接给出移动直线上的 $1/\zeta$ 统一估计。这里不凭有限积分样本断言全高尾界。

### E3 的精确半程塔

设 $n\ge2$ 无平方因子，$k\ge0$ 为整数，$\mu(n)=(-1)^k$，$\omega(n)>k$。互补除数配对给
$$
 2H_k(n)=2\sum_{\substack{d\mid n\\d\le\sqrt n}}\mu(d)(\log(\sqrt n/d))^k
 =\sum_{d\mid n}\mu(d)(\log(\sqrt n/d))^k=0.
$$
末项对每个素因子各作一次差分，差分次数大于多项式次数。$k=1$ 消掉无平方因子的 $P_3,P_5,\ldots$，$k=2$ 消掉 $P_4,P_6,\ldots$。这不处理重复素因子或相反奇偶层。独立证书对 $H_4(30030)$ 的 126 个形式单项式逐个核零。

## 四、谱指数候选与粗糙集

### Lichtman 命题 5.2 的条件模型

[Lichtman，arXiv:2309.08522v1，第 20 页命题 5.2](https://arxiv.org/pdf/2309.08522v1#page=20) 有 Siegel–Walfisz、排除小素因子和严格指数余量等前提。参照[式 (5.7)](https://arxiv.org/pdf/2309.08522v1#page=17)、[第 21–22 页](https://arxiv.org/pdf/2309.08522v1#page=21) 及[第 48–49 页](https://arxiv.org/pdf/2309.08522v1#page=48)，引理 5.1 的 $S=Q_2'$ 给 $Z\asymp S^2$，定理 1.8 取 $(R,S)=(Z,1)$，定理 10.2 的谱尺度 $Q=RS$。若 $Q_2$ 的指数为 $B$，因 $Q_2''\le x^{1/\log\log x}$，忽略倍段常数只能用 $Q_{\rm Kuz}\asymp(Q_2')^2=x^{2B-o(1)}$，不能逐盒假定 $\ge x^{2B}$。

原模型与 DI82 定理 12 对照的指数元组为 $(u+C,u+C,u-A+B,0,2B)$。在原参数 $(u,A,B,C)=(1/3,1/3,25/128,53/768)$ 有 $A+B+C=153/256$。替入 SV-76 的 S1、Maass 近似函数方程及 Hecke 平方是另一个**待证的谱估计**。形式上设 $A=u$，令 $2u+4B+2C=105/64$ 与 $2u+B+2C=1$ 两条边界相交，给 $B^*=41/192$ 及 $(1+B^*)/2=233/384$。$2B^*=41/96>9/32$ 的严格余量可以容纳上述 $o(1)$ 指数损失。未证明替换后的全部谱层，此数不计入已发表的分布水平。

旧参数 $\rho=105/512$ 有 $(1+\rho)/2-3\rho=-13/1024$。对 [IP-37](../../obstructions/20261225-lXiaoSel1-基线5702ae6六十四项实测勘误与回归验证.md) 所列同口径平坦包络，取 $z=3/50$，由 $\log(53/47)>2\sum_{j=0}^9 z^{2j+1}/(2j+1)$，两组 $4\log(53/47)/\vartheta$ 分别大于 $0.80410310,0.79202429$。据此撤回原六标记模拟值和由此推断的改进。

### F1 的素因子计数

若 $N^{1/3}<p<q$ 是素数，$pq<N$ 且 $2^{pq-1}\equiv1\bmod pq$，则 $2$ 模 $p$ 的阶同时整除 $p-1$ 和 $pq-1$，从而也整除 $q-1$。对 $q$ 同理。令 $g=(p-1,q-1)$，则 $pq\mid 2^g-1$。固定 $g\le Y$，大于 $N^{1/3}$ 的可能素因子个数至多 $3g\log2/\log N$，配对累加为 $O(Y^3/\log^2 N)$。若 $g>Y$，写 $p=1+gi,q=1+gj$，则 $ij<N/g^2$。对 $g$ 求和得 $O(N\log N/Y)$。另计 $p=q$ 至多 $\sqrt N$ 个。令 $Y=N^{1/4}(\log N)^{3/4}$，总上界为 $O(N^{3/4}(\log N)^{1/4})$。该估计剔除一类合数，没有给出真素源上的正下界。

## 五、复算范围

从仓库根目录运行，两个入口均只用标准库。

~~~sh
python -I -B -X utf8 studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py
python -I -B -X utf8 certificates/finite/b22/check.py
~~~

1. D1 在 1044 个有序网格点取八项的最大值，226 点的全纯项严格小于 $-3t$。密度测试取 $N=12,30,60,210,420$ 及 $2\le q\le49$。平方素数阶乘取长度 9、25、50、100 四组。$i,j\le60$ 的 Hecke 计数中 $c_4^{(2)}$ 从仅取最大公因子时的 30 改为 60。没有用这些算例认证五对角 Gram 逆或一般 Fourier 解耦。
2. SR 同余相位共 7644 组，其中 3325 组 $(u_1,u_2)>1$。HB 检验 $1\le a<1600,z=40$ 并补短项。另验 1009 的无子积例、剥离出界与两块有理面积。
3. E1 验支撑和点态、反射恒等式。E2 在 $Q=48$ 验式 (S)、带 $\lambda([d,e])$ 的多项式和小素数反例。在 $\Re s=1/2$ 的四个采样频率上，正确权的有符号最大模长除以 $Q$ 约为 $0.25052040$。旧结果混有重复除以 $\varphi(d)$ 和漏符号两项错误。另验 $N=20000,Q=70$ 的有限平方损失及按原 $\Delta$ 的 Mellin 数值积分。E3 分开报告浮点残差与形式多项式的精确消去。
4. 互反式检验 150 组，另验谱模型边界交点、旧参数矛盾和粗糙集 $N=10^5$ 下的 22 对 Fermat 样本。有限测试不认证渐近常数。

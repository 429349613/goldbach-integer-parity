# Goal 第 1 轮（N1/N2）：Guo 对数 Chowla、Li–Liu $(1+1.9)$、素数阶乘 2-进特征墙与带号超图塌缩

## 待检验的推理

1. **N1（2026 前沿预印本拆解）**：从 Guo `arXiv:2608.23500v1`（一致多对数移位对数 Chowla）与 Li–Liu `arXiv:2606.05224v1`（定理 $(1+1.9)$ 与 $\mathrm{WEH}$ 下 $(1+1.4)$）中寻找可用于单固定偶数 $N$ 反射或突破平衡半素数 `II_roughP2` 的新工具；
2. **N2a（针对 M1 真空孤岛缝隙）**：用精确 $\mathbb{F}_2$ 线性方程组与多素数 Euclid/Bézout 递推检验素数阶乘 $N=P_y$ 上完全积性＋反射反号能否绕开缺失 $r=2$ 的真空孤岛 $J_y$；
3. **N2b（针对 M2b 无号超图缝隙）**：在粗糙分解超图 $H_N(N^{1/5})$ 上引入边阶奇偶号 $\sigma(e)=(-1)^{|e|}=-\lambda(N-p)$ 与三次单位根复相位 $\omega^{k-1}$，检验带号邻接/Hodge 拉普拉斯与带号/复相位张量 Z-特征值能否同时压破 $\nu_{\mathrm{rough}}$ 与 `rnd`。

## 为什么不通

### 1. N1：Guo `2608.23500v1` 与 Li–Liu `2606.05224v1`（文献全读＋纸面严格＋数值）
- **Guo `2608.23500v1`**：原文真实结论仅覆盖多对数移位 $1\le h\le(\log x)^\kappa$（$\kappa<1/700$），无移位例外集；依赖 Pilatte 非回溯高迹＋MRT 2015 短指数和。换为固定偶数反射 $N-n$（及素数/粗糙支撑）在 5 处硬断裂：伸缩 $m=dn$ 把 $N\mapsto dN$；平移窗 $hM\le N$ 与 $h^{1/5}$ 在 $h=N$ 爆炸；模 $h$ 块要求 $h<H_0$ 且 $L_r=N/h=O(1)$；反射图退化为度 1 对合零谱隙；素数与 $g_{N^{1/3}}$ 毁完全积性。对数反射和 $L_{\log,p}$ 未过闸门 R（`rnd` 40-seed 均值差 $<0.3\sigma$），粗糙版 $L_{\log,r3}$ 塌缩回 `(d)/(e)/(f)`。
- **Li–Liu `2606.05224v1`**：§3 全为 1979–2004 经典 Type I / 良分解输入，无新解析工具；无条件由 $c_{\mathrm{Chen}}-8\ln\frac{1}{a-1}>0$ 锁死 $a_{\mathrm{crit}}=1.89995$（Wu $0.899\to 1.89371$）；即使在完整 EH（$\theta=1$）下切换因子 $4/\theta=4$ 仍留 Selberg 因子 2，$N^{1/3}$-粗糙层在 $a=1.5$ 精确撞墙 $4\ln 2-4\ln 2=0$，理想 Prop 4.1 在 $\alpha^*=0.2120$ 止步 $a_{\mathrm{crit}}=1.37388$，永不到 $1.0$；$\nu_{\mathrm{rough}}$ 对 $G_4\dots G_{12}, H_4\dots H_{17}$ 严格零扰动，$G_3$ 精确 $2.000\times$ 满足上界；线性目标 $D_{1,a}(\mathrm{rnd})\equiv D_{1,a}(\mathrm{true})$（附带查出 v1 式 (7.38) $H_{10}$ 积分限抄错笔误）。

### 2. N2a：全素数阶乘与 $v_2(N)\in\{1,2\}$ 的无条件 2-进特征全局不可能定理（纸面严格＋精确 $\mathbb{F}_2$ 消元）
- 对一切 $N\equiv 2\pmod 4$（涵盖全部素数阶乘 $N=P_y,\;y\ge 2$），$\chi_4(N-n)=+\chi_4(n)$；当 $q\mid N$（$q\equiv 3\pmod 4$，如 $3\mid P_y$）时，实 Dirichlet 特征 $h=\chi_4(\cdot/q)$ 满足 100% 全整数完全积性、100% 反射反号、$|\sum_{U(N)}h|\ll\tau(N)$（满足支柱 (i)），却对**所有** $d\in U(N)$ 精确有 $\Lambda_d(n)=(-1)^{\lfloor dn/N\rfloor}$、$|\mathcal{E}_d|/\varphi(N)=\frac{d-1}{2d}+o(1)\in[\frac{1}{3},\frac{1}{2}]$（对 $N\equiv 4\pmod 8$，$\chi_8$ 自身即给同款反例）。
- 叠加真空孤岛 $J_y$ 内 $G_{J_y}(N)\asymp N/\log^2 N$ 个不交哥猜核向量 $e_p+e_q\in\ker(A_N)$（及 $8\mid N$ 的复值 $2^{v+1}$-导子特征反例、物理上限 $y\le\log N$），任何仅靠完全积性＋反射反号的机制（含多素数 Bézout/连分数/联合轨道）无条件不可能推出伸缩刚性。

### 3. N2b：带号超图 Hodge/邻接谱与复相位张量四重塌缩（纸面严格＋8 模型数值）
- `shared_2edge_faces=0`（非单纯复形），$\mathrm{Tr}_{\pm}=\#E^{(2)}-\sum_{k\ge 2}u(p)\lambda(N-p)$（G6 `(d)` + G5 `(e)`/O14）。
- 带号 2-截面邻接 $A_{\pm}$ 因单条 $-w$ 权 3-超边自带正本征值 $+w$，全实球面 $\max_S\Phi_{\pm}$ 因 3-超边奇次翻号 $x_p\mapsto -x_p$，复相位模长 $|\Phi_{\omega}|$ 因 $|\omega|=1$ 抹平相位，三者均被 $\nu_{\mathrm{rough}}$ 与 `nu_rough_bal` **零 2-边全面反超 `true`**。
- 非负球面 $\max_{S_+}\Phi_{\pm}$、$\operatorname{Re}\Phi_{\omega}$ 与 $\tilde{A}_{\pm,\max}=1.000$ 均退化为单条哥猜 2-边（支集质量 89.5%–100%，G6 `(d)`）；切换诚实线性 2-边权 $\frac{1}{2}(u(p)+u(q))$ 后 `rnd` 与 `true` 逐边精确恒等（误差 $1.1\times 10^{-16}$，闸门 R 100% 击穿）。

## 什么条件会改变判断

出现绕开完全积性伸缩 $N\mapsto dN$ 偏移的单 $N$ 非回溯高迹工具，或在超图上构造不偷渡 2-边乘积、不退化为 G5/G6 且压破 $\nu_{\mathrm{rough}}$ 与 `rnd` 的带号高阶机制

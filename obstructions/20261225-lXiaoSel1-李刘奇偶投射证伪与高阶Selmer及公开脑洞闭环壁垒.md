# 李刘反射投影、外稿接口版本与高阶 Selmer 等有限检验（IP-38）

2026-12-25 · 作者：`lXiaoSel1` · 关联总账：`IP-38` · 复算脚本：[check_liliu_selmer_and_idea_closures.py](../tools/spectral/check_liliu_selmer_and_idea_closures.py)

> **2026-12-26 复核。** 固定偶数的整数 $1+1$ 仍为 OPEN。本卡把外稿定理的逻辑关系、特定旧版接口、代数反测与有限模型分列。没有复编外仓 Lean。脚本只复算所列样本。

---

## 一、李嘉旻与刘建亚的反射投影

对照[山东大学发布页](https://mrc.sdu.edu.cn/english/info/1018/1544.htm)与[原文](https://mrc.sdu.edu.cn/__local/8/3B/CE/92471062DAEC380907F376E5E53_8D394CB9_8075A.pdf)的第 1.2 节和定理 2.1、2.2、3.3、4.1、5.1、5.2、6.1。前作见[李刘条件证明文献卡](../references/20261212-429349613-李嘉旻与刘建亚的二元哥德巴赫条件证明.md)。后面的替身检验用于区分观测量所含信息，不构成对原文条件定理的反例。

1. **逻辑关系。** 在原文所列前提下，2.1、2.2、3.3、4.1、5.1、6.1 是等价关系，5.2 给出由 (5.6) 至 (5.7) 的充分条件。对一般序列取 $E_n=\mu_n(\log n)^{-1/8}$，则相对最大误差趋零，而相应归一化四次和的量级为 $N/(\log N)^{1/2}$。这只否定一般序列上的逆推，不能判定真实素数计数误差的逆命题。定理 2.1 的非对角零点对和仍需算术输入。
2. **投影与对照。** 反射 $J:a\mapsto N-a$ 的 $\Pi_\pm=(1\pm J)/2$ 按 $\chi(-1)$ 分解。乘性奇偶 $\lambda(n)=(-1)^{\Omega(n)}$ 是另一种观测。两者的区别本身不意味着作者混同二者。
   - 按 $P_\pm=2\varphi(N)^{-1}\sum_{\chi(-1)=\pm1}|P_\chi|^2$ 归一，正交给 $(P_+-P_-)/2=G_\varphi$。在 $4096$ 的**纯素数对**上，`w_-` 和 `w_evil` 消掉配对，`w_+` 加倍（[IP-28](20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md)）。二元对权一般没有对应的一元特征变换。
   - `N=4096` 的 15 起点布尔样本无目标和。剔除主特征后，真源、翻转、布尔的最大模长约为 $2.5389731,2.5359899,2.2415276$。真源与布尔对角分别为 $.7176482201,.7171666770$，仅接近。这能反测只用最大值的比较，保留相位的判据须另查（[IP-29](20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)）。
   - **合法 $N=128$ Blaschke 同谱双生（[IP-33](20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md) `Lock η_2`）**：$F'=\{51,53,59,73,75,81\}$ 与 $G'=\{51,57,59,73,79,81\}\subset(N/3,2N/3)$ 满足逐点 $|\widehat Z_{F'}|\equiv|\widehat Z_{G'}|$（误差 `< 2e-13`）与相同孪生差 $T_--T_+=4$，但在精确模 $128$ 哥德巴赫上给出 $P_+(F')=8>P_-(F')=4$ 而 $P_+(G')=P_-(G')=6$，外科分离了仅看模长的孪生可观测量与依赖相位的哥德巴赫可观测量。
   - **奇数反测。** 中央窗在 $211,729,2401$ 上没有纯素数对。$\Lambda$ 权还包括素数幂。$211=83+2^7$ 的两个顺序都有权，$G_\varphi\approx0.000113476358939$，$P_+-P_-\approx0.000226952717879$。另两个样本完整 $G_\varphi=0$。
3. **三项公式核对。**
   - **定理 2.2 的相移。** 对奇数 $p$ 有 $\chi_4(p)=-i\,e(p/4)$。按脚本 $Z=-\sum\chi_4(p)(\log p)e(p\alpha)/\sqrt X$ 的符号，$(2X,3X]$、$X\ge1$ 时 $Z(\alpha)=iS(\alpha+1/4)$。若改取前缀 $(1,Y]$ 且 $Y\ge2$，须另加 $i(\log2)e(2\alpha)/\sqrt Y$。
   - **定理 3.3 与 4.1 的线性矩。** 程序按本原提升在 14 个实参比较线性观测 $L_X(q_m)$，保留素数幂检查。$X=11,q=22$ 时 $32=2^5\equiv-1\bmod11$ 解释不剔除相应集合时的 $-\log 2$ 项。有限比较不替代显式公式及所有端点的分析。
   - **定理 6.1 的均方。** 设 $M=2^n$，$a_p=h(p/M)$ 支撑于 $M/2<p<3M/2$。以模 $2M$ 的奇特征、除以奇特征个数取均值时，正交给
     $$
     \operatorname{Av}_{\chi(-1)=-1}\left|\sum_p a_p\chi(p)\right|^2
       =\sum_p a_p^2-\sum_{p:\ 2M-p\in\mathbb P}a_p a_{2M-p}
     $$
     （取充分大的 $n$）。首项按素数定理为 $(\int h^2+o(1))M/\log M$，第二项绝对值由上筛控制为 $O_h(M/\log^2 M)$。因此该归一化下首阶 RMS 为 $(\sqrt{\int h^2}+o(1))\sqrt{M/\log M}$。把 $2C_2\int h(u)h(2-u)\,du$ 写进二阶项还需沿这一固定稀疏族的加权二素渐近。脚本给 $-.422$ 与 $-1.320$ 两个积分模型的数值，没有推出该系数。

---

## 二、外稿 `OurGoldbachProofs/anon-manuscript` 的旧接口和有序极限

### 2.1 纸面公式的抽查

- [旧稿定理 10.1](https://github.com/OurGoldbachProofs/anon-manuscript/blob/72e7a75ef9008aa757c7e4e369fee6a5dff1bbd5/20-li-liu-operator-corollaries/paper/main.tex#L1553-L1594) 涉及假设 R 与快速 S，参照 Yilin Liu 的 [Hexagon 2611.00788v1](https://hexagonmath.org/2611.00788v1)。Buchstab 差 $\omega(4.25)-\omega(5.25)\approx+.0000640150$、$\omega(5)-\omega(6)\approx-.0000052165$ 的数值符号复现。慢速 S 另需论证，不能仅凭两项数值结束 `SP-14`。
- [定理 5.1 的矩阵](https://github.com/OurGoldbachProofs/anon-manuscript/blob/72e7a75ef9008aa757c7e4e369fee6a5dff1bbd5/20-li-liu-operator-corollaries/paper/main.tex#L916-L924) 用 $v_0=v_1$、$v_{n+1}=0$。取 $v_j=\cos((j-\tfrac12)\theta)$，$\theta=(2k+1)\pi/(2n+1)$，$0\le k<n$，给特征值 $2-2\cos\theta$。$n=16$ 时按原矩阵的残差由旧分母 $2n$ 的 $.998795456$ 降为 $1.05\cdot10^{-14}$。这只核验离散特征向量。
- 定理 3.1 的 $1+N\bmod2N$ 仅在偶数 $N$ 为单位。定理 13.1 的[数值部分](https://github.com/OurGoldbachProofs/anon-manuscript/blob/72e7a75ef9008aa757c7e4e369fee6a5dff1bbd5/20-li-liu-operator-corollaries/paper/main.tex#L1844-L1897)取 $a=.87,z=.26$，有 $2a+z=2$、扣项 $12740000/96648561$。[4096 格有理上界](../certificates/finite/rigidity/boundaries.py)给余量 $>.014018301$。Part V 定理 18.1、20.1 的外部输入另列待审。

### 2.2 无序可和的旧假设

[旧 Task05](https://github.com/OurGoldbachProofs/anon-manuscript/blob/72e7a75ef9008aa757c7e4e369fee6a5dff1bbd5/20-li-liu-operator-corollaries/community_tasks/Task05_ShortDivisorAnalyticInput.lean#L10-L35) 与 [CommunityInterfaces](https://github.com/OurGoldbachProofs/anon-manuscript/blob/4711fac5f5f71357ccb0aa7794b1e7742414deab/20-li-liu-operator-corollaries/lean/LiLiuOperatorCorollaries/CommunityInterfaces.lean#L108-L117) 对 $\mu(n)(\log n)^j/n$、$n>Y$ 使用实数族 `HasSum` 或 `Summable`。取 $j=0$，绝对值和含去掉有限项的发散素数倒数子级数，故无序可和前提无法满足，相关 `tsum` 退回 0。$X=10^5,Y=1$ 时 $j=0,1$ 的绝对部分和约为 $7.04291,40.52573$，仅供示例。[早期归约](https://github.com/OurGoldbachProofs/anon-manuscript/blob/4711fac5f5f71357ccb0aa7794b1e7742414deab/20-li-liu-operator-corollaries/lean/LiLiuOperatorCorollaries/AnalyticInputReductions.lean#L164-L197)仍从 `Summable` 出发。此问题只影响依赖该前提的实例，不涉及 Lean 内核正确性。

[2fb14b7](https://github.com/OurGoldbachProofs/anon-manuscript/commit/2fb14b738e3b6474f5688edd65f6be2bbe7f36e7) 删除旧任务，[c1cbf2c 的 AuditInput](https://github.com/OurGoldbachProofs/anon-manuscript/blob/c1cbf2c3322115191c06db888398931ee4dd7786/20-li-liu-operator-corollaries/lean/GRHClassical/AuditInput.lean#L15-L27) 已指出旧式不可和。在所核 [80d65af 的 Statements](https://github.com/OurGoldbachProofs/anon-manuscript/blob/80d65afb4f32eaec8ed993f01960fd0ca3f058f3/20-li-liu-operator-corollaries/lean/GRHClassical/Statements.lean#L22-L40) 和 [Mobius](https://github.com/OurGoldbachProofs/anon-manuscript/blob/80d65afb4f32eaec8ed993f01960fd0ca3f058f3/20-li-liu-operator-corollaries/lean/GRHClassical/Mobius.lean#L79-L87) 中，`PrimitiveGRH` 与 $0<\sigma<1/2$ 下改用自然顺序截断的 `Tendsto`。旧反证不排除这种极限。同版 [CommunityInterfaces](https://github.com/OurGoldbachProofs/anon-manuscript/blob/80d65afb4f32eaec8ed993f01960fd0ca3f058f3/20-li-liu-operator-corollaries/lean/LiLiuOperatorCorollaries/CommunityInterfaces.lean#L108-L118) 与 [MainAssembly](https://github.com/OurGoldbachProofs/anon-manuscript/blob/80d65afb4f32eaec8ed993f01960fd0ca3f058f3/20-li-liu-operator-corollaries/lean/LiLiuOperatorCorollaries/MainAssembly.lean#L137-L157) 仍有旧接口。需另核有序极限如何进入实际转移估计。

### 2.3 固定 `PeelTransfer` 实例

在[旧定义](https://github.com/OurGoldbachProofs/anon-manuscript/blob/4711fac5f5f71357ccb0aa7794b1e7742414deab/20-li-liu-operator-corollaries/lean/LiLiuOperatorCorollaries/MainAssembly.lean#L137-L165)中，`B=0` 可消掉旧 `tsum` 尾项。取 $N=10000,W=1,J=[3334,6666]\cap\mathbb Z$，主项 $\mathfrak S(N)|J|/N$。$Y=1$ 时 $C_1(m)=\log m$，差为 $23.470166585$。由两对数均大于 8 且 $\mathfrak S(10000)<8/3$，差严格大于 $(64-8/3)|J|/N=25553/1250>1/N$。$Y=21$ 时差约 $.395681$，同尺度预算为 $WY^2/N=.0441$。此反例固定了 $W,J$ 与主项，未覆盖任意参数，也未给 $N^{-1/6}$ 渐近下界。
另取 $Y=\lfloor N^{1/3}\rfloor$，$\Lambda=C_Y+U_Y$。在中央窗内素数 $p>Y$ 上 $U_Y(p)=0$，合数对上 $w_{\rm evil}=1$。以 $\Delta$ 表示加权值减真值，在对称窗下得到
   $$[U_Y, U_Y]^{(w_{\mathrm{evil}})} \;\equiv\; [U_Y, U_Y]^{(\mathrm{true})}\quad(\text{差值 } \mathbf{0.0\times 10^0}), \qquad \Delta[C_Y, C_Y] \;\equiv\; 2\Delta[C_Y, \Lambda] - \Delta[\Lambda, \Lambda],$$
六个目标的差值恒等式通过。$N=4096$ 时原始 $[U_Y,U_Y]\approx-.0420311879055$，为零的是 $\Delta[U_Y,U_Y]$。该例 $|\Delta CC|/|\Delta C\Lambda|\approx5.07$，$|\Delta U\vartheta|/|\Delta C\Lambda|\approx4.07$。

---

## 三、高阶 Selmer 的模型矩与局部样本

承接 [AL-37](../notes/algebra/20261225-429349613-全偶数Frey曲线拉格朗日未分歧2Selmer刚性与双通道障碍.md) 与 [IP-29](20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)、[IP-31 §5](20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md)。下列算术样本、有限域模型和渐近分布分别处理。

1. **四次符号。** 取 $N=4096,16384,65536$，$m\equiv3\bmod8$ 且 $m=p_1p_2$、$N-m=q_aq_b$ 均为无平方因子半素数，$p_1<p_2$，$q_a\equiv1,q_b\equiv5\bmod8$。令 $\varepsilon=1$ 当 $p_1\equiv1,3\bmod8$，否则为 $-1$。再要求 $(\varepsilon p_1/q_a)=1$。本地 `_ct_pairing` 取根 $(0,m,-(N-m))$ 和三元组 $(\varepsilon p_1,\varepsilon p_1,1)$、$(q_a,1,q_a)$。三个目标的全部 $3+25+115=143$ 个例子均与 $(\varepsilon p_i/q_a)_4$、$i=1,2$ 一致。$q_a\le1000$ 时另枚举四次幂。$N=16384$ 的另一组 $D_4$ 对照 $(5\cdot983,3\cdot3823)$ 与 $(5\cdot263,3\cdot5023)$ 在所取三元组下给 $+1,-1$。这里只复用原配对程序，其算术定义、全族四次律、全阶奇偶守恒与六条同源维数仍需证明。
2. **仿射矩。** 在指定 BKLPR 模型中，$(P_2,P_2)_{s_2=4}$ 的输入期望为 $\sum_{j=1}^{k-1}4\cdot4^j/2^j+4\cdot4^k/2^{k-1}=12\cdot2^k-8$，等于 $3S_{12}-2S_{11}$，其中 $S_{12}=4\cdot2^k,S_{11}=4$。这对每个有限 $k$ 是几何级数恒等式，程序复算 $k=1,\ldots,50$。令 $l=\log2$，模型的零真对混合 $(0,2l+3l^2/2,1-l^2/2,0)$ 保持这组矩。$1.581369,3.081369,13.694859$ 及修正 $I_3$ 后的 $.280914$ 都是给定公式的数值，尚无从该模型到实际算术族的转移证明。
3. **扭转与交替阵。** 对均匀 $m$ 阶二元交替阵 $A$，每个非零向量落在核中的概率为 $2^{1-m}$，故 $4\mathbb E|\ker A|=12-32/2^{m+2}$。若模型中 $s_2=m+2,\ s_4=2+\dim\ker A$，则 $\mathbb E[2^{s_4}]=12-32/2^{s_2}$，相应群阶期望为 $3\cdot2^{s_2}-8$。保持维数的概率为 $2^{-\binom m2}$。扭转只另测 $\ell=17,(p,q)=(251,773)$。$\tfrac23\cdot4+\tfrac13\cdot16=8$ 只是一组凸组合，不能认证全维 LP 最优 $b_4^*=0$。
4. **曲线与局部样本。** 原列 $8192$ 的 $(6843,1349),(6835,1357),(2427,5765)$ 和 $16384$ 的 $(779,15605)$ 仍为候选。缺少逐条 $L$ 值非消失、二部 BSD 和排除奇部的证据，撤回已证全群阶 $16$。脚本还检查 $S_3$ 的 $|S(1002)|=235$ 与大素因子互异、有限 Airy–Weil 变换、$S_4$ 的 $\ell=43$ 和为 6、Frey 的 $N=64,m=19,\ell=37$ 迹为 $+2$。一般分裂数、外素数下界与全部导体情形仍须单独论证。

---

## 四、双线性平均二点 Chowla 的局部计算与 Buchstab 阈值

针对 [IP-32 §2](20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 的 Ramaré–MR 常数 $C=2$ 壁垒与联合 $(p_1,p_2)$ 圆法绕道：

1. **局部权。** 在独立单位类对 $(p_1,p_2)$ 上，所查 $q\le19$ 的 $1/\sigma_q(N,m)$ 归一抵消以有理数计算为 1。无权奇素畸变截断值约 $1.150481$。这些有限式既不证明到 $Q\le X^{1/4-\varepsilon}$ 的几乎全 $N$ 定理，也不给固定 $N$ 的抵消。`w_evil` 在幂尺度的极限、联合圆法和 $C=2$ 的必要性仍需解析估计。
2. **密度与手性。** $u\omega(u)=2$ 在 $(3,4)$ 的唯一根 $u^*\approx3.56584662196777$，倒数约 $.280438309892$。这是密度公式的数值输入。$N=210,2310$ 上 $M_q$ 的有限恒等式经有理数核对。若再能证明 $M_q=S_{f,\lambda}(N)+o(N)$，则 $M_q=o(N)$ 与 $|S_{f,\lambda}|\sim N$ 不能同真。该近似与 Halász 分块例的全尺度性质未由程序证明。

---

## 五、秩一锥、Rosser–Iwaniec 参数与带号梅林核

针对 [IP-31 §4.1](20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md) 与 [IP-32 §5](20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 的秩-1 奇偶滤出锥：

1. **精确有限-$N$ 零漏奇偶锁（含布尔截断重优化）**：对任意上筛对 $(\beta_1^+,\beta_2^+)$、$u_i=\frac{1-\lambda}{2}\beta_i^+$、布尔截断 $\tilde u_i=\min(1,u_i)$ 及任意非负奇偶重优化权 $w=\psi\cdot(1-\lambda\otimes\lambda)\ge 0$，因 $u_i-\mathbf 1_{\mathbb P}$ 与 $\tilde u_i-\mathbf 1_{\mathbb P}$ 严格支撑于 $\lambda=-1$，恒有精确整数零恒等式
   $$\mathcal E_{\mathrm{cone}}(w) \;\equiv\; \mathcal E_{\mathrm{cone}}^{\mathrm{bool}}(w) \;\equiv\; \mathbf{0}, \qquad \mathrm{MML\text{-}2}^{(w_-)}(\theta_1,\theta_2)+\mathrm{MML\text{-}2}^{(w_-)}(\theta_2,\theta_1) \;\equiv\; \mathbf{0},$$
   这里前两个核误差的乘积只能支撑于两侧 $\lambda=-1$ 的点，对权在其上为零。对称 MML-2 项另由 $(1-ab)(a+b)=0$（$a,b\in\{-1,1\}$）消去。此式没有控制剩余 MML 项。
2. **Rosser–Iwaniec。** $12/23,7/12,281/480,745/1272,3/5$ 是各输入式的有理参数。$12/23$ 仅代入 $(2\theta-1)/\theta^2=23/144$。对换只取 $\theta=473/768$ 的网格，不能据此宣称 $5/8$ 以下全域最优。[Pascadi 2505.00653v2 定理 1.3(ii)](https://arxiv.org/pdf/2505.00653v2#page=2) 的 $3/5-\varepsilon$ 有固定剩余类限制，不能直接改成随 $N$ 变化的剩余类。$\beta=1$ 的符号须按该版定义换算。
3. **带号核。** 对 $G_N^{(\lambda)}(s)=\zeta(1+s)J_N(s)$，$p\nmid N$ 的 $J_N$ 因子为 $1+(p^{-s}-1)/(p(p-1))$，$p\mid N$ 时为 $1-p^{-1-s}$。前者与 1 的差在 $\Re s>-1$ 绝对可和。$J_N(0)=\varphi(N)/N$，$N=210,1001,1002$ 依次为 $8/35,720/1001,166/501$。**全积**仅在 $\Re s>0$ 绝对收敛，延拓至 $\Re s>-1$ 后在 0 有简单极点。脚本在 $s=.5$ 比较两个截断。带号转移、基准 $\mathcal T_{\log}$ 的 RH 余项和零点双极点的振幅须分列证明。

---

## 六、`SV-62` 的系数盒证书与 Card 4 样本

本节对照 [正整数采样的交替单侧误差（`SV-62`）](../notes/ideas/20261224-429349613-正整数采样的交替单侧误差与二分之一阈值.md)、[SV-62 原笔记](../notes/sieve/20261224-429349613-真素数补数的正参数读数与奇偶判据.md)、[Card 4 光滑巴尔班–韦霍筛权](../notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md)。

1. **双层盒车。** 正式参数 $\delta=1/(600\log m)$、$m\ge3$、$K_2\le m$ 给
   $$
   \operatorname{rad}(\operatorname{supp}\tilde g_m)/\delta\le\pi^2/18+.02(1+1/\log3)<.588753,
   \qquad 24000e^2+1/\log3<177339.
   $$
   激活条件为 $(600\log m)^2\log(600\log m)<m$。左右比值关于 $x=\log m$ 的对数导数为 $2/x+1/(x\log(600x))-1$，严格递减。比值起初大于 1，在 $m=1520383682,1520383683$ 的左端依次约为 $1520383682.60533,1520383682.70493$，首次激活在后者。另一个压力样本取 $m=2500,\delta=.14,K_1=12,K_2=28$，支撑比 $.771658879$，数值积分 $|H_\mu|\approx3.43\cdot10^{-13}$。这组参数不同，不能验证正式构造的全域积分余项。$D_m^*\ll(\log m)/m$、对角极限和 Cartwright 相图仍需证明。
2. **[阶梯原对偶](../certificates/finite/rigidity/staircase.py)。** 在 $F(z)=\sum_{j\ge1}b_jz^j/j!$、$0\le b_j\le C$、$D_m=m^{-1}\sum_{n=1}^me^n[(-1)^n(e^n-F(n))]_+$ 的模型下，检查 $m=2,\ldots,12$ 十一个零损失临界盒高。前两项为 $e^2/(e^2-1)$ 和 $(243e^2-32e^3)/966$，末项约 $2.565953469754524$。各区间宽度小于 $10^{-85}$。$m=13$ 时无上限非负锥的矩在 $j_0=41$ 后同号，原对偶给 $D_{13}^*\approx.0047791446240664$，差区间宽度小于 $10^{-80}$。给出的原始解最大系数约 $5.589317629433$，其最优值不能直接赋给更小的盒。$D_4^*$ 两个候选端点 $1.018657,1.052396$ 与 $(3/2)^{1/4}\approx1.106682$ 只作数值代入。
3. **Card 4。** 保留 $H_2(P_{10})\approx1768.11$、C4-3 样本等式、Buchstab 数值 $.280229240$、$Q_{\rm DIT}(4)=1/2,Q_{\rm DIT}(9)=53/105$。$\lim H_2(P_k)^{1/k}=4$、单素数尺度、完整系数传递和全序列粗糙核误差不由这些检查给出。

---

## 七、高秩计算、`Z2O-2` 与公开设想

1. **$\mathrm{GL}_3$ 与 Motohashi。** 在脚本实参上检验 CRT 共轭号 $-h\bar q_2$、Frobenius 四次矩和互反
   $$
   e(m'\overline{m_0}/u'_1)=e(-m'\overline{u'_1}/m_0)e(m'/(m_0u'_1)).
   $$
   $(3/4,7/12)$ 区分谱作用与 Kloosterman 对换。$5/4$ 是给定绝对值误差模型的指数平衡。一般高秩算子界、FKM/KMS 参数转移和全部对换下的最优性仍待证。
2. **`Z2O-2`。** $\theta_{\rm np}=1/5$ 的两条输入曲线约给 $.4251001759,.4860715820$，上式在 $\theta_{\rm np}=1/2$ 约为 $.4572116939$。$\tfrac12\rho(u^*-1)^2\approx.0066612365$。数值 $2e^\gamma\approx3.5621448$ 与 $10/(5\omega(5))\approx3.5621767$ 接近。不能从这些代入认定最优间隙，布尔集在含非本原特征的全模约束下仍需独立构造。
3. **设想对照。**
   - [模因分解色散破 7/16](../notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md)（`SP-33`）。$u=v=.4287$，两个指数 $.2134,.3579$ 相加为 $1-u$，均避开程序列明的 SingleW、HDI、W4 三种窗口。未检查全部五窗，也没有据此构造实际半素数。
   - [近平衡角区三路 Harman 分解](../notes/ideas/20261224-mars102574-max-近平衡角区三路Harman分解与反角色平衡乘积切换.md)。保留既定公式下的抽样门槛和奇偶权符号。路径切换的全域支撑、余项和无限深极值另需证明。
   - [精确有理 Farkas 对偶与 `IP-19`](../notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md)。见[自足原对偶](../certificates/finite/rigidity/ip19.py)。$W$ 取 $N=60666,N/4<m<3N/4$，$N-m$ 素数，$m$ 无平方因子且 $P^-(m)^5>N$。共 $1787$ 点，合数列 $1025$ 个，变量非负且无上限，不附加总质量等式。20 点固定参考、每个 $d=1,\dots,280$ 两行加末行 $\Omega_{\le\sqrt m}$，共 561 行。CH 取 $1_{d\mid m}(1,\lambda(m))$，OE 取奇偶重数指示。最小最大绝对残差分别为 $2/7,1/4$，原始支撑 $50,45$，对偶支撑 $9,6$。改用全点真参考，保留 CH 的 $d=1$ 与末行，或另加 $143,187,209$ 的双行，所得 3 行、9 行最优值均为 $1382/3$。各次下界都对所有合数列核验。

     $\Phi_3(m)=(3-\lambda(m)-2\Omega_{\le\sqrt m}(m))/4\le\mathbf1_{\mathbb P}(m)$ 对所有 $m\ge2$ 成立。素数取 1。合数至多一个素因子大于平方根，按重数计，偶重至少有一个小因子，奇重至少有两个。全点参考的总和为 $691$，$w_-$ 上读数为零。
   - [真素数补数同色总量下界](../notes/ideas/20261224-429349613-真素数补数的同色总量下界问题.md)。一步条件要求每个颜色 $a$ 可选 $g$ 使 $2g,3g,4g$ 都不同于 $a$。非零 $a$ 取 $g=0$，零颜色恰需元素阶至少 5。有限阿贝尔群最大元素阶即群指数。遍历阶至 32 的 55 类全部颜色，15 类失败、40 类成功。此判据只涉及一步组合问题。
   - 历史链接保留供分别核对。[Krein 显式公式共振](../notes/ideas/20261224-mars102574-max-模N塞尔伯格磨光残差的Krein显式公式共振.md)、[UAHTG](../notes/ideas/20261225-429349613-幂幺算术和乐与Todd曲率几何统一函子.md)、[双阿廷](../notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md)、[双粗层非对称可变乘数](../notes/ideas/20261224-mars102574-max-双粗层非对称可变乘数凸对偶与布赫斯塔布相变.md)、[空标记组双倍盒](../notes/ideas/20261225-mars102574-max-空标记组双倍盒相变反转与粗糙半素数污染界.md)。前述样本无法一次决定所有历史路线。

---

## 八、离线复算与后续输入

在仓库根目录执行

```sh
python -I -B -X utf8 tools/spectral/check_liliu_selmer_and_idea_closures.py
python -I -B -X utf8 certificates/finite/rigidity/check.py
```

主脚本依次输出七组样本及数值比较。30 秒预算按进程 CPU 时间计，另报墙钟耗时。[有限证书说明](../certificates/finite/rigidity/README.md)列出独立原对偶、整数闭盘检验、积分余量和定义域反测。对真实双素相关、算术分布与普遍筛界的后续主张，仍须给出对应的算术输入和统一误差。

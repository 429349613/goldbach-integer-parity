# 整数二元哥德巴赫前沿作战图

更新时间：2026-12-30。当前主线账本为 408 条，覆盖 `SV-1` 至 `SV-123` 与 `IP-1` 至 `IP-51`。逐偶数整数二元哥德巴赫仍未证明，固定偶数的
\[
w_- = 1-\lambda\ast\lambda,\qquad
w_{\mathrm{evil}}(m,n)=(1+\mathbf 1_{\mathbb P}(m)\lambda(n))(1+\lambda(m)\mathbf 1_{\mathbb P}(n))
\]
奇偶壁垒仍未打破。书面推导、条件结论、有限证书和 Lean 形式化只在各自声明的范围内有效。

## 协作主线分级（零迁移纪律）

截至 `IP-51`，408 条记录已充分绘出筛法常数、区间裁切、静态单特征谱、小素因子标记引擎与线性 Hecke 移位的边界。后续协作实行**三级分流与零 `SV` 容忍**：

| 轨道 | 范围与任务 | 准入与验收红线 |
|---|---|---|
| **唯一核心主攻（L3 破奇偶机制）** | 同一固定偶数 \(N\) 上同时保留真实乘法约束（\(\mathbf 1*\Lambda=\log,\ f^2=f\)）、固定反射与奇偶方向的非循环算术机制 | 必先过[零迁移四问](.agents/skills/integer-goldbach-parity/SKILL.md#选题与停止条件)：① 点名新增真算术性质；② 在 \(N=2q\)（全非主特征导子 \(q=N/2\)）与 \(P_r\#\) 非空真；③ 同 \(N\) 困难零搬运（禁 \(B=G-W-T\) 假推进）；④ 排除**新增约束下动态重优化后的零双素数对手**（含 \(w_-, w_{\mathrm{evil}}, A_{\mathrm{del}}\)）。**默认允许连续多轮零新 `SV` 编号。** |
| **受控对照与机制验伤台** | 下文 `SV-122`（\(R_\mu>-1\) / `(1115)`）、`SV-101`/`SV-105`（顶导子相位与进位）、`SV-123`（`L1` 粗糙核商算子）与 `SV-90`（整行二阶矩） | 仅用于检验全新无标记机制或定位首个断口；**严禁把纯 L1/L2 或未破 \(w_{\mathrm{evil}}\) 的推进写成 L3 进展**。 |
| **冻结 / 降级标尺（暂停日常投入）** | 常规陈氏常数磨削、\(S_{2,2}\)/SP-33 面积微调、未增新算术约束的范围/导子裁切、以及未过四问的 `open` 脑洞批量消费 | 保留既有证书作校准标尺；不再为微幅常数或等价换壳单开 `SV` 专题。仅永久封锁整类误区或校准旧壁垒的新反例才轻量立 `IP` 卡。 |

## 既有核心归约与受控靶点

### 主靶 1：粗补数仿射联合归约与 V9

公开仓 `OurGoldbachProofs/goldbach-rough-surplus` 在提交 `1b92fb7c811d1141ecef1132cb299a707424bf77` 冻结了 `L-goldbach-surplus-affine-joint` 的归约。令
\[
M=\mathfrak S(N)N/\log^2N,
\quad R_{\delta,\varepsilon}=M^{-1}\sum_{a,b,t,(uv,N)=1}
\mu(u)\mu(v)c_1(v)w(u)w(v).
\]
方程 (1113) 给出归一化的双长加权和，(1114) 写成
\[
D/M=1-b_c+R_{\delta,\varepsilon}-[P,B_{>c}]
 +O_\delta(\varepsilon^{.01})+o_{\delta,\varepsilon}(1).
\]
真正的解析缺口是 (1115)
\[
\limsup_{\delta\downarrow0}\limsup_{\varepsilon\downarrow0}
\liminf_{N\to\infty,\,N\ {\mathrm{even}}}R_{\delta,\varepsilon}\ge -0.2311067.
\]
`rough-surplus` 的 `statements/index.json` 有 37 项，其中 `joint`、`untwisted`、`twisted` 是唯一三项未解核心。社区仓 `CGandGameEngineLearner/goldbach-proofs@4a9ca2285ad9b1681081f4e91dcf9d821c609998` 当前有 34 个 `SurplusAffine*.lean` 顶层模块。树核查和 `notes/verify_joined_affine.py`、`verify_dense_angular.py` 的有限复算均通过，有限检查没有证明 (1115) 或整数 1+1。可复用的解析组件按 `LEAN-INDEX.md` 分为 marks/rows/thin-rows/split/trim，marked-log/hinge/real，tail/move，prime-BV/product-BV，unit/totient/marked-mean/zero-mode，phase/discrepancy，identity/transfer/endpoint，以及 optional 的 product、twist、signed-split、rectangle、untwisted、twisted 分支。

本地 Wave 28 双敌对反审已对该归约完成解剖（[SV-122](studies/20261227-429349613-粗补数仿射联合归约解剖与无标记简化及GL1顶导子坍缩/README.md)、[IP-49](obstructions/20261227-429349613-粗补数联合归约障碍与双敌对反审四项证伪壁垒.md)）：① 无标记特化 $c_1\equiv 1$ 已无条件给出 $[P,P]=1+R_{\mu,\varepsilon}+O(\varepsilon^{0.01})+o_\varepsilon(1)$（仅证 $R_\mu>-1$ 即得 `1+1`）；② `OPTIONAL (O4)` 引入 $w_+$ 壁垒，`(O6)` 矩形 $T(0.4N,0.4N)$ 以 $-\Theta(L^2)$ 爆炸；③ `SV-93`/`SV-96` 大-$(a,b)$ 色散仅覆盖 `0.0184%`–`0.0307%` 二次权且对 $w_-$ 为 `0%`，无符号 $S_{a,b}$ 中心化同理；④ 形式化 $\mathrm{GL}(1)$-GRH 下经二次 $\mathcal{A}$-标记分解将 `100%` 缺口压至顶导子 $q_\chi > N\exp(-C\log N/\log\log N)$，但普遍奇偶盲地板 $\|E_0\|_2^2/M\ge 1$ 与 `ZL-35`/`IP-29`/`IP-41`/`IP-46` 共同封死 $L^2$、`1/L` 负二阶矩、Ratios、GUE 与 $N=2^k$ 偶奇对称路径。本地 V9 线承接 `SV-99`，相关社区避坑要点见[技术备忘](studies/20261227-429349613-粗补数仿射联合归约解剖与无标记简化及GL1顶导子坍缩/20261227-429349613-致粗补数社区技术备忘.md)。

### 主靶 2：顶导子暗物质与进位结构

`SV-101` 保留 `GL(1)` GRH 下 \(\theta_{\mathrm{DM}}=1\) 的形式化桥。需要处理
\[
N^{1-\delta}<q_\chi\le N
\]
中的集体相位相干，使单侧 \(\lambda\)-锥的桥头堡能够传回单个固定偶数。`IP-41` 的 `(q,2q)` 双生说明只用相同本原 L-函数、函数方程、根数和 GRH 零点无法区分两个中心。`SV-105` 与 `IP-42` 的进位研究把
\[
\mathbb F_2[T]\longrightarrow W_2(\mathbb F_2)\longrightarrow\mathbb Z
\]
的 \(t^*=1\) 进位悬崖列为结构靶点。需要同时保留高导子相位和进位深度，不能把函数域的有限判别直接外推到整数真素数支撑。

### 阶梯桥头堡（L1）：固定偶数粗糙核商算子与 Schatten-$2k$ 有限围长迹约化（`SV-123`）

Wave 29–31 经零共享代码 12-陷阱双独立敌对反审（[SV-123](studies/20261227-429349613-固定偶数粗糙核商算子与Schatten迹约化及非阿贝尔半格与椭圆局部符号/README.md)、[IP-50](obstructions/20261227-429349613-第29至31轮第二圈跨范式禁行定理与六类永久壁垒.md)）把固定偶数二元 Liouville（`L1`）压缩为严格盲神谕的奇加数粗糙核商算子 $M_{\mathrm{core}}$：有序奇对口径下对一切粗糙位自旋对手（含 `WorstRoughPsi`、$w_-$、$A_{\mathrm{del}}$、`lambda_ghost`）均满足 $T_{\mathrm{L1}}^{\mathrm{odd}}(f;N_0)\ge -1+(1-(\mathrm{Tr}(M_{\mathrm{core}}^{2k}))^{1/(2k)})|E_{\mathrm{core}}^{\mathrm{odd}}|/(N_0/2)$，奇对照严格为空。当前唯一最锐利开放靶点为条件/渐近 $k=1$（$\beta_2<1/2$）光滑二元 Liouville 平均抵消 $\sum_{r_1,r_2\in V} A_{r_1,r_2}^2/(d(r_1)d(r_2))\le 1-\delta_0$（须绕开 `IP-50 §五` 圆法对角损、单素数 $P\le z<P^-(r_2)$ 矛盾与多素数固定 $N_0$ 耦合）。同步入账吸收零非阿贝尔 Hecke 半格（限 $r\nmid M$ 或 $U_r$-新形式与整环，池盲于 $N^{1/4}$、下理想索引 $S_{\mathcal{Q}_y}$）、Frey 384 类 2-adic 完备表与素数对 $\mathrm{rk}(\mathrm{CT}_{\hat\phi_1})=0$ 的 6 行无条件证明、收敛 Lanczos 2-桥（`-0.7618 -> -0.5689`）、$N=128$ 闭核对账（8-素数极小闭常返类 vs 23-素数吸引盆）及 FTC 一般整数素数幂修正。

## 已成熟标尺

陈氏筛、\(S_{2,2}\) 面积、Harman 相变、W25-5 B6 常数和 GRH 变分带宽已经形成可复用的工具库。`SV-92` 至 `SV-98`、`SV-104` 至 `SV-109` 记录了面积、常数、零点、凸对偶、Delsarte、SDP、Wasserstein 与进位的有限证书。它们的稳定作用是校准参数、定位硬墙和提供反例。它们没有把有限模型升级成逐偶数结论，也没有消除 \(w_-\)。

## 当前障碍和边界

[固定中心的等幂替换](notes/sieve/20261230-mars102574-max-固定偶数上真素数簇的等幂替换与联合反射零解.md)在两倍素数等实际中心上固定真表和目标，在对数宽窗内同时保留固定阶联合矩、短除数、碰撞矩和一单位前缀误差，多批可独立清除自表示和混合表示。四个实测中心的部分解还保留两个符号，未外推到全段。[穷举](certificates/finite/ml27_coverage/exchanges.py)

[中央素数簇与粗合数反射](notes/sieve/20261230-mars102574-max-同一中央素数簇的粗合数反射和三种局部表示数.md)在三种相距有界的偶数上保持同一批绝对素数位置及粗数坐标，局部有序数分别为 0、1、2，含两倍素数。有限反测另保留逐位置的两个符号，只在隐藏中心时比较。[43 个实际中心](certificates/finite/ml27_coverage/sidon.py)

[同一批大素数的等差中心](notes/sieve/20261230-mars102574-max-同一批真素数在等差中心上的全部乘法模式.md)在固定偶余类内，同时实现任意有限的平方自由素因子数矩阵块。取一次或三次时，两种符号和两份奇偶权相同，小窗内的真双素数模式仍全可实现。不同中心可切换，未排除固定中心零解。[三个大端和九个中心](certificates/finite/ml27_coverage/switch.py)

[同一素数簇的后缀平移](notes/sieve/20261230-mars102574-max-同一素数簇的平移与恰好任意枚小素数反射.md)在任意固定偶余类中，无条件找到成组中心，真素数反射的小端数在对数宽窗内逐个降至零，可先指定所经的任意固定数目。组数有多对数下界，足以同时使用临界费用公式。未指定命中元组，未覆盖任意中心。[复算](certificates/finite/ml27_coverage/suffix.py)

[小合数的临界覆盖表](notes/sieve/20261230-mars102574-max-小合数反射下的临界预算与最优覆盖表.md)给出含多个小反射位置时的最优整数分配与临界式，保留任意对数精度例外。有限中心 673540 的最佳第四件方案到第五件必须撤换，第六件收益反而增加。允许素数也能成为关键共用因子。[实算](certificates/finite/ml27_coverage/odd_cover.py)

[固定小素数的临界预算](notes/sieve/20261230-mars102574-max-固定小素数下两次购买的临界预算与近优刚性.md)在 N−b 为素数的条件族中，预算刚够给其余每枚删素数各分一件时，近优表必须放弃部分大端，给一批小端各添第二件。此处不预设共用位置。274 的指定层独立优化了全部预算，条件族并未约束零表示中心。[复算](certificates/finite/ml27_coverage/anchor_curve.py)

[线性预算的小素数修正](notes/sieve/20261230-mars102574-max-线性预算的小素数修正与共用幂的精确代价.md)直接套用全体偶数的密度一公式到 N−b 为素数的条件族会多计一项。按真实小删素数同时修正后，例外数可达任意固定负对数幂比例。共用幂另有精确最小费用，仍未排除零表示中心。[独立复算](certificates/finite/ml27_coverage/common_power.py)

[逐中心超线性预算](notes/sieve/20261230-mars102574-max-逐中心分离小删素数和超线性预算的统一漏率.md)将中等固定幂与平方附近的离散漏率合为一式。小删素数可以有正权，排序也允许重选。绝对误差不足以推出配对存在。3934 的指定大端族中，漏掉一次互素校正会高估到实际值的 1173/512 倍。[复算](certificates/finite/ml27_coverage/small_parts.py)

[平方预算附近的逐中心估计](notes/sieve/20261230-mars102574-max-平方预算附近的真实乘积排序和反射损失.md)以反射大端和真实双素积的排序尾和估计总漏率。全体充分大偶数上有绝对误差，换成面积只对密度一中心。预装单枚最优表会增大双枚直接购买的损失，104、408 给出反例。[反射复算](certificates/finite/ml27_coverage/ranking.py)

[单枚删素数与小预算](notes/sieve/20261230-mars102574-max-单枚删素数的精确选择与小预算过渡.md)给出固定中心单枚层的全部最优收益及前 R 件刚性。次线性预算有逐中心的绝对误差估计。从零预算到平方以下的固定幂，密度一中心共用一条真实单枚尾和加双枚权重的公式，包含 K=R。空删集仍允许零漏率。[复算](certificates/finite/ml27_coverage/single.py)

[中等预算的漏率](notes/sieve/20261230-mars102574-max-两枚删素数的乘积与中等预算的最少漏率.md)。对固定 $1<a<2$，预算 $N^a$ 的平均型障碍由两枚删素数的真实乘积主导，给出密度一的离散主项和部分指数上的连续积分。没有统一逐偶数下界。[有限逐层复算](certificates/finite/ml27_coverage/pair_mass.py)

[中心和预算同时增长](notes/sieve/20261230-mars102574-max-增长中心的大预算漏率与三倍素数的共享.md)。合数预算 $N^a$、$a\ge2$ 时，两类中心有不同漏率。含 3 端可共享一批生成元，方向取舍也随预算变化。仅为各族相对密度一。[中心 12 的精确式](certificates/finite/ml27_coverage/twelve.py)

[固定中心的最少漏率](notes/sieve/20261230-mars102574-max-固定目标下乘法漏率与共享素因子的最优分配.md)。限制合数生成元总数，考察全体偶数的乘法覆盖。主项由反射对大端决定，次项取决于共享素因子的最大覆盖权上凹包。核出贪心失效与真实非凹例。固定目标后才取极限。[有限核验](certificates/finite/ml27_coverage/factor_edges.py)

[固定总量超额删除](notes/sieve/20261230-mars102574-max-超额删除的九十枚偏移门槛与全部最小触发集.md)。最小触发需要 90 枚容许奇素数，共 43527703 个不同的最小规模集合。超额中心数上界为 $O(X/\log^{90}X)$，与对应元组并集的对称差再省一次对数。元组正下界未证。[核验](certificates/finite/ml27_coverage/reciprocal.py)

[合数费用的稀有上尾](notes/sieve/20261230-mars102574-max-乘法覆盖代价的稀有上尾与素数元组读数.md)。任意固定阶的上尾展开只读有限个奇素数偏移。保留实际对数后，严格上尾在跳点也计入等号。部分门槛区间已能读出孪生素数计数，未给出该计数的正下界。[有限反演](certificates/finite/ml27_coverage/events.py)

[最少合数生成元的平均](notes/sieve/20261230-mars102574-max-反射下最少合数生成元的短进展平均.md)。在最少覆盖遗漏下，合数生成元数与有序真表示数一半之差由短轴三线型主导。保留真实对数和面积边界可得下一阶修正。只作全偶数平均。[有限计费](certificates/finite/ml27_coverage/mass.py)

[覆盖缺口的两类主项](notes/sieve/20261230-mars102574-max-乘法覆盖最小缺口的两类主项与中心分布.md)。在 12 的倍数和 $4\mid N$ 且 $N-3$ 素的两个中心族，最少漏点分别有四型与带共享条件的五型主项。其余配对逐中心上筛，主项仍需排除例外。两倍奇素数和素数连乘在零缺口一侧。[有限两矩](certificates/finite/ml27_coverage/moments.py)

[同尺度覆盖的精确缺口](notes/sieve/20261230-mars102574-max-同一偶数的反射禁令与乘法覆盖最小缺口.md)。对每个目标重新选零一生成元，同时禁止自表示及混合表示。所有偶前缀的最少遗漏和最少生成元可同表达到，充分大时仍可保总量。两倍奇素数与素数连乘在开区间均无遗漏。未证真源正性。[有限重选](certificates/finite/ml27_coverage/reflection.py)

[乘法覆盖的正密度缺口](notes/sieve/20261230-mars102574-max-偶数乘法覆盖的正密度缺口与原始性.md)。每个固定素数的合数生成元倒数和收敛时，一个未覆盖偶数就迫使正下密度的偶数未覆盖。上密度一再加原始性迫使生成元恰为素数。分别去掉两项限制均有反测。[有限核验](certificates/finite/ip19_boolean/products.py)

[共同边际与逐除数修补](notes/sieve/20261230-mars102574-max-有理指数配平到实际短除数的共同边际构造.md)。在真实总积下按同一零和球投影校准所选槽，逐个短除数整数修补。临界处每缺一个无边三素积的额外删除系数可取 207/2951。分母 21 的 3/41 下界不适用于一般指数。真源正性未证。[有限证书](certificates/finite/ip19_boolean/grid21.py)

[五素积补偿与局部截点](notes/sieve/20261230-mars102574-max-超半程临界的五素积补偿与局部移动截点.md)。十条短双边在主三素积不足时提供按序补偿。临界指数的中央额外删除量为 $T/\log N$ 同阶，进一步保持高精度前缀会把最早缺口移到左端。只在密度一范围，未证逐偶数正性。[真实局部交易](certificates/finite/ip19_boolean/pentad.py)

[八次根粗补数的超半程临界](notes/sieve/20261230-mars102574-max-超半程反射行最低成本的临界指数与等号型.md)。中央精确行的删点预算为 $3P/2+o(T/\log N)$ 时，密度一临界指数约为 0.50813446，端点需额外支付正量。严格下方可接成全尺度小模配平的固定原始集。没有给每个指定中心的真源下界。[等号型](certificates/finite/ip19_boolean/equality.py)

[固定原始集的同阶反测](notes/sieve/20261230-mars102574-max-原始集全前缀配平与正幂反射行的同阶反测.md)。按阶段缩小低素因子的单位类，再在目标以下补足被删掉的大素数。与真素数的交占相对密度一，全轴小模前缀和指定目标的 $N^{0.49}$ 以内反射行同时通过，仍有真富中心的两种零表示。只反测删补集合。[余类校准](certificates/finite/ip19_boolean/arcs.py)

[全部尺度的余类配平](notes/sieve/20261230-mars102574-max-从全部前缀的余类配平限制删素数聚集.md)。在全因子与正幂反射行限制下，逐尺度配平将删点密度条件中的四重对数换成 $1+\log(2+\log^* x)$。固定因子数且局部倒数接近临界时，可只要求删素数相对密度为零。[4058 前缀反测](certificates/finite/ip19_boolean/prefix.py)

[全因子约束与正幂行](notes/sieve/20261230-mars102574-max-全素因子约束与正幂反射行的四重对数界.md)。局部删素数倒数和有界、新增点通过小因子检验时，全前缀删素数密度比四重对数倒数更小时，真双素删点只占低阶。大 O 端有固定原始集反测，仅在选定目标上保行与前缀。未给出逐偶数正性。[三个截点与六条约束](certificates/finite/ip19_boolean/reflected.py)

[原始集的稀疏反射零点](notes/sieve/20261230-mars102574-max-原始集的稀疏反射零点与临界删除预算.md)。永久删去全部可用因子，再按真实余积对作两线型上筛。同一原始集可以保住小模前缀与相对密度一的交集，同时消去一列真富中心的自表示及混合表示。未保正幂反射行。[三阶段重选](certificates/finite/ip19_boolean/primitive_splice.py)

[保留全部素因子检验时的删除量](notes/sieve/20261230-mars102574-max-保留全部素因子检验时的删除量与整除链.md)。固定集合保小模全前缀且新增点的全部真素因子都被删时，局部删素数倒数和受整除链高度对应的临界值限制就迫使改动省任意对数幂，无须给反射行。反测只针对改动量，未证逐偶数正性。[有限整除链](certificates/finite/ip19_boolean/chains.py)

[因子检验与反射行的线性尺度](notes/sieve/20261230-mars102574-max-平方根以下因子检验与反射行的线性尺度.md)。在真表示丰富、删素数倒数尾小等条件下，若保留素因子查到 $s^\theta$ 且冲突极少，清零可保持的反射行截止指数与 $1/2-\theta$ 同阶。平衡二素积替换达到这一量级。允许加入合数，未得真源逐偶数下界。[有限重选](certificates/finite/ip19_boolean/balance.py)

[平方根内的保留素因子](notes/sieve/20261230-mars102574-max-平方根内的保留素因子与反射清零代价.md)。允许随中心重选旧段和合数。若删素数的倒数尾一致趋零、各固定素模零类稀少、任一固定正幂内指定行误差总量为小量，删掉的真双素位置数至多是含保留短素因子的新增点数加小量。真表示本来为零时此界仍允许零。[有限重选](certificates/finite/ip19_boolean/primitive.py)

[全区间混合零](notes/sieve/20261230-mars102574-max-小模投影补偿与全区间混合表示的消去.md)。固定集合在稀疏富中心上同时消去与自身、与真素数的全部表示，恢复每个目标的总数，保留超半程指定行与全局小模前缀。低端按素数幂坐标投影，逐阶扣除禁用点。新增合数仍违背源端素性。 [有限投影](certificates/finite/ip19_boolean/projection.py)

[固定集合与完整区间](notes/sieve/20261230-mars102574-max-固定零一集的稀疏替换与整段无表示.md)给出与素数对称差 $O(x/\log^2x)$ 的可判定整数集，在一列两倍奇素数上全段无自表示且保中央精确行。混合表示仅在中段排除。集合含新增合数。[有限接续](certificates/finite/ip19_boolean/splice.py)

[奇数余类的必要代价](notes/sieve/20261230-mars102574-max-互补除数奇路径与零一替换的删点代价.md)用互补分法的交替迹给出逐中心删点下界，在密度一范围构造匹配的对数阶余项，并同时控制额外多对数模的联合前缀。对照仍允许移入合数。[图形](certificates/finite/ip19_boolean/parity.py) · [有限最优值](certificates/finite/ip19_boolean/odd.py)

[零一源替换与双向冲突](notes/sieve/20261230-mars102574-max-双合数的反射定向与零一源替换.md)在密度一中心上删尽中央真素数对，并保留至 $N^{0.507}$ 的整除行及一个辅助模的分余类读数。允许加入五次根粗合数，补数也须为合数，故未保留真素数支撑。[有限核验](certificates/finite/ip19_boolean/check.py)

[全部合数可动的局部二次行阈值](notes/sieve/20261230-mars102574-max-全体合数可动时的局部二次行阈值与五素积长边.md)在上限 2 和完整普通短行下，用五素积长边图区分补偿符号，推导密度一最少附加行数的指数约 0.1450319010。未证指定偶数正性。[根区间](certificates/finite/ip19_source/five.py) · [条件容量](certificates/finite/ip19_source/capacity.py)

[自选局部二次行](notes/sieve/20261230-mars102574-max-局部二次行的自选条数与四因子临界指数.md)在普通行固定、点权上限 2 且只改至多四因子位置时，最少行数在密度一范围为 $\Theta(N^{a_*}/\log N)$，其中 $a_*\approx0.138501014$。增加五素积就严格越过这个指数。未获逐中心正性。[有理复算](certificates/finite/ip19_source/profile.py)

[六次根局部幂等的最优损失](notes/sieve/20261230-mars102574-max-六次根局部幂等下的五素积补偿和最优损失.md)在上限 2 下给出逐中心带误差界，密度一最大损失约为 $0.8465731T$，由三、四、五素积同时配平取到首项。仍缺指定中心的真源正性。[容量检验](certificates/finite/ip19_source/sixth.py) · [两行代价](certificates/finite/ip19_source/joint.py)

[局部二次行的精度](notes/sieve/20261230-mars102574-max-真反射行阻止整数清零所需的局部二次精度.md)给逐点损失界。固定普通短行且点权上限 2 时，密度一上清零需要在一批素数行付出相对量级 $\mathfrak S(N)/\log N$ 的二次偏差，整数解可同时达到该阶。仍缺指定中心的粗层正性。[有限二次代价](certificates/finite/ip19_source/idempotent.py)

[四素积与双倍整数权](notes/sieve/20261230-mars102574-max-四素积的三条短边与双倍整数权清零.md)在密度一范围内只用 0、1、2 三种重数，保留至 $N^{0.5001}$ 的普通行并清零中央素数伙伴。四素积低边和单素数需求同时受控，未保持源端零一性。[326 格](certificates/finite/ip19_source/triangles.py) · [有限反测](certificates/finite/ip19_source/small_two.py)

[真素数载体的整数清零](notes/sieve/20261230-mars102574-max-真素数载体上越过平方根的整除行与整数清零.md)在密度一范围将中央素数伙伴权清零，重数上限 3，整窗指定余类逐模匹配至 $N^{0.52}$。上限 2 且只改至多三因子位置时存在严格阻碍。未保持源端零一性。[有理证书](certificates/finite/ip19_source/check.py)

[自选普通短行](notes/sieve/20261230-mars102574-max-自选普通短行的最少条数与前缀稳定性.md)可在看到数据后挑选任意非平凡短行，密度一范围的最少条数与临界截点内的素数个数等价，同预算的迫正集合与此前缀的对称差有任意对数节省。两个固定窗口最少均为 13 条。[选行复算](certificates/finite/ip19_plain/cutoff.py)

[普通行首次排除零解的截点](notes/sieve/20261230-mars102574-max-普通短素数行排除零解的临界截点.md)在全窗单位权、对照上限 2 下给出密度一临界位置，指数约为 0.3510528654，乘法常数约为 0.1737017332。两例均在 79 首次排除零解。未获指定偶数正性。[指数](certificates/finite/ip19_plain/threshold.py) · [位移](certificates/finite/ip19_plain/shift.py)

[去掉带号行后的普通短行](notes/sieve/20261230-mars102574-max-普通短行的三素积损失与整数重配.md)给出逐中心修正界，两窗有理最优值和九点反例。只读普通行至平方根时，密度一最大损失的首项约为 $0.63782819T$，点权 0、1、2 即可实现。仍缺指定中心的独立正性估计。[有限验算](certificates/finite/ip19_plain/check.py)

[完整短行的全窗损失常数](notes/sieve/20261230-mars102574-max-完整带号短行下的全窗损失常数与整数化.md)给出同一批密度一中心上对所有单点上限的首项公式，含整数权和无上限。它调用了密度一素数对主项，不能排除例外中心。[有限格复算](certificates/finite/ip19_full/mesh.py)

[无上限完整短行重配](notes/sieve/20261230-mars102574-max-完整短行下的无上限重配与三素积刚性.md)给出全窗单位权下的实权对偶和零损失判据。四例最大实权损失为 0、$1/4$、$2500/3$、$460/3$。后两例另核整数最优及达到最优所需的最小点权上限。逐偶数真源估计未证。[小窗](certificates/finite/ip19_full/rigidity.py) · [大窗](certificates/finite/ip19_full/unbounded.py)

[完整带号短行的零一重配](notes/sieve/20261230-mars102574-max-完整带号短行的零一重配与平方根附近的素数损失.md)补齐模一和短双因子的符号。单位盒内最大素数差逐中心为 $O(T/\log N)$，在密度一范围可达到该量级。两个固定窗口的最大整数差为 413、89。仍缺真源上的逐偶数带号下界。[有限最优值](certificates/finite/ip19_full/check.py)

[短素数行精确零一配平](notes/sieve/20261230-mars102574-max-反射三素积的整数流与短素数行精确配平.md)利用预留三素积的整数流，把下文的逐行误差 14 降到零。对密度一中心的特选参考子集，损失比仍可逼近 $3/2$。模一与双因子带号行未匹配，不能给出逐偶数正下界。[有限割检验](certificates/finite/ip19_balance/transport.py)

[四素积损失的边界](notes/sieve/20261230-mars102574-max-短素数带号行的四素积损失与真实边际配平.md)给出密度一中心上的纸面构造。只固定普通短行与短素数带号行时，实权可逐条精确匹配并使损失比逼近 $3/2$。大数零一版允许每行误差 14。两组 17 点有限零一例逐行精确。[复算](certificates/finite/ip19_balance/check.py)

[只在短素数行保留符号](notes/sieve/20261230-mars102574-max-去掉模一带号行后的逐点界与高段计数.md)，配合普通短双因子行和一个高段计数，得到逐点下界。对全窗单位权，识别损失至多 $(5/48+o(1))T$。这没有给出下界本身的逐偶数正性。[有限核验](certificates/finite/ip19_proper/check.py)

[将单、双标记分别保留](notes/sieve/20261229-mars102574-max-带号单标记与普通双标记的重配相变.md)后，在同一密度一范围内，首次允许零素数质量的单点上限从二次升为三次量级。再加普通单标记总和则得到有自然量级的下界。逐点仍缺独立带号估计。[有限取等检验](certificates/finite/ip19_cap/marks.py)

[同一批中心的临界上限](notes/sieve/20261229-mars102574-max-几乎所有中心的四素积容量与临界权重.md)给出仅保留总量与一个带号总和时的密度一渐近式，以及只用三档合数的清零构造。例外集可有任意固定对数节省，不能排除单个中心。两个有限窗口的首个整数上限分别为 273、199。[有限复核](certificates/finite/ip19_cap/check.py)

[全窗带号读数](notes/sieve/20261229-mars102574-max-全窗带号读数的权重上限与平均反测.md)给出两个完整窗口在总量和一项带号读数固定时的精确权重上限。正比例偶数上的抗重配下界用到真实素数对的平均计数，未排除例外中心。[有限复算](certificates/finite/ip19_cap/check.py)

[反射素数幂矩](notes/sieve/20261229-mars102574-max-反射素数两层幂矩与短行同步配平.md)在两组有限支撑上保留分格和两档位置读数，并在奇偶两层同时补齐全局位置矩。高阶结论依赖有理权和缩放。[等和四元组](notes/sieve/20261229-mars102574-max-等和四元组与两层二阶矩的零一配平.md)给出两组零一扩表，两层全局矩均匹配到二阶，未覆盖每个短除数行内的矩。[二阶复算](certificates/finite/ip19_squares/check.py) · [复算](certificates/finite/ip19_moments/check.py)

[量化位置与重配](notes/sieve/20261229-mars102574-max-量化对数位置与短除数的加权重配.md)增加一个有界位置加权和，系数按对数尺度分档时可把相同读数下的质量差限制到 $O(\mathfrak S(N)N/\log^4 N)$。粗分档已排除两份旧参考集的零解，但扩表后仍可清零。未得到真素数源的带号下界。[复算](certificates/finite/ip19_height/check.py)

[分段整除行反测](notes/sieve/20261229-mars102574-max-分段整除行中的四素积补偿与零一反例.md)进一步保留每个短除数的四格普通计数。旧零解被区分，新零一解通过全部分格，素数质量差恰为四素积质量差的两倍。若隐藏量达到 $E/3$，四个素因子都接近四次根，参考侧单位盒下总差至多为 $O(\mathfrak S(N)N/\log^5 N)$。仍缺相同分格上的独立带号下界。[复算](certificates/finite/ip19_intervals/check.py)

[IP-19 补充检验](notes/sieve/20261229-mars102574-max-互补短除数的反对称检验与两组零解.md)在原参考集上得到互补短除数反对称和的精确容差。另有 $N=510510,510518$ 的零一子集，保留至 $714$ 的普通行、带号行和两段反对称和，素数补数从 2 降至 0。全窗普通行匹配时，平方根附近的交叠量至多为 $O(\mathfrak S(N)N/\log^3 N)$，仍缺同一 $N$ 的带号下界。[整数复算](certificates/finite/ip19_orientation/check.py)

[IP-51](obstructions/20261228-429349613-固定偶数行列式引擎多项式移植与Hecke流形及高斯相位壁垒.md) 限定 ML-17、ML-21 的旧法障碍。多项式标记有同类团，Hecke 换积未保权，粗糙层仍缺带号估计。

`IP-42` 至 `IP-47` 汇总纯单参数 \(3/2\) 墙、Harman 双侧区间、Sarnak/Hankel、Siegel/GUE、代数张量和进位悬崖。`IP-48` 是 PR#14 的二维 Selberg、Schatten-4 和八路五比四障碍净增卡。`IP-49` 封存 Wave 28 对 `goldbach-rough-surplus` 的双反审障碍与 4 项 `REJECT`（素数阶乘 $\max(a,b)\le L^2$ 截断发散、奇 $q$ $O(1/L^2)$ 证伪、`Lock_Leg` $q=1$ 击穿、跨 $N$ Fejér 多对数带幻觉与相盲对角墙）。`IP-50` 封存 Wave 29–31 六类第二圈跨范式永久壁垒（盲截断与满额 EH 精确相变 $-(1-\log(u-1))^2<0$、Burnside–Nakayama 紧界与严限 pro-$p$/幂零商的 Shafarevich 熵墙、3 行证毕的 Poonen–Rains 矩奇偶盲性与 Deligne–Weil $N^2$ 动机导体下界、全域完全乘性 `lambda_ghost_CM` 与本原 HS 正交墙、固定偶数 `L1` 五层壁垒、以及 30 位精度精修的 Buchstab 壁垒 $1/(4\omega(4))=0.44526909<0.5$）。PR#14 的两张外部文献卡保留核读与空真漏洞定位，并注明与既有 `IP-38` 资料的重复范围。任何 `Tier I`、GRH、零 RH、零 GL₂ 或函数域模块都必须在标题和正文标出假设，不能写成无条件整数 1+1。

## 本批次重编与复算记录

- PR#16、#18、#19 的 12 篇专题从旧 `SV-91`–`SV-102` 顺延为 `SV-92`–`SV-103`。Lean 文件名保持稳定，账本和正文写明旧号到新号的映射。
- PR#20 的 6 篇专题从 `SV-103`–`SV-108` 顺延为 `SV-104`–`SV-109`，壁垒卡改为 `IP-42`。
- PR#17 的 9 篇专题和 5 张壁垒卡分别登记为 `SV-110`–`SV-118`、`IP-43`–`IP-47`。
- PR#11、#12、#13 的净增部分登记为 `SV-119`、`SV-120`、`SV-121`。PR#14 的二维 Selberg 净增登记为 `IP-48`。
- `study-reproduce` 超时从 30 分钟提升到 60 分钟。PR#14 的 Windows 内存峰值由逐样本回收修补，失败原因和修补位置保留在审核报告中。

## 证据门禁

每个新增专题均保留原作者 `mars102574-max`、`nap` 或 `lXiaoSel1` 的署名和复算脚本。PR#16/#18/#19 的 12 个专题脚本、PR#17 的 9 个专题脚本、PR#20 的 6 个专题脚本和对应谱检查脚本均已在 `py -3.14 -E -S -B -X utf8` 下通过。Lean 主包必须在本地依赖完整后重新运行 `lake --wfail build IntegerParity` 与 `lake env lean CheckAxioms.lean`。全仓门禁使用 `py -3.14 -B -X utf8 verify.py --audit --fast`，随后逐一复跑新增脚本。`references/watch.json` 保持原值，`.agents/skills/first-kill-check/` 保持未跟踪且不触碰。

## 研究纪律

新命题先从定义独立推导，先过[零迁移四问](.agents/skills/integer-goldbach-parity/SKILL.md#选题与停止条件)，再做六站查新和 `research.py prior` 去重。有限证书只支持相同输入、相同精度和相同假设。出现空真 Lean 声明、\(N=2q\) 退化裁剪、困难等价搬运、缺少边界项、旧数字回流或命名冲突时，记录降级、修补或驳回理由，**宁可零新 `SV` 产出也不把困难重包装当作突破**。公开参考卡只登记公开版本和可复核回执，不读取任何私有仓内容。

后续交接应优先检验任何候选是否真正引入了零双素数重优化对手无法同时满足的真实乘法–反射约束；对外部模块只引用已公开提交，保留版本哈希和脚本输出，避免把条件归约、有限复算或社区登记误写成主仓逐偶数 1+1 定理。

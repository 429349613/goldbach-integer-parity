# 整数二元哥德巴赫前沿作战图

> **本仓尚未证明整数 $1+1$，也尚未打破逐偶数 $1+1$ 的筛法奇偶壁垒（$w_-=1-\lambda\otimes\lambda$）。**
> 本页是全队唯一一页纸作战地图。开工前先读本页（配合 GitHub Issues 防撞车），不要直接从头翻历史归档。

最后同步：2026-12-25 · 入口导航：[研究日志](RESEARCH_LOG.md) · [活跃脑洞库](notes/ideas/README.md) · [反例库](obstructions/README.md) · [研究成果](studies/README.md) · [总账](ledger/README.md) · [六站查新](references/updates/README.md)

---

## 一、当前活跃主攻线（只列真正在动的路线）

| 主线 | 对应目标 / 总账 | 最近推进 | 当前位置与已证前沿 | 第一条未证估计 / 下一步 |
|---|---|---|---|---|
| **B22 分离短因子余项** | `L-goldbach-b22-separated-short-factor-residual` / `SV-69` / `IP-27` / `SV-72` / `SV-74` / `SV-76` / `SV-77` / `SV-78` | `429349613`, `nap` | `SV-72` 无条件闭合闭三角形；`SV-76` 无条件推至 `233/192`（任意权）；`SV-77` 零 RH/GRH/Ramanujan/AFE 将光滑双 Type-II 全局推至精确 `5/4`；**`SV-78` 经反审 A/C 加固将 3-光滑 `Case C2` 推至 `13/8`（`v_1>=1/4` 达 `25/16`）、$\tau_2$-光滑对偶 $4m_1+3m_2>6$（`12/7`）与 $\tau_3\times(\tau_2*\alpha)$ 至 $D<N^{1/6}$，并证零 $\mathrm{GL}_2$ 超临界自旋 $D=N^{5/9-\varepsilon}$ 与零 GRH 混合 MR $\sqrt{2}\,N$**；`IP-32`/`IP-33` 已将常规 $\mathrm{SL}_3/\mathrm{Sp}_4$/双 $\mathrm{GL}_3$ Voronoi/Blomer–Khan 全部封死于 `5/4`。 | **唯一剩余硬核（跨 `5/4 -> 4/3`）**：由 `IP-32`/`IP-33` 精确归约为层平均移位卷积 $\delta_0>1/2$ 或光滑 $\tau_3\times\tau_3$ 联合三维 $(q,n_1,n_2)$ 抵消 $\sigma_{3,3}>1/4$（以及合数层 6 阶矩 $\gamma_6<833/3960$）。见 [SV-77](studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md)、[SV-78](studies/20261225-429349613-CaseC2推至13比8与零GL2超临界5比9自旋及混合MR/README.md)。 |
| **亚哥德巴赫压缩、墙外桥头堡与布尔 GRH 刀锋** | `SV-79` / `IP-33` | `429349613` | **`SV-79`（反审 B/D/E 全过）**：100% 无条件零 $\zeta$-RH 线性 $L^2$-压缩 $\|g_{\mathrm{band}}-\mathbf 1_{\mathbb P}\|_2^2=O_A(N/(\log N)^A)=o(H_N)$（超越 `SV-77 E2` `31,300×`）；GL(1)-GRH 倍数族 $\{dN\}$ 破至 $D\ge 1.115\frac{\varphi(N)}{N}(\log N)^2$（素数阶乘 $o((\log N)^2)$）、无条件平方移位 $N^{1/12+\varepsilon}$；无条件 ZFC **`Z2O-2 Theorem A`** 证布尔+上临界 GL(1)-GRH（$q\le N_0^{1/2}/(\log N_0)^{A+20}$）强制 $r_{\mathbb P}(N_0)=o(H_{N_0})$。 | 跨越 `IP-33` 的 11 锁对抗墙（含 `Lock η_2` Blaschke 同谱双生、`Lock 11` 全局 $O(1)$ `S_global` 与高度 $[\frac{\pi}{2}N_0,\pi N_0]$ 同号零点相干壁垒）。见 [SV-79](studies/20261225-429349613-无条件亚哥德巴赫L2压缩与倍数桥头堡及布尔GRH坍塌/README.md)、[IP-33](obstructions/20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md)。 |
| **光滑 $\Lambda_2$ 超临界与纯合数 $S_{2,2}(N)$** | `SV-74` / `SV-75` / `SV-77` / `IP-31` | `429349613` | `SV-75` 将 Key C 推至 **`8459/7616`**（对角 **`249/224 > 10/9`**、墙 **`505/448 > 9/8`** + `Z_5^Jam` 总面积 **`75.7076%`**），`S_{2,2}` 破 `80%` 至 **`80.6940%`**；**`SV-77` 进一步在零 $\mathrm{GL}_2$、零 Kuznetsov 下通过 `SR-1/SR-2` 把零 $\mathrm{GL}_2$ 光滑 $\Lambda_2$ 刷新至 `16/15`**（GRH+无条件 **`4822/6405 = 75.2849%`**，100% 无条件 **`2332/3843 = 60.6818%`**，超越 `SV-75` `AIE` `20/19`，并令秩-1 双曲线无 $\lambda$ 区块在 $(1/2,8/15)$ 零 $\mathrm{GL}_2$ 无条件）。 | 突破 `(1039/1904, 4303/7616)` 处光滑 $(3,3)$ 移位除数障碍与字面 $\beta=1$ 的 2-因子-$a$ 障碍带 $y_1\in[\alpha/2, 3/10]$。见 [SV-75](studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md)、[SV-77](studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md)。 |
| **近平衡角区半素数 / 六标记陈氏** | `L-goldbach-near-balanced-angular-semiprime-price` / `SV-70` | `nap` | 仅用已发表输入认证 $2K_{\mathrm{cert}}\le 6.7573404$，推得 $D_{1,2}(N)/H_N\ge 2.006337$ 与 $1+1.743110$，平衡盒 $[0.47,0.50]\le 0.811856 H_N$（仍在 `1+2` 包络）。 | 距离研究台目标 `0.697 H_N`（$2K=5.8013566$）仍差 `+0.114856 H_N`；平坦 $\theta=0$ 理论天花板为 `0.76892 H_N`，需突破 $153/256\to 5/8$ 色散墙。见 [六标记陈氏专题](studies/20261225-nap-六标记陈氏上筛与超2H里程碑/README.md)。 |
| **双粗层空组核心与半程除数原点角** | `SV-66..68`, `IP-25`, `SV-71` | `429349613`, `nap` | `SV-67` 已证非空小素因子组任意阶节省；`nap` 穷尽单侧 `SP-33`（面积 `293/28704`）并证明开内部消去 `0%` 奇偶亏空，100% 亏空塌缩至微观角 $[1,Y]^2$ 与空组 $[(A-P)_\emptyset,(A-P)_\emptyset]$。 | 在双粗空组或微观角 $[1,Y]^2$（RH 下 $Y\ge L^{\omega(1)}$）给出能打破 $w_-=1-\lambda\otimes\lambda$ 的独立算术下界。见 [奇偶局域专题](studies/20261225-nap-半程除数奇偶局域与SP33全穷尽/README.md)、[双粗层剖解](studies/20261225-nap-研究台奇偶全检与双粗层剖解/README.md)。 |
| **逐素数自由相位与例外传播** | `IP-14`, `SV-62`, `g-alternating-samples` | `429349613` | 已完成先例查重：二项卷积与倍数传播已有文献先例，平方倍数能量只给上界；正参数采样 `SV-62` 阈值锁定 $D<1/2$。 | 从单个假设例外偶数 $r_{\mathbb P}(N)=0$ 出发，给出可证伪的跨尺度传播下界，或给出独立控制 `SV-62` 中 $D<1/2$ 的真源估计。见 [先例查重](references/20261225-429349613-逐素数自由相位与例外传播的先例.md)。 |

---

## 二、近期已封死的红线（全队止损，禁止重复撞墙）

1. **研究台 7 道在开题已证严格 `PARITY-LOCKED`（含 2 题隐蔽 $w_+$-锁）**：`PacketCappedSignedFloor`、`DyadicCellReflectedCancellation`、`RoughFifthTwoPositiveWeightsSemiprimeNull`、`RoughFifthLiouville`、`LiLiuHypothesisC` 死于 $w_-$；`BlueRoughFifthBalancedProductSwitch`、`RedARoughFifthThreeFactorAfterFirstBand` 及全部 `rough-fifth-*-switch` 与独立 `P_2×P_3` 死于 $w_+=1+\lambda\otimes\lambda$（详见 [研究台奇偶全检](studies/20261225-nap-研究台奇偶全检与双粗层剖解/README.md)）。
2. **`[Z,Z]_I` 开内部与单轴条带 0% 奇偶收益**：即使把逐点相消推满 100% 开内部 $(0,1/2)^2$，对 $-B_I$ 奇偶亏空贡献仍为 `0%`（详见 [半程除数奇偶局域](studies/20261225-nap-半程除数奇偶局域与SP33全穷尽/README.md)）。
3. **$\mathrm{GL}_2$ 谱不确定性与三轴非调和障碍**：即便假设满 $\mathrm{GL}_2$ GRH + Ramanujan，度-2 导子惩罚仍锁死 $L^1/\text{Target}\ge X^{1/2}$；内外素数伸缩、中心化 Gowers $U^2\text{–}U^4$ 与 $p$-进 Witt 进位/Walsh 基均在 $w_-$ 下盲或退化（详见 [广义奇偶障碍](studies/20261225-nap-B22分离短因子与广义奇偶障碍/README.md)）。
4. **`U4BeurlingCapacityObstruction` 题面存在 $r(H)=0$ 量词缺口**：无条件 10 行归约已关闭几乎所有偶数（收入 `lean/nap/`），但原 $\forall H\ge H_0$ 题面在假设例外 $r(H)=0$ 处存在 $\log H/\log\log H$ 缺口（详见 [预印本与抓虫卡](references/20261225-nap-近期四篇预印本原文复核与研究台奇偶抓虫.md)）。
5. **统一有限耦合矩阵 $C_N^{(1/k)}$ 换壳诊断**：282 篇跨学科扫描已归纳为同一组零素数伪装边界（`Q_PAR`/`M_3pt^MP`/`Q_LUMP_H_FULLRANK`/`0/1 M_exact` 及 $\Pi_{00}=0$ 重述），详见 [统一边界卡](obstructions/20261225-429349613-有限耦合矩阵模型的统一零素数伪装边界.md)，**不再沿此模板新增脑洞**。
6. **全素数翻转替身 $f_{\mathrm{flip}}^{\mathrm{rand}}$、复合保真对权 $w_{\mathrm{evil}}$ 与三项子方向锁死（`IP-28`）**：任何未实质使用 $f\le 1$ 或 $\Lambda=\mu*\log$ 的黑盒 RH/GRH/Fourier 路线均被 100% 素数支撑的 $f_{\mathrm{flip}}^{\mathrm{rand}}\in\{0,1,2\}$ 击穿（EH 对权阈值 $2$ 由 $w_-$ 精确取等）；无权 $C_2(N)=o(N)$ 无法排除 $w_{\mathrm{evil}}$；光滑微观角 $[\tilde Z_Y,\tilde Z_Y]_I$ 敏感度受 $2e^\gamma\mathfrak S(N)/\log N$ 约束；`Z0004` 空组除数行被 $e_q P\equiv 0$ 锁死，`NearBalanced` 在 Prop 5.2 内代数锁死于 $153/256\to 5/8$。详见 [翻转替身与复合保真壁垒](obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md)。
7. **首轮三把钥匙止损与模 $N$ 布尔替身（`IP-29`）**：乘性圆 $\chi\mapsto\chi\chi_{-4}$ 扭转在 $\tau=1/\theta=1$ 证死，且模 $N$ 布尔替身 $f_{\mathrm{bool}}^{\mathrm{mod}\,N}\in\{0,1\}^G$ 同步通过模 $N$ GRH 与对偶群幂等性；光滑商带号扩展图被精确等距压缩 $W=AJ_{\mathrm{par}}A^*$、$d=1$ 陷阱与三行 $K_2$ 割范数下界 $2(K-R)$ 及 4-张量对 $w_{\mathrm{evil}}$ 零响应锁死于 1+1 之外；Frey 曲线通道 II 计数路线死于 $-2|P_2+P_2|$ 锁与 $H^{1/6}$ 余维 4 壁垒（但全偶数[拉格朗日未分歧 2-Selmer 刚性](notes/algebra/20261225-429349613-全偶数Frey曲线拉格朗日未分歧2Selmer刚性与双通道障碍.md)已成定理入账 `AL-37`）。详见 [首轮三把钥匙壁垒卡](obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)。
8. **上半区间替换替身（Lock 7）必然三角、正交残差与 B22 跨侧谱上限（`IP-30`）**：朴素 $P_3$ 替换 `Enemy E*` 已被 $N^{+1/6}/(\log N)^2$ 主特征与非主镜面特征 $\mathcal C_\ell$ 证伪，但三类正交倾斜真 Lock-7 强敌 `Enemy E**(tilt-P3 / tilt-P2 / neg-tilt-prime)` 证明布尔 $f\le 1$、$\mu$-奇偶与 $p\le N^{1/3}$ 主特征缺一不可，且全 GL(1)-GRH 子空间 $\mathcal H_D$ 外的正交残差能量恒为 $N/(2\log N)\gg K$；另 `B22` 跨侧谱上限 `[X14]=153/128`（满 Ramanujan 仍 `<5/4<4/3`）与 $c=\mu$ 二点 Chowla 等价，且纯合数 $I_{2,2}(N)$ 被 $w_-$ 精确归零。详见 [Lock 7 必然三角与正交残差壁垒](obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)。
9. **判别器–生成器守恒律与第 5–7 轮七组统一壁垒（`IP-31`）**：Key A 对数 Gibbs 四项终局 No-Go（$60^\circ$ Parseval 墙、47 位小数非复现定理、Hankel 失明、Halász–瞬子守恒）；ICPG 三行 ZFC 通用凸性 No-Go（$\delta<1/2\implies\mathrm{H\ddot{o}lder}_\beta\le\mathrm{GM}<\Theta_y$）、UAHTG 鞍点惯性失明与 Key B $I_{2,2}$ 四部切除 No-Go；Key C 高阶 $\mathrm{Kl}_r$（$r\ge 4$，即便加 $q$-VdC 仍 $\alpha<11/24<1/2$）与字面 $\beta=1$ 连续 2-因子-$a$ 障碍带；Alpha SC-JHI 反莫比乌斯 EH 边界局域化（哪怕全内区间 $[N^{1/2+\varepsilon},N^{1-\varepsilon}]$ 莫比乌斯 EH 也破不了 $w_-$）、`w_evil` 内区间透明性、手性 $\pm 1$ 酉壁垒（致谢 `#6440/#7367`）与亚 GRH 隐身地板；以及 Gamma KFA 全局指数导体墙守恒原理（跳出 $[1,N]$ 至 $\ell\to\infty$ 后在 $z=N/3$ 撞上 Granville–Soundararajan 极值特征前沿）。详见 [判别器–生成器统一壁垒卡](obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md)。
10. **第 8 轮精确 `5/4`、常数 `C=2`、超图/属域与粗糙度奇偶守恒壁垒（`IP-32`）**：Door F1 联合 $(u_1,u_1')$-平均 Routes A/B/C 锁死于精确 `5/4`（$\tau_3\times\tau_3$/六阶矩壁垒），叠加 Door F2 `B4-Wall`（$\theta\le 1/4$）、不完备循环能量 `CYC-1..3`（$\le 16/15$）与 `BDG16` 解耦封口；$M_q$ 等价于穿孔加法反射 $T_q^\perp$、无符号次弧 $\frac{\pi}{4}N\sqrt{\log(N/Q)}$ 锁及 Ramaré–MR $m$-CS 消除 $\sqrt{\log N}$ 后紧锁于二维移位素数对常数 $C\ge 2$（紧非负敌手 $\tilde\Lambda_{\mathrm{RC}}^+$ 精确 $C_{\mathrm{RC}}\equiv 2.000$）；无条件粗糙度墙 $\delta_{\max}<1/3$（`SV-70` 仅 `0.29914`、纯线性筛 $\theta\le 2/3$ 恒为 `0`）、普适超图筛守恒律 $(C_H^{\mathrm{Selberg}})^{1/k}\ge 2/\theta_1$ 与 $K$-属域分数维坍塌 $2^{1-K}\log 2$；非对称 $L^r$–$L^{r'}$ 圆法三行 ZFC 下界 $\Omega((\log N)H_N)$、GL(1)-GRH 在平衡半素数上止于 $1/2$，以及秩-1 奇偶滤出锥临界双曲线 $\mathcal C(\theta_1,\theta_2)=\frac{\theta_1+\theta_2-1}{\theta_1\theta_2}$（在 $\theta_1+\theta_2=1$ 恒为 `0`）。详见 [第 8 轮守恒壁垒卡](obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md)。
11. **第 9–10 轮及 `Z2O` 高秩 `5/4`、伪 Frobenius、Blaschke 同谱双生与全局零点十一锁壁垒（`IP-33`）**：$\mathrm{SL}_3$/$\mathrm{Sp}_4$/双 $\mathrm{GL}_3$ Voronoi（补丁 $E(\theta)=\max(3-\frac{7}{2}\theta,\frac{5}{2}\theta)\ge 5/4$）/Blomer–Khan $Q^{1/2}$ 损失全锁于 `5/4`；一切凸/Orlicz/$L^r$/KL/迭代树 Ramaré–MR 锁于 $C=2$；虚二次 CM/Hurwitz/Buium–Witt 自旋抬升与 $q$-分圆/Borger $\Lambda$-环/Witt/Dwork/AKS 伪 Frobenius 零缺陷退化；固定 $N$ 熵相变 $P_*=\Theta(\log N)$、`Lock η_1` 双生 $(g_M,f_{\mathrm{mirror}})$、**`Lock η_2` Thue–Morse Blaschke 同谱双生**（精确 $|\widehat f|\equiv|\widehat g|$ 与全边界环域零点计数一致却 $R_g=0<R_f$）、零进位守恒与放大器聚焦守恒（$r=1$ 地板 $\frac{\log N}{\overline{\mathfrak S}_w}$、Selberg-GRH $r=2$ 地板 $\frac{(\log N)^2}{\overline{\mathfrak S}_w}$）；以及 `Z2O` `Lock 10A/B` + 全局 `675` 字节不依赖 $N_0$ 无限例外强敌 `Lock 11`（`S_global`）、模性–连续性解耦与 2,690 个真实 $\zeta$-零点四象限 Stirling / 五级相图（H1 PCC、H3 Gonek–Landau、H4-std CFZ 全部失效）。详见 [第 9–10 轮十一锁壁垒卡](obstructions/20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md)。
12. **`SV-54` 拆项门槛真素证伪、双钳右钳封锁、ATG/函数域障碍与公开台形式化陷阱（`lXiaoSel1`）**：净室积分与真偶数实筛证伪 `SV-54` 的 $V+\frac56 M\le 1.75970\,A_N$ 门槛（真素数 HL=`2.572843 A_N`，实测 `2.19–2.38 A_N`），同时严证未锁外沿平方宽度界 $O_{\lambda,g}(\eta^2 C_N N/L^2)$ 仅控外沿、在素数与偶-$\Omega$ 平方自由数恒零（[专题](studies/20261225-lXiaoSel1-五次根两正权拆项门槛真素证伪与未锁平方宽度界/README.md)）；补全 `IP-28` 正交右钳（严格 $0$-$1$ 与精确 $L^2$ 的 $N^{0.265}$-粗反射模型）及精确 $2T$ 二次代价（[右钳双钳卡](obstructions/20261225-lXiaoSel1-零一精确L2粗糙傅里叶反射右钳与双钳封锁.md)）；定理级封顶 ATG 秩-Frobenius（$\inf\sqrt{\operatorname{rank}A}\|A\|_F=\sum|d_i|$）、函数域迹界整数化与孪生超半级移位断层（[ATG与迁移卡](obstructions/20261225-lXiaoSel1-算术张量几何秩Frobenius盲区与函数域迹整数障碍.md)）；记录公开主仓 `#1258–1260` `riemannZeta 1` 空真、`ContDiff ℝ ⊤` 与 97 处隐式 `grh_show_term` 警示（[公开台核查卡](references/20261225-lXiaoSel1-公开研究台形式化语义陷阱与隐式GRH依赖核查.md)）。

---

## 三、待认领精选脑洞池（从活跃脑洞中筛选，优先消费）

完整活跃脑洞见 [notes/ideas/README.md](notes/ideas/README.md)（命令行筛选：`python -I -B tools/ideas_index.py list --status open --tier A`）。以下为优先推荐接手的候选：

| 候选脑洞 | 目标 | 重点要验的第一步 | 认领状态 |
|---|---|---|---|
| [B22 双频覆盖对偶与拉马努金扩弧](notes/ideas/20261225-mars102574-max-B22双频覆盖对偶与拉马努金精确消去扩弧.md) | `B22Separated` | 核验跨块互补频带在 $N^{2/21-\varepsilon}$ 扩弧下是否避开 `[X11]`–`[X13]` 亏缺 | 待认领 |
| [B22 光滑巴尔班–韦霍筛权二阶矩](notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md) | `B22Separated` | 检查光滑权替代硬截断 $c(a)$ 后的边界误差转移代价 | 待认领 |
| [模因分解色散与 Hecke 因子化突破 7/16 墙](notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md) | `SP-33` | 核验 $\Gamma_0(q_2q_2')$ 尖点 $1/q_2$ 在 $p^k\parallel X$ 时的 Hecke 范数损耗 | 待认领 |
| [近平衡角区三路 Harman 分解](notes/ideas/20261224-mars102574-max-近平衡角区三路Harman分解与反角色平衡乘积切换.md) | `NearBalancedAngularSemiprimePrice` | 剥离其中已证 $w_+$-锁死的子步，检验剩余无奇偶部分能否压低 `0.811856 H_N` | 待认领 |
| [双粗层非对称可变乘数凸对偶](notes/ideas/20261224-mars102574-max-双粗层非对称可变乘数凸对偶与布赫斯塔布相变.md) | `IP-25` / `SV-65` | 检验在双 $N^{1/80}$ 粗层内允许变化乘数能否突破 `IP-25` 地板 | 待认领 |
| [空标记组双倍盒相变反转](notes/ideas/20261225-mars102574-max-空标记组双倍盒相变反转与粗糙半素数污染界.md) | `SV-67` / `SV-68` | 核对双倍盒对 `[(A-P)_\emptyset,(A-P)_\emptyset]` 的无条件污染界 | 待认领 |
| [正整数采样的交替单侧误差与 1/2 阈值](notes/ideas/20261224-429349613-正整数采样的交替单侧误差与二分之一阈值.md) | `SV-62` | 给出独立排除 $2\sinh z$ 端点模型的真源联合约束 | 待认领 |
| [真素数补数的同色总量下界问题](notes/ideas/20261224-429349613-真素数补数的同色总量下界问题.md) | `IP-22` | 列出不读 $G,H$ 的真源观测并检查重配是否仍留零解 | 待认领 |
| [精确有理 Farkas 对偶与 IP-19 极小增行](notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md) | `IP-19` / `IP-22` | 补齐仓内可运行脚本，独立核验有理对偶系数的尺度增长 | 待认领 |
| [模 N Selberg 磨光残差 Krein 共振](notes/ideas/20261224-mars102574-max-模N塞尔伯格磨光残差的Krein显式公式共振.md) | `SP-32` / `ZL-38` | 核对在已证 GL(1) GRH 下能否给出压过 $\frac12\log N$ 模长墙的跨偶奇相消 | 待认领 |

---

## 四、维护与查新队列

- **总账与专题同步**：12-24/25 新专题、代数定理与反例均已核对并入账（含 `SV-69..79`、`IP-26..33`、`AL-37`），`verify.py --audit` 应保持未入账专题为 `0`。
- **六站连续查新水位**：运行 `python -I -B tools/increment.py plan` 查看当前各站窗口；新写文献卡后可用 `python -I -B tools/import_card_updates.py references/<文献卡>.md --who <你的登录名>` 一键提取待审核增量草稿。
- **Lean 伴随包**：主仓 [lean/README.md](lean/README.md)（87 模块 / 540 定理）与独立伴随包 [lean/nap/README.md](lean/nap/README.md)（4 模块 / 117 定理）均使用 Lean 4.36.0，CI 当前仅运行 Python 复算，Lean 改动须本地 `lake --wfail build` 与公理审计后注明范围。

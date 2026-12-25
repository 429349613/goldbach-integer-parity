# 整数二元哥德巴赫前沿作战图

> **本仓尚未证明整数 $1+1$，也尚未打破逐偶数 $1+1$ 的筛法奇偶壁垒（$w_-=1-\lambda\otimes\lambda$）。**
> 本页是全队唯一一页纸作战地图。开工前先读本页（配合 GitHub Issues 防撞车），不要直接从头翻历史归档。

最后同步：2026-12-25 · 入口导航：[研究日志](RESEARCH_LOG.md) · [活跃脑洞库](notes/ideas/README.md) · [反例库](obstructions/README.md) · [研究成果](studies/README.md) · [总账](ledger/README.md) · [六站查新](references/updates/README.md)

---

## 一、当前活跃主攻线（只列真正在动的路线）

| 主线 | 对应目标 / 总账 | 最近推进 | 当前位置与已证前沿 | 第一条未证估计 / 下一步 |
|---|---|---|---|---|
| **B22 分离短因子余项** | `L-goldbach-b22-separated-short-factor-residual` / `SV-69` / `IP-27` | `429349613`, `nap` | 宽弧已扣至 $O_D(NL^{-D})$；`nap` 将全局 Type-I 在 $\zeta$-RH+GRH 下推至 $N^{1/6}$（左下 $N^{1/4}$）并封死 `[X0]`–`[X13]`；$U=5$ 真整数四环已形式化。 | ① 纯双 Type-II 核心 $au_1v_1+bu_2v_2=N$（受阻于 $\theta_Q\ge 2/3$）；② 单端 Type-I 能否撤除 GRH 并闭合顶角 $(1/3,1/3)$。见 [429349613 B22](studies/20261224-429349613-B22分离短因子的宽弧与长素数色散/README.md)、[nap B22](studies/20261225-nap-B22分离短因子与广义奇偶障碍/README.md)。 |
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

---

## 三、待认领精选脑洞池（从活跃脑洞中筛选，优先消费）

完整 59 篇活跃脑洞见 [notes/ideas/README.md](notes/ideas/README.md)（命令行筛选：`python -I -B tools/ideas_index.py list --status open --tier A`）。以下为优先推荐接手的候选：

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

- **总账与专题同步**：5 项 12-24/25 新专题均已核对并入账（`SV-69`、`SV-70`、`SV-71`、`IP-26`、`IP-27`），`verify.py --audit` 应保持未入账专题为 `0`。
- **六站连续查新水位**：运行 `python -I -B tools/increment.py plan` 查看当前各站窗口；新写文献卡后可用 `python -I -B tools/import_card_updates.py references/<文献卡>.md` 一键提取待录入增量草稿。
- **Lean 伴随包**：主仓 [lean/README.md](lean/README.md)（87 模块 / 540 定理）与独立伴随包 [lean/nap/README.md](lean/nap/README.md)（4 模块 / 117 定理）均使用 Lean 4.36.0，CI 当前仅运行 Python 复算，Lean 改动须本地 `lake --wfail build` 与公理审计后注明范围。

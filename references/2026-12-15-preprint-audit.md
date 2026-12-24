# 2026-12-15 预印本查新、四篇引用核查与核心专题索引

2026-12-15。接续 [2026-12-12 破奇偶专题复核](2026-12-12-parity-review.md)。本次联网核查 **Hexagon Math**（含 MSC `11P32`、`11N36`、`11N37` 及站内检索）、**arXiv**（2026-12-14 `math.NT/new` 及近一周 `recent`）、**Zenodo**、**HAL**、**OSF Preprints**、**OpenAlex** 与 **CrossRef**，筛选 2026-12-12 之后上线、与本地整数二元哥德巴赫研究最相关的核心预印本，并逐篇核对原文摘要、主定理、假设范围与形式化声明。以下未对任何外部 Lean 仓库做本地重放复现。

## 一、四篇特征二函数域论文的引用核查

核查对象（均于 2026-12-11 至 2026-12-14 上线 Hexagon Math）：

| 篇目 | 平台与版本 | 日期 | OpenAlex 索引 | 第三方引用 |
|---|---|---|---|---|
| *Chowla Correlations of the Möbius and Liouville Functions in $\mathbb{F}_q[T]$ over Finite Fields of Characteristic 2*（Haoyu Wang, Changlong Du, Xidan Song） | [Hexagon:2612.01205v1](https://hexagonmath.org/2612.01205) | 2026-12-11 | 已收录（`cited_by=0`） | 无 |
| *Uniform Exponential Bounds for Chowla Correlations with Varying Shifts over Every Finite Field of Characteristic Two*（Changlong Du） | [Hexagon:2612.01386v1](https://hexagonmath.org/2612.01386) | 2026-12-12 | 已收录（`cited_by=0`） | 无 |
| *Bilinear Sums up to the One-Third Range and Fixed Shifts of Primes in Characteristic Two*（Changlong Du） | [Hexagon:2612.01583v1](https://hexagonmath.org/2612.01583) | 2026-12-13 | 已收录（`cited_by=0`） | 无 |
| *Uniform Twin Primes and Goldbach's Conjecture over $\mathbb{F}_q[T]$ in Characteristic Two*（Changlong Du） | [Hexagon:2612.02006v1](https://hexagonmath.org/2612.02006) | 2026-12-14 | 尚未入库 | 无 |

除各平台元数据检索外，已下载并提取 12 月 11–15 日 8 篇主题最邻近预印本的 PDF 全文核对参考文献（`Hexagon:2612.01398v1`、`2612.01293v1`、`2612.02033v2`、`2612.02133v1`、`2612.02034v1`、`2612.01869v1`、`2612.01792v1`、`Zenodo:25205144`），均未出现对上述四篇或 `10.5281/zenodo.25012626` / `fq-char2-superpoly-chowla` 的引用。

## 二、本次新建核心专题文献卡

1. [Vojdanovski（Hexagon:2612.02033v2）：全阶普通 Chowla 相关性审读与未形式化核查](2026-vojdanovski-ordinary-chowla.md)（附 Pouly `2612.02133v1` 与 Hughes `arXiv:2612.15815v1` 对照）
2. [yong Li（Hexagon:2612.02050v1）：固定偶数目标的余因子投影与加权 Vaughan 下界](2026-yong-li-cofactor-projections.md)
3. [Shmalo（Zenodo:25167054 / 25166433）：$\sqrt{X}$ 中心截断 Möbius 除数和与素数对判据](2026-shmalo-central-divisor-criterion.md)
4. [Richard Xu（Zenodo:25208409）：Dirichlet GRH 下渐近小余因子 $N=p+aq$（$a\le N^{o(1)}$）渐近公式与 Lean 4 形式化](2026-xu-grh-small-cofactor-goldbach.md)
5. [Tianbao Zhou 等（Hexagon:2612.01454v1）：Dirichlet GRH 下二元哥德巴赫均方 $O_\varepsilon(X^{19/8+\varepsilon})$ 与例外集 $O_\varepsilon(X^{3/8+\varepsilon})$](2026-zhou-grh-goldbach-mean-square.md)
6. [Zeng Chunping（Hexagon:2612.02034v1）：Li–Liu 条件框架的四阶特征矩、逆参与率与对角代数消去](2026-zeng-fourth-moment-delocalization.md)
7. [Runbo Li（Hexagon:2612.01824v1）：多线性权大模算术级数素数分布（$10/19, 8/15, 13/24$ 及 $k$-线性极限）](2026-runbo-li-multilinear-large-moduli.md)
8. [Jasper Reichardt（Hexagon:2612.01708v1）：Maynard 筛改进 Pintz 奇偶定理至 $0<|d|\le 12$](2026-reichardt-pintz-parity-12.md)
9. [Chenshuo Chen（Zenodo:25205144）：大 $q$ 函数域粗糙 Möbius 最小因子带正部损失点态归零](2026-chen-fq-rough-mobius-strip.md)

## 三、其余同期高关注预印本速记（未单独立卡）

- **全局 $1+2$（全体偶数 $N\ge 4$）**：Nero Ziyu Li, Zihao Shen，[Zenodo:25186663](https://zenodo.org/records/25186663)（2026-12-14，*The global 1 + 2 Goldbach conjecture*）。作者主张在 Dirichlet GRH（引用公开形式化）与既有有限范围验证结合下，对所有偶数 $N\ge 4$ 证明 $N=p+q$ 或 $N=p+qr$（$q<r$），并给出加权一阶矩下界和 Lean 形式化仓库链接（未复现）。仅解决 $1+2$，不越过 $1+1$ 奇偶壁垒。
- **二元哥德巴赫小素数加数分布**：Wren Aquila，[Hexagon:2612.01859v1](https://hexagonmath.org/2612.01859)（2026-12-14，*Small prime summands in binary Goldbach representations*）。作者无条件主张对固定 $c>0$ 与 $r\ge 0$，$(X,2X]$ 中正比例偶数恰有 $r$ 个满足 $p\le c\log X\log\log X$ 的 Goldbach 表示，且无此类表示的下密度至少为 $\tfrac13 e^{-3c}+\tfrac23 e^{-3c/2}$；属平均偶数的统计下界。
- **小素数间隙上界推进至 168**：Zhao Song, Song Yue，[Hexagon:2612.01611v1](https://hexagonmath.org/2612.01611)（2026-12-13）与 Xinrui Li，[Hexagon:2612.01881v3](https://hexagonmath.org/2612.01881)（2026-12-14），均将 [旧基准 176](2026-song-yue-bounded-gaps-176.md) 压至 $168$。
- **四素数平方和与相关 Waring–Goldbach 进展**：Ben Green, Sarah Peluse，[arXiv:2612.18845v1](https://arxiv.org/abs/2612.18845)（2026-12-14 公告，*Sums of four squares of primes*），证明充分大 $N\equiv 4\pmod{24}$ 可表为四素数平方和；同题另有 Yuchen Ding, Huixi Li, Zhixin Liu, Yu-Chen Sun，[Hexagon:2612.01415v1](https://hexagonmath.org/2612.01415)（2026-12-12）与八素数立方和 [Hexagon:2612.01674v1](https://hexagonmath.org/2612.01674)（2026-12-13），以及 Jiamin Li, Shuai Zhai [Hexagon:2612.02121v2](https://hexagonmath.org/2612.02121)（2026-12-14，七素数立方和与四变量 Prachar）。
- **准 RH / 六次大筛修订**：Hejian Sang, Zhengze Zhou, Ran He，[arXiv:2610.17675v3](https://arxiv.org/abs/2610.17675) 与 [arXiv:2610.15291v3](https://arxiv.org/abs/2610.15291)（2026-12-11 修订，14 日公告）。
- **不采纳 / 低可信**：`Zenodo:25188280`（Hamzah Equation 系列）属非标准框架，不纳入依据；`arXiv:2612.16798v1`（Ebadi，宣称多区间突破 Pólya–Vinogradov 并条件解决 Hooley $R^*$）宣称极强且未经同行审验，暂不作证明输入。

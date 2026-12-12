# N4：复值单位圆伪装积性形变（`2608.26814`）与 $p$-进精度分级网络层上同调探索（2026-12-06）

> **一句话结论（先抛判词）**：两条与既有 251 条均正交的非筛法机制均被精确击穿——
> - **N4a（Tardy `2608.26814` ＋ 单位圆完全积性形变 $f_\theta(n)=e^{i\theta\Omega(n)}$）**：在 $\theta=\pi/2$ 处，$\operatorname{Im} R_N(\pi/2; w)$ **确实打破了 K2 符号对称并精确分离了 $P_1(+i)$ 与 $P_3(-i)$**（对 $w_{P_1\to P_3}$ 替换对手实现精确 $2W_1$ 分离，而裸 $\lambda$ 完全失明），且压破 $\nu,\nu_{\mathrm{rough}},\mathrm{nu\_rough\_bal},\mathrm{del01}$；但它仍被三道铁墙封死：**（1）精确 G5 推前等价** $R_N(\theta;\nu)-R_N(\theta;w_{\mathrm{true}})=R_N(\theta+\pi;w_{\mathrm{true}})$（粗糙版 $\operatorname{Im} R_N^{\mathrm{rough}}(\pi/2;w)\equiv W_1^{\mathrm{r}}(w)$ 直接退化为哥猜计数本身 `(d)`，全集版落入移位素数非伪装积性相关 `(e)/(f)`）；**（2）闸门 R（`rnd`）无条件完全隐身**（单位权下逐 seed 恒等，对数权下 40-seed `rnd` 中 `true` 的 $z$-score 全部落于 `[-0.08, +0.11]`）；**（3）解析支点与伪装障碍**（$\forall\theta\in(0,\pi]$ 均非伪装，$\theta\to 0$ 矩塌缩回 Type I，$\theta=\pi/2$ 的 $L(s,f_{\pi/2})=\zeta(s)^i G_{\pi/2}(s)$ 在 $s=1$ 与每个非平凡零点 $\rho$ 处均产生支点割线，且对移位素数仍归约至 Type II 墙 `(a)/(f)`）。Tardy 原文亦因五重硬障碍无法迁移至固定偶数反射 $N-p$。
> - **N4b（Ghrist–Ding `2511.00677` $p$-进精度分级网络层上同调 ＋ $p$-进超度量持续同调）**：在全部 8 模型与留出偶数上，精度分级同余和图 $G_N^{\mathrm{sum}}(q^k)$、哥猜缺陷秩-1 层 $\mathcal{F}_q^{\mathrm{def}}$（精确 SNF 算术条形码）、赋值等价图 $G_N^{\mathrm{val}}(q)$ 全部**严格退化为 Type I 模 $q^k$ 剩余类分布**（8 模型算术条形码 `{2:1}` 或 `{1:1, 2:(q-3)/2}` **100% 相同**；同时捕获并拆穿了包含单点边界素数 $p=q$ 时因 $N-q\in\mathbb{P}$ 引发 `infH0` 从 `1` 暴涨至 `202` 的假阳性陷阱）；加法超度量 $d_{\mathrm{ultra}}$ 因 $(N-p_1)-(N-p_2)=p_2-p_1$ 完全脱敏于 $N$（商尺度 Rook 图 $K_2\square K_4$ 在全 8 模型 $\times$ 4 留出点精确给出 $\beta_1=3$）；乘法超度量 $d_{\mathrm{mult}}$ 无条件满足强三角不等式 $\implies \beta_k\equiv 0\ (\forall k\ge 1)$，且对一切 $Q<N^{1/3}$ 满足**精确 $Q$-粗糙孤立定理**（$d_{\mathrm{mult}}$ 与非超度量加和版 $d_{\mathrm{mult,sum}}$ 的高维同调与非平凡条形码在 `true, nu_rough, nu_rough_bal, del01, rnd` 上 100% 一致；强推 $Q\ge N^{1/3}$ 即退化为 G6 完整证书 `(d)`）。

## 0. 信源、脚本与统一记号

- **精读文献**：
  1. Néo Tardy, *Two-point correlations of multiplicative functions with dense orbits*, `arXiv:2608.26814v1`（2026-08-27，全文 §1–§7 精读），文献卡见 2026-tardy-dense-orbit-multiplicative.md。
  2. Robert Ghrist & Cassie Ding, *Precision-Graded Cohomology and Arithmetic Persistence for Network Sheaves*, `arXiv:2511.00677`（摘要与核心理论框架：赋值滤过 $\mathbb{Z}_q\supseteq q\mathbb{Z}_q\supseteq\cdots$、Digit–SNF 字典、秩-1 层圈和乐定理；证据等级标注为文献摘要/二手框架 + 本文自主严格证明与 SNF 交叉核验）。

- **留出集验证脚本与存档**：
  - 结果 JSON：n4_complex_mult_sheaf_results.json。
  - **写死留出偶数集**：$N\in\{1002, 2310, 10002, 30030\}$；8 个标准模型（`true, nu, nu_rough, nu_rough_bal, del01, rnd, Af, Ar`，按 $\log p$ 加权于互素素数 $P_N:=\{p<N: p\in\mathbb{P}, (p,N)=1\}$，并同步保留单位权 $u(p)=w(p)/\log p$），外加 **40-seed `rnd` 集合**（闸门 R 分布）与定制 **$P_1\to P_3$ 质量守恒替换对手** `p1_to_p3`（清零哥猜对 $P_1$，将精确等质量 $W_1$ 转移至 $\Omega(N-p)=3$ 的反射素数上，验证 $r_w(N)=0$）。

## 1. N4a-1：Tardy（`arXiv:2608.26814v1`）原文机制精确解剖与单 $N$ 反射迁移障碍

**证据等级：文献（预印本未审稿，全文精读 §1–§7）＋纸面严格分析。**

### 1.1 原文真实定理与证明支柱（严格校对原文，不臆造）

设 $\overline{\mathcal{M}}$ 为像在单位圆 $\mathbb{T}$ 上稠密的完全积性函数族。定义两类例外对：
- $\mathcal{F}$：仅在单个素数 $p$ 上取无理旋转 $f(p)=e(\alpha),g(p)=e(\beta)$，其余素数全取 $1$（于是对一切 $n$ 必有 $f(n)=1$ 或 $g(n+1)=1$）；
- $\mathcal{G}$：$f(n)=g(n)=n^{it}$（$t\neq 0$，于是 $g(n+1)=f(n)+o(1)$）。

**原文核心结果**：
1. **Theorem 1.1（主定理）**：若 $f,g\in\overline{\mathcal{M}}$ 且 $\forall K\ge 1$ 有 $(f^K,g^K)\notin\mathcal{F}$，若存在 $z,w\in\mathbb{T},\varepsilon>0$ 使 $\mathcal{A}(x):=\{n\le x:|f(n)-z|,|g(n+1)-w|\le\varepsilon\}$ 的**下对数密度** $\underline{d}_{\mathrm{log}}(\mathcal{A})=0$，则必有 $K_1,K_2\in\mathbb{N},T\neq 0$ 使 $f^{K_1}(n)=g^{K_2}(n)=n^{iT}$。换言之，除非 $(f^{K_1},g^{K_2})\in\mathcal{F}\cup\mathcal{G}$，对任意非空开集 $U\subset\mathbb{T}^2$，点对 $(f(n),g(n+1))\in U$ 具有**正下对数密度**。
2. **推广与推论**：Remark 1.2 推广到固定线性型 $(f(an+b),g(cn+d))$（$ad-bc\neq 0$）；Corollaries 1.3, 1.4, 1.6, 1.7 依次证出 De Koninck–Kátai–Phong 猜想（$d_{\mathrm{log}}=0$ 及 Conj. 4）与双函数对数版 Wirsing 刚性。
3. **Proposition 1.5（最优性边界）**：将 $\underline{d}_{\mathrm{log}}$ 换成下自然密度 $\underline{d}$ 时结论**为假**（沿用 Klurman–Mangerel–Teräväinen [9, Prop. 1.3] 跨尺度振荡构造 $f(p)=p^{is_{m+1}}$）。

**关键事实核查（关于“熵递减”在原文中的真实角色）**：
- Tardy 原文内部**并没有构建新的熵递减或扩张论证**，亦明确指出其证明避开了 Klurman–Mangerel（2020 [11]）所需的 Szemerédi 定理（Remark 1.1）。
- 熵递减仅通过引用 **Tao（2016 [15, Theorem 1.3]）** 作为现成黑箱 **Lemma 2.5** 进入：若 $g$ 是 $(A,x)$-非伪装的，则对固定 $a_2Q_1-a_1Q_2\neq 0$ 有
  $$\left|\frac{1}{\log x}\sum_{n\le x}\frac{f(Q_1 n+a_1)g(Q_2 n+a_2)}{n}\right|\le\varepsilon.$$
- 原文真正的四大支柱为：
  1. **圆弧 Dirichlet 核展开（Lemma 2.1）**：将 $\mathbf{1}_{B_\varepsilon(z)}(u)$ 展开为截断 Fourier 级数 $\sum_{|a|\le X}\frac{\sin(2\pi a\varepsilon)}{\pi a}(u/z)^a + O((\delta X)^{-1})$；
  2. **非伪装幂次与集中不等式（§2，Lemmas 2.3, 2.5, 2.6, 2.7）**：Lemma 2.6（借 Vinogradov–Korobov 零点自由区与伪装距离第二三角不等式）证伪装函数 $f\sim hn^{it}$（$h^k=\widetilde{\chi}$ 极小）的所有 $k\nmid m$ 幂次均一致 $(A,x)$-非伪装；Lemma 2.7（KMPT [12] 乘性 Turán–Kubilius）在含 $q\prod_{p\le y}p$ 公差的等差数列上将伪装函数集中在 $\chi(a)(Qn)^{it}\exp(F(Q,Y))$ 附近；
  3. **归约至双伪伪装（§4，Prop. 4.1 & Thm. 4.3）**：若双非伪，抽屉原理结合 Lemma 4.2（Klurman–Mangerel [11, Prop. 2.2]，基于 Tao 2016）立得矛盾；若一伪一非伪，取旋转等差数列 $n_\ell=W_2W_1(W_1\ell+1)$（借稠密轨道取素数幂 $W_2=p^n$ 旋相位）＋Lemma 2.5/2.3 逼出 $S_j\gg\varepsilon^2$ 矛盾；
  4. **双伪伪装素数幂双旋构造（§5，Prop. 5.1, 5.3）**：构造 $n_\ell=W(2W\ell+r)$（$(t_1,t_2)\neq(0,0)$）或 $n_\ell=2p_1^{m_1}(2Wp_2^{m_2}\ell+r)$（$t_1=t_2=0$），用素数幂 $p_1^{m_1},p_2^{m_2}$ 独立将 $(f(n_\ell),g(n_\ell+1))$ 旋入目标圆弧，再用 Lemma 2.5/2.6 消去 $k_1\nmid a$ 或 $k_2\nmid b$ 谐波，最后由 Weyl 等分布（Lemma 3.2/3.3）得下界 $\gg \varepsilon^2/W'$。

### 1.2 迁移至单个固定偶数反射 $N-p$ 的五重硬障碍（纸面严格）

1. **无界对数平均 vs 固定有限反射上界**：Tao 黑箱 Lemma 2.5 必须在固定移位 $(Q_1,a_1,Q_2,a_2)$ 下令 $x\to\infty$，依靠对数测度 $\frac{1}{n}$ 在乘法伸缩 $n\mapsto pn$ 下的渐近不变性（熵递减核心）。在单偶数反射 $(n, N-n)$ 中，移位量就是范围上界 $N$，无法令 $x\to\infty$；且 $n\mapsto pn$ 将 $N-n$ 变为 $N-pn\neq p(N-n)$，破坏反射耦合（仅 $N\mapsto pN$ 保反射，但这改变了 $N$）。
2. **素数幂旋转 $W_2=p_1^{m_1}$ 直接摧毁素性与粗糙性**：Prop. 4.1/5.1/5.3 的核心引擎是在等差数列中强制注入极大素数幂因子 $p_1^{m_1}\mid n_\ell$ 与 $p_2^{m_2}\mid(n_\ell+1)$ 来旋转相位。而在哥猜或粗糙目标 $P^-(n),P^-(N-n)>N^{1/3}$ 中，任何小素因子整除都直接令样本跌出素数/粗糙支撑！
3. **有限阶目标不满足稠密轨道假设**：对哥猜最具吸引力的 $\theta=\pi/2$（取 $\mu_4=\{\pm 1,\pm i\}$）与 $\theta=\pi$（$\lambda$ 取 $\mu_2=\{\pm 1\}$），像集为有限群，不在 $\overline{\mathcal{M}}$ 中。
4. **密度尺度相差 $(\log N)^2$ 吞噬目标**：即便对无理相位 $\theta/\pi\notin\mathbb{Q}$ 假定全整数上的反射两点相消成立，其 $o(1)$ 对数/自然密度误差仍远大于哥德巴赫素数对的 $\Theta((\log N)^{-2})$ 密度；粗糙截断函数 $f_{\theta,N^{1/3}}(n)=\mathbf{1}_{P^-(n)>N^{1/3}}e^{i\theta\Omega(n)}$ 在 $1-O(1/\log N)$ 比例整数上恒为零，无法逃出 $o(1)$ 误差吞噬。
5. **非伪装不改变移位素数相关性本质**：见 §2.3，对一切 $\theta\in(0,\pi]$，$f_\theta(n)=e^{i\theta\Omega(n)}$ 均严格非伪装，在单 $N$ 素数支撑上完全落回移位素数乘性相关障碍。

## 2. N4a-2：连续单位圆完全积性形变 $f_\theta(n)=e^{i\theta\Omega(n)}$ 的反向发明与无情击穿

**证据等级：纸面严格定理＋留出集数值验证（全部恒等式 `assert < 1e-8` 通过）。**

### 2.1 定义与精确分离机制（$\theta=\pi/2$ 打破 K2 并分离 $P_1\leftrightarrow P_3$）

对 $\theta\in(0,\pi]$ 与任意支撑在互素素数 $P_N$ 上的权 $w(p)$，定义全集与 $N^{1/3}$-粗糙复相位反射和：
$$R_N(\theta; w):=\sum_{p\in P_N} w(p)\,e^{i\theta\Omega(N-p)},\qquad R_N^{\mathrm{rough}}(\theta; w):=\sum_{\substack{p\in P_N\\ P^-(N-p)>N^{1/3}}} w(p)\,e^{i\theta\Omega(N-p)}.$$
记真素数按反射素因子重数 $\Omega(N-p)=k$ 的分块总权为 $W_k:=\sum_{p\in P_N,\Omega(N-p)=k} w_{\mathrm{true}}(p)$，粗糙分块总权为 $W_k^{\mathrm{r}}:=\sum_{p\in P_N, P^-(N-p)>N^{1/3},\Omega(N-p)=k} w_{\mathrm{true}}(p)$。因 $P^-(m)>N^{1/3}$ 且 $m<N$ 强制 $\Omega(m)\in\{1,2\}$，恒有 $W_k^{\mathrm{r}}=0\ (\forall k\ge 3)$，且 $W_1^{\mathrm{r}}$ 与完整哥猜权 $W_1$ 至多差 $O(N^{1/3})$ 个微小素数项。

**正面收获（它确实绕开了什么）**：
- $R_N(\theta;w)$ 是权 $w$ 的线性复泛函而非 $\lambda$ 的二次型，不受 **K2 符号对称**（$\lambda\mapsto -\lambda$）约束；
- 在 $\theta=\pi/2$ 处，$e^{i\frac{\pi}{2}\cdot 1}=+i$、$e^{i\frac{\pi}{2}\cdot 2}=-1$、$e^{i\frac{\pi}{2}\cdot 3}=-i$，故
  $$\operatorname{Im} R_N(\pi/2; w_{\mathrm{true}}) = W_1 - W_3 + W_5 - W_7 + \cdots,\qquad \operatorname{Re} R_N(\pi/2; w_{\mathrm{true}}) = -W_2 + W_4 - W_6 + \cdots.$$
  对 $P_1\to P_3$ 质量守恒替换对手 $w_{P_1\to P_3}$（清零 $W_1$、将精确质量 $+W_1$ 加到 $W_3$ 上，$r_w(N)=0$）：
  - **裸 Liouville $\lambda$（$\theta=\pi$）完全失明**：$R_N(\pi; w_{P_1\to P_3}) \equiv R_N(\pi; w_{\mathrm{true}})$（因 $\lambda(P_1)=\lambda(P_3)=-1$）；
  - **$\theta=\pi/2$ 虚部实现双倍强分离**：$\operatorname{Im} R_N(\pi/2; w_{\mathrm{true}}) - \operatorname{Im} R_N(\pi/2; w_{P_1\to P_3}) \equiv 2 W_1$（为 `del01` 差值的 2 倍，脚本对全 4 留出点精确 `assert` 通过，如 $N=30030$：`true` `+16033.18` vs `p1_to_p3` `-17538.40`，差 `33571.58 = 2*16785.79`）。

### 2.2 精确解析公式总表（全部对手与两道直接判死墙）

下表给出 $R_N(\theta; w)$ 与 $R_N^{\mathrm{rough}}(\theta; w)$ 在全部对手模型上的**无近似精确解析公式**（全部在 `n4_complex_mult_sheaf_check.py` 中逐点 `assert` 核验）：

| 模型 $w$ | 全集 $R_N(\theta; w)$ 精确公式 | $\theta=\pi/2$ 全集 $(\operatorname{Re},\operatorname{Im})$ | $\theta=\pi/2$ 粗糙版 $(\operatorname{Re},\operatorname{Im})$ | 判死归因 |
|---|---|---|---|---|
| `true` | $\sum_{k\ge 1} W_k e^{ik\theta}$ | $(\sum (-1)^m W_{2m},\ \sum (-1)^m W_{2m+1})$ | $(-W_2^{\mathrm{r}},\ +W_1^{\mathrm{r}})$ | 目标 |
| $\nu$（母对手） | $2\sum_{m\ge 1} W_{2m} e^{2im\theta} = R_N(\theta;w_{\mathrm{true}})+R_N(\theta+\pi;w_{\mathrm{true}})$ | $(2\operatorname{Re}_{\mathrm{true}},\ \mathbf{0})$ | $(-2W_2^{\mathrm{r}},\ \mathbf{0})$ | 精确 G5 推前 `(e)/(f)` |
| $\nu_{\mathrm{rough}}(N^{1/3})$ | $R_N(\theta;w_{\mathrm{true}}) - W_1 e^{i\theta} + W_2^{\mathrm{r}} e^{2i\theta}$ | $(\operatorname{Re}_{\mathrm{true}}-W_2^{\mathrm{r}},\ \operatorname{Im}_{\mathrm{true}}-W_1)$ | $(-2W_2^{\mathrm{r}},\ \mathbf{0})$ | 粗糙版直接是 $W_1^{\mathrm{r}}$ `(d)` |
| `nu_rough_bal` | $R_N(\theta;w_{\mathrm{true}}) + W_1(e^{2i\theta}-e^{i\theta})$ | $(\operatorname{Re}_{\mathrm{true}}-W_1,\ \operatorname{Im}_{\mathrm{true}}-W_1)$ | $(-(W_2^{\mathrm{r}}+W_1),\ \mathbf{0})$ | 同上 |
| `del01` | $R_N(\theta;w_{\mathrm{true}}) - W_1 e^{i\theta}$ | $(\operatorname{Re}_{\mathrm{true}},\ \operatorname{Im}_{\mathrm{true}}-W_1)$ | $(-W_2^{\mathrm{r}},\ \mathbf{0})$ | 同上 |
| `p1_to_p3` | $R_N(\theta;w_{\mathrm{true}}) + W_1(e^{3i\theta}-e^{i\theta})$ | $(\operatorname{Re}_{\mathrm{true}},\ \operatorname{Im}_{\mathrm{true}}-2W_1)$ | $(-W_2^{\mathrm{r}},\ \mathbf{0})$ | 裸 $\lambda$ 盲；仍过不了闸门 R |
| **闸门 R `rnd`** | 单位权 $u_{\mathrm{rnd}}$：**逐 seed 恒等于 `true`**（除至多 $p=N/2$）；对数权 $\mathbb{E}[R_N(\theta;w_{\mathrm{rnd}})]=R_N(\theta;w_{\mathrm{true}})$，$\mathrm{std}=O(\sqrt{N}/\log N)$ | **与 `true` 期望恒等**（40-seed `true_z` $\in[-0.06,+0.08]$） | **与 `true` 期望恒等**（40-seed `true_z` $\in[-0.05,+0.11]$） | **无条件死于闸门 R！** |

**两道精确结构死亡定理（纸面严格）**：

1. **定理 N4a-1（G5 推前与重述塌缩）**：对任意 $\theta\in\mathbb{R}$ 与任意导数阶 $k\ge 0$，恒有精确恒等式
   $$\frac{\partial^k}{\partial\theta^k} R_N(\theta; \nu) - \frac{\partial^k}{\partial\theta^k} R_N(\theta; w_{\mathrm{true}}) = \frac{\partial^k}{\partial\theta^k} R_N(\theta+\pi; w_{\mathrm{true}}) = i^k \sum_{p\in P_N} w_{\mathrm{true}}(p)\,\Omega(N-p)^k\,\lambda(N-p)\,e^{i\theta\Omega(N-p)}.$$
   - 对全集 $\theta=\pi/2$：因 $\operatorname{Im} R_N(\pi/2;\nu)\equiv 0$，给出 $\operatorname{Im} R_N(\pi/2; w_{\mathrm{true}})$ 的非零下界**100% 精确等价于**在 $o(N/\log N)$ 误差内估计移位素数非伪装乘性相关 $\sum_{p\in P_N} w_{\mathrm{true}}(p)\sin(\frac{\pi}{2}\Omega(N-p))$，落入 **G5 推前 `(e)` 与移位二元 Chowla `(f)`**；
   - 对粗糙版 $\theta=\pi/2$：$\operatorname{Im} R_N^{\mathrm{rough}}(\pi/2; w) \equiv W_1^{\mathrm{r}}(w)$ **逐点恒等于哥德巴赫素数对计数本身**，落入塌缩清单 **`(d)`**。

2. **定理 N4a-2（闸门 R 无条件完全隐身）**：对任意 $\theta\in[0,2\pi)$、任意阶导数 $k\ge 0$、全集或粗糙版，泛函 $L(w):=\sum_{p\in P_N} w(p)\Phi(\Omega(N-p))$ 在每个哥猜对 $\{p,q\}$（$p+q=N,p<q$）的两端取值相同（$\Omega(N-p)=\Omega(q)=1=\Omega(p)=\Omega(N-q)$）。故在零对对手 `rnd` 上：
   - 单位权下 $L(u_{\mathrm{rnd}}) \equiv L(u_{\mathrm{true}})$（除可能单点 $p=N/2$，脚本 40-seed 精确 `assert < 1e-9` 通过）；
   - $\log p$ 权下 $\mathbb{E}[L(w_{\mathrm{rnd}})] = L(w_{\mathrm{true}}) - \mathbf{1}_{N/2\in\mathbb{P}}(\log\frac{N}{2})\Phi(1)$，方差 $\operatorname{Var}(L(w_{\mathrm{rnd}})) = |\Phi(1)|^2\sum_{p<N/2, p,N-p\in\mathbb{P}}(\log(N-p)-\log p)^2 \ll \frac{N}{(\log N)^2}$，标准差仅 $O(\sqrt{N}/\log N)$，比信号 $W_1\asymp N/\log N$ 小整整 $N^{-1/2}$ 倍！
   - 推论：**即便拥有神谕同时给出所有 $\theta\in[0,2\pi)$ 上 $R_N(\theta;w)$ 与 $R_N^{\mathrm{rough}}(\theta;w)$ 的精确值，也无法以任何显著性将 `true` 与零哥猜对的 `rnd` 区分**！

### 2.3 伪装距离、$\theta\to 0$ 微扰塌缩与 $L(s,f_{\pi/2})\approx\zeta(s)^i$ 支点割线障碍（纸面严格）

1. **伪装距离 $\mathbb{D}(f_\theta,\chi n^{it}; x)$ 的精确计算与 $\theta=\pi/2$ 临界相变**：
   对任意 $\theta\in(0,\pi]$、特征 $\chi\pmod q$ 与 $|t|\le x^A$：
   $$\mathbb{D}^2(f_\theta, 1; x) = (1-\cos\theta)\sum_{p\le x}\frac{1}{p} = (1-\cos\theta)\log\log x + O(1),$$
   $$\mathbb{D}^2(f_\theta, \chi n^{it}; x) = \log\log x + O(\log\log(q(|t|+2)))\qquad (\chi\neq\chi_0\text{ 或 }(\log x)^{-1}\ll |t|\le x^A).$$
   因此对**一切固定 $\theta\in(0,\pi]$**，$f_\theta$ 均严格**非伪装**（$\mathbb{D}(f_\theta,\chi n^{it};\infty)=\infty$），改变 $\theta\neq\pi$ 并不会带来伪装意义下的解析可算性。但 $\theta=\pi/2$ 构成精确的**振幅相变临界点**：由移位素数 Selberg–Delange 启发式（精确局部欧拉因子见下文），主项振幅为
   $$|R_N(\theta; w_{\mathrm{true}})| \asymp N(\log N)^{\cos\theta - 1}.$$
   - $\theta\in(0,\pi/2)$（$\cos\theta>0$）：主项 $\gg N/\log N\asymp W_1$，$\nu_{\mathrm{rough}}$ 的扰动 $-W_1 e^{i\theta}+W_2^{\mathrm{r}}e^{2i\theta}=O(N/\log N)$ 相对主项以 $(\log N)^{-\cos\theta}\to 0$ 衰减被淹没；
   - $\theta=\pi/2$（$\cos\theta=0$）：主项振幅 $\Theta(N/\log N)$ 恰好与哥猜 $W_1\asymp N/\log N$ 同阶，且带慢振荡相位 $e^{i\log\log N}$；
   - $\theta\in(\pi/2,\pi]$（$\cos\theta<0$）：真素数主项 $o(N/\log N)$，反被 $\nu_{\mathrm{rough}}$ 的 $\Theta(N/\log N)$ 扰动主导（与 $\theta=\pi$ 的 Liouville 相同）。

2. **$\theta\to 0$ 微扰展开（$\Omega(N-p)^k$ 阶矩）塌缩回 Type I / 除数和**：
   $\left.(-i)^k\partial_\theta^k R_N(\theta;w)\right|_{\theta=0}=\sum_{p\in P_N} w(p)\Omega(N-p)^k$。对任意固定 $k\ge 1$，主项由小素数幂 $q^a\le N^{1/2-\varepsilon}$ 的 Type I 算术级数和（Bombieri–Vinogradov / Kubilius 模型）决定，量级为 $N(\log\log N)^k$；而哥猜 $P_1$ 与粗糙半素数 $P_2^{\mathrm{r}}$ 替换引起的变动仅 $O_k(N/\log N)$，渐近相对差异为 $\Theta((\log N)^{-1}(\log\log N)^{-k})\to 0$。
   - **有限 $N$ 诚实注记**：在留出集 $N\le 30030$ 上，因 $\log\log N\approx 2.33$ 很小且素数阶乘 $2310,30030$ 的奇异级数 $\mathfrak{S}(N)$ 极大，有限尺度的 $W_1/M_{\mathrm{true}}$ 暂时偏高（如 $N=1002\to 10002$ 非素数阶乘对比，相对差已从 $+26.69\%$ 降至 $+16.75\%$），且即便在 $N=30030$ 上闸门 R `rnd`（`1.46154`）与 `true`（`1.46076`）也已完全混同。

3. **$\theta=\pi/2$ 的 Dirichlet 级数支点割线障碍与 Perron/Mellin 分析**：
   $$L(s, f_\theta) = \prod_p \left(1 - \frac{e^{i\theta}}{p^s}\right)^{-1} = \zeta(s)^{e^{i\theta}}\, G_\theta(s),$$
   其中 $G_\theta(s)=\prod_p(1-e^{i\theta}p^{-s})^{-1}(1-p^{-s})^{e^{i\theta}}$ 在 $\operatorname{Re}(s)>1/2$ 全纯非零。与 $\theta=\pi$（$L(s,\lambda)=\zeta(2s)/\zeta(s)$ 为亚纯函数）相比，$\theta=\pi/2$（$e^{i\theta}=i$）解析性质**更差而非更好**：
   - 在 $s=1$ 处 $(s-1)^{-i}$ 为**复幂支点**而非极点，Perron 积分必须绕割线 $(-\infty,1]$ 走 Hankel 围道，给出整数和 $\sum_{n\le x}f_{\pi/2}(n)\sim \frac{G_{\pi/2}(1)}{\Gamma(i)}x(\log x)^{i-1}$；
   - 在 $\zeta(s)$（及扭转 $L(s,\chi)$）的**每一个非平凡零点 $\rho$ 处**，$\zeta(s)^i\sim (c_\rho(s-\rho))^i$ 均形成独立支点割线，破坏亚纯留数计算；
   - **致命关隘**：上述 Selberg–Delange 围道只处理全整数或算术级数 $n\equiv N\pmod d$ 上的 $f_\theta(n)$（其移位素数启发式主项为 $R_N(\theta;w_{\mathrm{true}})\sim \frac{N(\log N)^{z-1}}{\Gamma(z)}\prod_{q\mid N}\frac{q}{q-1}(1-\frac{1}{q})^z\prod_{q\nmid N}\frac{q(q^2-2q+z)}{(q-1)^2(q-z)}(1-\frac{1}{q})^z$，$z=e^{i\theta}$；在 $z=0$ 精确还原 Hardy–Littlewood 奇异级数 $\mathfrak{S}(N)$，脚本中对 $N=30030,\theta=\pi/2$ 预测 $\operatorname{Im}=15500.1$ vs 实测 `16033.2`）。一旦通过 Vaughan/Heath-Brown 恒等式展开 $\Lambda(p)$ 计算单偶数 $R_N(\theta;w_{\mathrm{true}})$，必须控制误差达 $o(N/\log N)$，其双线性 Type II 项 $\sum_{m,k} a_m b_k f_\theta(N-mk)$ 与 $\lambda$ 的 Type II 墙 **`(a)/(f)` 难度完全等同**；而所有仅靠 Type I 算术级数的近似无法区分 `true` 与 $\nu,\nu_{\mathrm{rough}},\mathrm{rnd}$。

## 3. N4b：$p$-进精度分级网络层上同调（Ghrist–Ding `2511.00677`）与超度量持续同调

**证据等级：纸面严格定理＋精确 SNF / $\mathbb{F}_2$ 同调验证（在 $N=1002$ 上通过暴力 $\mathbb{Z}/q^k\mathbb{Z}$ 矩阵消元与未坍缩 VR 复形双重 `assert` 交叉认证）。**

### 3.1 (i) 精度分级网络层上同调（$G_N^{\mathrm{sum}}(q^k)$、哥猜缺陷秩-1 层 $\mathcal{F}_q^{\mathrm{def}}$、$G_N^{\mathrm{val}}(q)$）

固定奇素数 $q$ 与模型激活顶点集 $V_w:=\operatorname{supp}(w)\subseteq P_N$（以及整权模型 $u(p)\in\{0,1,2\}$ 的多重集版本 $V_w^{\mathrm{multi}}$）。将 $V_w\setminus\{q\}$ 按模 $q^k$ 互素剩余类划分为 $C_a:=\{p\in V_w\setminus\{q\}: p\equiv a\pmod{q^k}\}$。

1. **定理 N4b-1（同余和图 $G_N^{\mathrm{sum}}(q^k)$ 常值层 Type I 精确分解）**：
   边定义为 $p_1+p_2\equiv N\pmod{q^k}$ 时，$G_N^{\mathrm{sum}}(q^k)$ 严格分解为互不相交的完全二分图与完全图：
   $$G_N^{\mathrm{sum}}(q^k) = \Big(\bigsqcup_{\substack{\{a,N-a\}\subset(\mathbb{Z}/q^k\mathbb{Z})^\times\\ a\not\equiv N-a}} K_{|C_a|,|C_{N-a}|}\Big)\;\sqcup\; \big(\mathbf{1}_{q\nmid N}\,K_{|C_{N/2}|}\big)\;\sqcup\; \big(\mathbf{1}_{q\nmid N}\,|C_N|\text{ 个孤立点}\big).$$
   因此，在任意精度 $k\ge 1$ 上，常值层的上同调维数 $\dim H^0 = \beta_0$ 与 $\dim H^1 = |E|-|V|+\beta_0$ **100% 是 Type I 剩余类计数 $\{|C_a|\}$ 的显式初等函数**！
   - 当 $q\mid N$ 时，无 $C_{N/2}$ 也无 $C_N$，只要所有剩余类非空，必有 $\dim H^0(G_N^{\mathrm{sum}}(q^k)) \equiv \frac{\varphi(q^k)}{2}$（$q=3,k=1,2$ 恒为 $1, 3$；全 8 模型 100% 相同）；多重集版本下 $H^1/(V^2/4)\approx 0.998$ 在 `true, nu, nu_rough, rnd, Af, Ar` 上完全混同。

2. **定理 N4b-2（Ghrist–Ding 哥猜缺陷秩-1 层 $\mathcal{F}_q^{\mathrm{def}}$ 精确 SNF 条形码定理）**：
   在基础图 $G_N^{\mathrm{sum}}(q)$ 上定义 $\mathbb{Z}_q$-秩-1 胞腔层 $\mathcal{F}_q^{\mathrm{def}}$：顶点茎与边茎均为 $\mathbb{Z}_q$，边 $e=(p_1,p_2)$（$p_1+p_2\equiv N\pmod q$）上的上边缘映射为
   $$(\delta x)_e := \big(1 + (p_1 + p_2 - N)\big)\, x_{\mathrm{target}} - x_{\mathrm{source}} \in \mathbb{Z}_q.$$
   此构造的动机极具吸引力：$1+(p_1+p_2-N)\in 1+q\mathbb{Z}_q\subset\mathbb{Z}_q^\times$ 恒为 $q$-进单位，且**精确等于 $1$ 当且仅当 $p_1+p_2=N$ 为真哥猜对**！然而由 Ghrist–Ding 秩-1 和乐字典，沿任意连通分量 $C$ 的生成树 $T$ 作可逆对角规范变换，其 $\mathbb{Z}_q$-Smith 标准型精确为 $\operatorname{SNF}(\delta_C)=\operatorname{diag}(1,\dots,1,\, q^{a(C)})$，其中挠条形码长度 $a(C)=\min_{e\notin T} v_q(\operatorname{hol}(e)-1)$。精确代数计算导出：
   - **二分分量 $K_{|C_a|,|C_{N-a}|}$（统一由 $C_a\to C_{N-a}$ 定向）**：任意 4-圈 $(p_1,p_2,p_3,p_4)$ 的和乐满足
     $$(1+A)(1+B) - (1+C)(1+D) = -(p_3 - p_1)(p_4 - p_2),$$
     线性项精确抵消（**且结果完全不依赖 $N$！**）。只要 $C_a, C_{N-a}$ 各自占据至少 2 个模 $q^2$ 剩余类，必有 $a(C) \equiv \mathbf{2}$！（若改按 `min -> max` 定向，则当两类大小交错时线性项不再抵消，恒得 $a(C)\equiv \mathbf{1}$。）
   - **自共轭团 $K_{|C_{N/2}|}$（$q\nmid N$）**：任意 3-圈 $(p_1,p_2,p_3)$ 的线性缺陷为 $(p_1+p_2-N)+(p_2+p_3-N)-(p_1+p_3-N)=2p_2-N$，只要存在 $p_2\not\equiv N/2\pmod{q^2}$，必有 $a(C) \equiv \mathbf{1}$！
   - **推论**：对所有充分大 $N$ 及**全部 8 模型**，$\mathcal{F}_q^{\mathrm{def}}$ 的算术挠条形码恒定为：
     - $q\mid N$：`{2: (q-1)/2}`（如 $q=3$ 恒为 `{2: 1}`，$\log_3|H^0_k|=[1,2,2]$）；
     - $q\nmid N$：`{1: 1, 2: (q-3)/2}`（如 $q=5$ 恒为 `{1:1,2:1}`，$q=13$ 恒为 `{1:1,2:5}`，$q=17$ 恒为 `{1:1,2:7}`），而 $\log_q|H^0_k|$ 的全部差异仅源于孤立类 $|C_N|=\#\{p\in V_w\setminus\{q\}: p\equiv N\pmod q\}$（纯 Type I 计数，在无微小哥猜对 $N-q\in\mathbb{P}$ 时，`true, nu_rough, nu_rough_bal, del01, rnd` **逐位相等**，如 $N=10002,q=5$ 全为 `[309,617,924]`）！

3. **重要自审发现——单点边界素数 $p=q$ 假阳性陷阱**：
   若不排除单个素数 $p=q$（$q\nmid N$），则 $p=q$ 是 $a\equiv 0\pmod q$ 类的唯一顶点，在 `true` 中与 $C_N$ 构成星图树 $K_{1,|C_N|}$（贡献 `infH0 = 1`）。一旦恰巧 $N-q\in\mathbb{P}$（如 $N=1002,q=5\Rightarrow 997\in\mathbb{P}$；$N=30030,q=17\Rightarrow 30013\in\mathbb{P}$），零对对手删除 $p=q$ 这一**单点**就会把星图打散成 $|C_N|$ 个孤立点，使 `infH0` 从 `1` 暴涨至 `202`（看似强分离）！对照 $N=10002,q=5$（$10002-5=9997=13\times 769$ 为合数）时，`true, nu, nu_rough, nu_rough_bal, del01, rnd, Ar` 全部给出 `infH0 = 1`，立刻拆穿该假阳性。

4. **赋值等价图 $G_N^{\mathrm{val}}(q)$**：
   “$v_q(N-p_1)=v_q(N-p_2)$”是等价关系，故 $G_N^{\mathrm{val}}(q)=\bigsqcup_{r\ge 0} K_{m_r}$ 为团的直和，其中 $m_r=|\{p\in V_w: v_q(N-p)=r\}|$。当 $q\mid N$ 时全落入 $r=0$ 单个完全图；当 $q\nmid N$ 时 $m_r$（$r\ge 1$）是纯 Type I 计数 $p\equiv N\pmod{q^r}, p\not\equiv N\pmod{q^{r+1}}$，且所有 $>q$ 的哥猜素数与 $N^{1/3}$-粗糙半素数均满足 $v_q(N-p)=0$（全在 $r=0$ 团内），故 `nu_rough, nu_rough_bal, del01, rnd` 的 $m_r\ (r\ge 1)$ 与 `true` 完全一致（至多差单点 $N-p=q$）。

### 3.2 (ii) $p$-进超度量距离持续同调（$\beta_0, \beta_1$）的三条精确死亡定理

1. **定理 N4b-3（加法多素数距离 $d_{\mathrm{ultra}}$ 退化与 Rook 图定理）**：
   因 $(N-p_1)-(N-p_2)=p_2-p_1$，加法距离 $d_{\mathrm{ultra}}(p_1,p_2)=\sum_{q\le Q} w_q|(N-p_1)-(N-p_2)|_q = \sum_{q\le Q} w_q|p_2-p_1|_q$ **完全独立于目标偶数 $N$**。取 $Q=\{3,5\}, w_3=w_5=1$，在商尺度 $\varepsilon=1.5\in(4/3,2)$ 上，同模 15 剩余类经强形变收缩坍缩为单点，VR 复形精确同伦等价于 Rook 图 $K_2\square K_4$ 的团复形（即完全二分图 $K_{2,4}$），故只要 8 个互素剩余类全非空，**恒有精确 $\beta_0=1,\ \beta_1=(2-1)(4-1)=3$**（脚本在全部 4 留出点 $\times$ 8 模型 = 32/32 上零例外测得 $\beta_1=3$）。

2. **定理 N4b-4（乘法超度量 $d_{\mathrm{mult}}$ 高维同调恒零与 Type I 归约）**：
   设 $d_{\mathrm{mult}}(p_1,p_2):=\max_{q\in\mathcal{Q}} q^{-\min(v_q(N-p_1),v_q(N-p_2))}$（$p_1\neq p_2$，$d(p,p)=0$）。
   - **恒等退化**：若存在 $q\in\mathcal{Q}$ 整除 $N$（特别是 $2\in\mathcal{Q}$），则对一切 $p\in P_N$ 有 $v_q(N-p)=0\implies d_{\mathrm{mult}}(p_1,p_2)\equiv 1$ 平凡；
   - **强三角不等式与 $\beta_k\equiv 0$**：因对任意三实数恒有 $\min(a,c)\ge\min(\min(a,b),\min(b,c))$，故 $d_{\mathrm{mult}}$ 是**严格超度量**。在任意超度量空间中，$d(x,y)\le\varepsilon$ 是等价关系，VR 复形恒为若干满单形的直和，从而无条件成立
     $$\beta_k\big(\mathrm{VR}(V_w, d_{\mathrm{mult}}, \varepsilon)\big) \equiv 0\qquad (\forall k\ge 1,\ \forall\varepsilon\ge 0)!$$
   - **0 维条形码即 Type I 算术级数计数**：对任意 $\varepsilon\in(0,1)$，令 $M(\varepsilon):=\prod_{q\in\mathcal{Q}} q^{\max(0,\lceil -\log_q\varepsilon\rceil)}$，则 $d_{\mathrm{mult}}(p_1,p_2)\le\varepsilon \iff M(\varepsilon)\mid(N-p_1)$ 且 $M(\varepsilon)\mid(N-p_2)$。故 $S(\varepsilon):=\{p\in V_w: p\equiv N\pmod{M(\varepsilon)}\}$ 构成单个满单形、其余点全孤立，$\beta_0(\varepsilon)=|V_w|-\max(|S(\varepsilon)|-1,0)$ **100% 等价于 Type I 计数 $|S(\varepsilon)|$**。

3. **定理 N4b-5（精确 $Q$-粗糙孤立定理——覆盖非超度量加和版 $d_{\mathrm{mult,sum}}$ 与 G6 死界）**：
   对任意截断 $Q<N^{1/3}$ 及 $\mathcal{Q}=\{q\le Q: q\nmid N\}$，考察允许 $\beta_1>0$ 的加和距离 $d_{\mathrm{mult,sum}}(p_1,p_2):=\sum_{q\in\mathcal{Q}} w_q q^{-\min(v_q(N-p_1),v_q(N-p_2))}$（最大距离 $d_{\max}:=\sum w_q$）。所有满足 $N-p>Q$ 的哥猜素数与所有 $N^{1/3}$-粗糙半素数 $P_2^{\mathrm{r}}$ 均落于零赋值向量子集 $V_{\mathbf{0}}:=\{p:\forall q\in\mathcal{Q}, v_q(N-p)=0\}$，对任意 $p\in V_{\mathbf{0}}$ 与任意 $p'\neq p$ 恒有 $d_{\mathrm{mult,sum}}(p,p')=d_{\max}$。因此：
   - 对一切 $\varepsilon<d_{\max}$，$V_{\mathbf{0}}$ 中所有顶点 **100% 孤立**；在不含微小哥猜对 $N-p\in\mathcal{Q}$ 时，非零点云 $V_w\setminus V_{\mathbf{0}}$ 在 `true, nu_rough, nu_rough_bal, del01, rnd` 上**逐点相同**，故所有 $k\ge 1$ 维持续同调群 $H_k$ 及所有 $\varepsilon<d_{\max}$ 的非平凡 0 维条形码在五者上 **100% 精确相等**！
   - 若强行将素数截断推至 $Q\ge N^{1/3}$（甚至 $Q=N$）以拆开 $V_{\mathbf{0}}$，则计算 $v_q(N-p)$（$q\le Q$）等价于对每个 $N-p$ 做直至 $N^{1/3}$ 的完整素因子分解（即逐点判定 $N-p$ 素性），直接退化为 **G6 完整证书（塌缩类 `(d)`）**！

## 4. 留出集数值核验汇总与四陷阱 / 闸门总审表

### 4.1 N4a 核心数值表（$\theta=\pi/2$ 与 $\theta=\pi$，及 40-seed `rnd` 分布）

| $N$ | 模型 | $\operatorname{Re} R_N(\pi/2)$ | $\operatorname{Im} R_N(\pi/2)$ | $\operatorname{Re} R_N^{\mathrm{rough}}(\pi/2)$ | $\operatorname{Im} R_N^{\mathrm{rough}}(\pi/2)$ | $R_N(\pi)$（裸 $\lambda$） | 40-seed `rnd` $\operatorname{Im}$ 全集 / 粗糙 `true_z` |
|---:|---|---:|---:|---:|---:|---:|---|
| 1002 | `true` | -408.56 | **+317.88** | -153.83 | **+417.58** | -112.8 | Full: $\mu=318.13,\sigma=11.31$ (**$z=-0.02$**) |
| 1002 | `nu` / `nu_rough` / `nu_rough_bal` / `del01` | -817.1 / -562.4 / -833.0 / -408.6 | **0.00** / -106.6 / -106.6 / -106.6 | -307.7 / -307.7 / -578.3 / -153.8 | **0.00**（全零） | +836.5 / +465.5 / ... | Rough: $\mu=416.45,\sigma=9.87$ (**$z=+0.11$**) |
| 1002 | `p1_to_p3` | -408.56 | **-531.09**（差 $2W_1=849.0$） | -153.83 | **0.00** | **-112.8**（与 `true` 0 差） | 单位权 `rnd` 40-seed 精确恒等 |
| 2310 | `true` | -688.50 | **+1525.66** | -506.76 | **+1522.64** | -831.1 | Full: $\mu=1527.00,\sigma=24.32$ (**$z=-0.06$**) |
| 2310 | `nu` / `nu_rough` / `del01` / `p1_to_p3` | -1377.0 / -1195.3 / -688.5 / -688.5 | **0.00** / -4.73 / -4.73 / **-1535.11** | -1013.5 / -1013.5 / -506.8 / -506.8 | **0.00**（全零） | +1408 / +1206 / ... / **-831.1** | Rough: $\mu=1523.99,\sigma=24.99$ (**$z=-0.05$**) |
| 10002 | `true` | -4123.64 | **+1353.61** | -1373.53 | **+3209.84** | -337.6 | Full: $\mu=1350.95,\sigma=31.88$ (**$z=+0.08$**) |
| 10002 | `nu` / `nu_rough` / `nu_rough_bal` / `del01` | -8247.3 / -5497.2 / -7333.5 / -4123.6 | **0.00** / -1856.2 / -1856.2 / -1856.2 | -2747.1 / -2747.1 / -4583.4 / -1373.5 | **0.00**（全零） | +9549 / +4246 / ... | Rough: $\mu=3207.18,\sigma=31.88$ (**$z=+0.08$**) |
| 10002 | `p1_to_p3` | -4123.64 | **-5066.07**（差 $2W_1=6419.7$） | -1373.53 | **0.00** | **-337.6**（与 `true` 0 差） | 另 $\theta=\pi/4,2\pi/3,\pi$ 全 $\|z\|\le 0.08$ |
| 30030 | `true` | -12211.94 | **+16033.18** | -6792.27 | **+16765.17** | -5305.8 | Full: $\mu=16031.35,\sigma=63.75$ (**$z=+0.03$**) |
| 30030 | `nu` / `nu_rough` / `nu_rough_bal` / `del01` | -24423.9 / -19004.2 / -28997.7 / -12211.9 | **0.00** / -752.6 / -752.6 / -752.6 | -13584.5 / -13584.5 / -23578.1 / -6792.3 | **0.00**（全零） | +24465 / +18272 / ... | Rough: $\mu=16767.98,\sigma=63.72$ (**$z=-0.04$**) |
| 30030 | `p1_to_p3` | -12211.94 | **-17538.40**（差 $2W_1=33571.6$） | -6792.27 | **0.00** | **-5305.8**（与 `true` 0 差） | 对照 `Af`/`Ar` 全集 $\operatorname{Im}=15912/15852$ |

### 4.2 N4b 核心数值表（$N=10002$ 无微小哥猜对对照 & $N=30030$ 素数阶乘）

| $N$ & 对象 | `true` | `nu` | `nu_rough` | `nu_rough_bal` | `del01` | `rnd` | `Af` | `Ar` | 结论 |
|---|---|---|---|---|---|---|---|---|---|
| $10002,\ \mathcal{F}_3^{\mathrm{def}}$ 挠条形码 / $\log_3\|H^0_{1,2,3}\|$ | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | `{2:1}` / `[1,2,2]` | 全 8 模型 100% 相同 |
| $10002,\ \mathcal{F}_5^{\mathrm{def}}$（$P_N\setminus\{5\}$）条形码 / $\log_5\|H^0\|$ | `{1:1,2:1}` / `[309,617,924]` | `{1:1,2:1}` / `[165,329,492]` | `{1:1,2:1}` / `[309,617,924]` | `{1:1,2:1}` / `[309,617,924]` | `{1:1,2:1}` / `[309,617,924]` | `{1:1,2:1}` / `[309,617,924]` | `{1:1,2:1}` / `[144,287,429]` | `{1:1,2:1}` / `[154,307,459]` | 5 模型精确一致（无 $5+p=N$） |
| $10002,\ G^{\mathrm{val}}(5)$ $H^0$ / $v_5\ge 1$ | `5` / `307` | `5` / `163` | `5` / `307` | `5` / `307` | `5` / `307` | `5` / `307` | `5` / `142` | `4` / `152` | Type I 精确一致 |
| $10002,\ d_{\mathrm{mult}}(\{5,7\})$ 非平凡条 / 持久度 | `48` / `9.04` | `15` / `2.66` | `48` / `9.04` | `48` / `9.04` | `48` / `9.04` | `48` / `9.04` | `21` / `3.87` | `23` / `4.49` | $Q$-粗糙孤立精确一致 |
| $10002,\ d_{\mathrm{mult,sum}}(\{5,7,11\})$ $\max\beta_1$ | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | 精确一致 |
| $30030,\ \mathcal{F}_{17}^{\mathrm{def}}$（$P_N\setminus\{17\}$）条形码 / $\log_{17}\|H^0\|$ | `{1:1,2:7}` / `[211,421,624]` | `{1:1,2:7}` / `[163,325,480]` | `{1:1,2:7}` / `[210,419,621]` | `{1:1,2:7}` / `[210,419,621]` | `{1:1,2:7}` / `[210,419,621]` | `{1:1,2:7}` / `[211,421,624]` | `{1:1,2:7}` / `[118,235,345]` | `{1:1,2:7}` / `[105,209,306]` | 条形码全同；差 1 仅因 $17+30013$ |
| $30030,\ \mathcal{F}_{17}^{\mathrm{def}}$（**含 $p=17$ 陷阱**）`infH0` | `1` | `155` | `202` | `202` | `202` | `203` | `1` | `1` | 单点 $p=17$ 断星假阳性！ |
| $30030,\ d_{\mathrm{mult}}(\{17,19\})$ 条 / 持久度 | `10` / `0.59` | `0` / `0.00` | `10` / `0.59` | `10` / `0.59` | `10` / `0.59` | `10` / `0.59` | `4` / `0.24` | `6` / `0.35` | 5 模型精确一致 |
| 全 4 留出点 $d_{\mathrm{ultra}}(\{3,5\})$ $\beta_1(1.5)$ | `3` | `3` | `3` | `3` | `3` | `3` | `3` | `3` | 全 32/32 Rook 图精确 $\beta_1=3$ |

### 4.3 闸门与四大陷阱逐条自审

| 检查项 | N4a（单位圆 $f_\theta$ / Tardy） | N4b（$p$-进层上同调 / 超度量持续同调） |
|---|---|---|
| **G5 推前（L0）** | **命中**：$R_N(\theta;\nu)-R_N(\theta;w_{\mathrm{true}})=R_N(\theta+\pi;w_{\mathrm{true}})$（塌缩 `(e)/(f)`） | **命中**：常值层、缺陷层条形码、$G^{\mathrm{val}}$、$d_{\mathrm{mult}}$ 均只依赖模 $q^k$ 局部 Type I 分布（塌缩 `(e)`） |
| **G6 完整证书** | 粗糙版 $\operatorname{Im} R_N^{\mathrm{rough}}(\pi/2;w)\equiv W_1^{\mathrm{r}}(w)$ 直接是哥猜计数（塌缩 `(d)`） | 若把 $d_{\mathrm{mult}}$ 截断推至 $Q\ge N^{1/3}$ 或在边映射中写入 $\mathbf{1}_{p_1+p_2=N}$，即成 G6 完整证书（塌缩 `(d)`） |
| **K2 符号对称** | **已绕开**（线性复泛函，且精确分离 $P_1(+i)\leftrightarrow P_3(-i)$），但无助于通过 G5 与闸门 R | 不适用（非 $\lambda$ 二次型），但因退化为 Type I 而奇偶盲 |
| **闸门 R（`rnd`）** | **致命击穿**：所有 $\theta$ 及导数在单位权 `rnd` 上恒等、对数权 40-seed `\|true_z\| <= 0.11` | **致命击穿**：所有 Type I 层不变量与 $Q<N^{1/3}$ 持久条形码在 `rnd` 上完全隐身 |
| **四大常见陷阱自查** | (1) 已严核 Tardy 原文未自创熵递减而仅调用 Tao 2016；(2) 已诚实区分有限 $N$ 素数阶乘 $\mathfrak{S}(N)$ 偏大与渐近 $(\log N\log\log N)^{-1}$ 衰减；(3) 已核查单位权 vs 对数权归一；(4) 已补 `Af`/`Ar` 对照 | (1) 已捕获并拆穿单点 $p=q$ 删 hub 假阳性（对比 $10002,q=5$）；(2) 已核查二值支撑 vs 质量守恒多重集 $H^1/(V^2/4)$；(3) 已区分 $q\mid N$ 退化与 $q\nmid N$ 非平凡情形；(4) 已用暴力 $\mathbb{Z}/q^k\mathbb{Z}$ SNF 与未坍缩 VR 复形 `assert` 交叉认证 |

## 5. 覆盖范围与残留启示

> **覆盖范围说明**：本报告的否定结论严格覆盖上述具体对象——Tardy `2608.26814v1` 的对数两点密度框架、单变量线性复相位反射和 $R_N(\theta;w)/R_N^{\mathrm{rough}}(\theta;w)$ 及其 $\theta$-导数、以及固定 $q^k$ 局部同余/赋值精度分级层与 $d_{\mathrm{ultra}}/d_{\mathrm{mult}}/d_{\mathrm{mult,sum}}$ 持续同调；不构成对一切复值乘性函数或代数拓扑方法在哥猜上的全局不可能定理。

**唯一值得带走的结构性教训**：
1. N4a 清晰地展示了一条**反直觉但极具指导意义的分离**：绕开 K2 与 $P_1\leftrightarrow P_3$ 盲区其实非常容易（仅需把 $\lambda=(-1)^\Omega$ 换为 $i^\Omega$ 的虚部），但它立刻撞上更根本的**双锁**：任何单侧线性统计量 $\sum_p w(p) F(N-p)$ 必然被 **闸门 R（`rnd`）** 无条件击穿，且其与 $\nu$ 的差必然被 **G5 推前** 锁定回移位素数非伪装相关。要同时突破 K2、$\nu$、$\nu_{\mathrm{rough}}$ 与闸门 R，统计量必须**本质上包含双侧反射耦合 $w(p)w(N-p)$**（或打破单点推前），而不能只把复相位挂在 $N-p$ 单侧。
2. N4b 清晰地刻画了局部 $p$-进拓扑对象的统一天花板：只要边权/距离只读有限素数集 $Q<N^{1/3}$ 上的局部同余或赋值，所有 $N^{1/3}$-粗糙整数（含哥猜素数与平衡半素数）都被压成同一零赋值孤立点 $V_{\mathbf{0}}$，因此无论换成多精致的精度分级层上同调还是持续同调，都不可能越过 Type I 墙；而一旦把 $Q$ 推过 $N^{1/3}$，又瞬间退化为逐点素性检测（G6 完整证书）。

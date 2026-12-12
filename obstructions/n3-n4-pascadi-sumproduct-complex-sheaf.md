# 死路卡：`/goal` 第 2 轮 N3/N4（Pascadi 非阿贝尔 Kloosterman 放大、移位素数和积构型、单位圆复积性形变与 $p$-进精度分级层上同调）

- **种类**：反例型＋代价型＋循环型
- **日期**：2026-12-06
- **适用范围声明（重要）**：本卡**仅覆盖**本节 N3/N4 具体构造与检验过的变体——(1) Pascadi (`arXiv:2511.08445v1`) 非阿贝尔 $\mathrm{SL}_2(\mathbb{Z}/c\mathbb{Z})$ Kloosterman 放大及其 Theorem 9.4 例外 Maass 大筛向单 $N$ 色散水平、`II_roughP2` 与素数模的迁移；(2) Richter–Teräväinen (`arXiv:2610.03417v1`) 移位素数和积构型 $\{x,x+y,xy\}$ / 可容许版 $\{x,x+2y,xy\}$ / $\Delta$-伸缩版 / $N^{1/5}$–$N^{1/3}$ 粗糙版 / Prop 1.2 $\{x,y,xy\}$ 向 $A_N=\{N-p\}$ 的迁移；(3) Tardy (`arXiv:2608.26814v1`) 稠密轨道积性相关及连续单位圆完全积性形变 $f_\theta(n)=e^{i\theta\Omega(n)}$（含 $\theta=\pi/2$）的单侧复反射和 $R_N(\theta;w)$ 与粗糙版 $R_N^{\mathrm{rough}}(\theta;w)$；(4) Ghrist–Ding (`arXiv:2511.00677`) 精度分级同余和图 $G_N^{\mathrm{sum}}(q^k)$、哥猜缺陷秩-1 层 $\mathcal{F}_q^{\mathrm{def}}$、赋值等价图 $G_N^{\mathrm{val}}(q)$、加法超度量 $d_{\mathrm{ultra}}$ 与乘法超度量 $d_{\mathrm{mult}}$ / 加和版 $d_{\mathrm{mult,sum}}$ 的持续同调。**不声称**否定一切非阿贝尔自守工具、一切双侧非线性耦合复积性泛函或一切 $p$-进上同调方法。
- **关联总账条目**：`SP-27`（N3a）、`AC-27`（N3b）、`ML-25`（N4a）、`AL-33`（N4b）
- **出处**：
  - 文献卡：[2025-pascadi-nonabelian-kloosterman-bilinear.md](<../references/2025-pascadi-nonabelian-kloosterman-bilinear.md>) · [2026-richter-teravainen-sum-product-shifted-primes.md](<../references/2026-richter-teravainen-sum-product-shifted-primes.md>) · [2026-tardy-dense-orbit-multiplicative.md](<../references/2026-tardy-dense-orbit-multiplicative.md>)

## 一、N3a：Pascadi 非阿贝尔 Kloosterman 放大（`arXiv:2511.08445v1`）

### 不能推出什么
不能推出强哥猜，不能越过 $a=N$ 良分解水平的 Selberg 天花板 $5/8$，也不能在单固定偶数 $N$ 上界定平衡粗糙半素数核 `II_roughP2`（$K\asymp L\asymp N^{1/2}$）或素数模分布 $H_q(\theta)$（$q\sim N^{1/2+\eta}$）。

### 精确死因（五重硬断点 P1–P5）
1. **色散 $a=N$ 水平天花板**：Theorem 9.4 合数水平例外 Maass 大筛仅在 $N_{\mathrm{var}}<q_{\mathrm{Kuz}}^{5/8}$ 略微削减 Kim–Sarnak $\theta$-惩罚，至多把 Lichtman $153/256\approx 0.5977$ 微推入 $(153/256, 5/8)$；即便假设满 EH（$\theta=1$），仍被母对手 $\nu$ 满足（`DEAD-type1-level-up-to-eh`）。
2. **P1（算子范数天然 K2 盲）**：Theorem 7.1/7.4 界 $\|K_{c,a}^{\mathcal{I},\mathcal{J}}\|\cdot\|\alpha\|_2\|\beta\|_2$，对全部零素数对对手保持 $\ell^2$ 同阶且 $\alpha\mapsto\pm\alpha$ 严格对称。
3. **P2（单变量 CS→G6.c，Voronoï 摧毁素支撑）**：对 $T_{\mathrm{II}}(w)$ 做单变量 CS 产生 $\ell_2 p_1-\ell_1 p_2=N(\ell_2-\ell_1)$（`(d)/(f)`）；做 Poisson/Voronoï 须将素支撑光滑化为除数和，退回 Type I。
4. **P3（$\delta$-法＋Voronoï 尺度极端错位）**：$c\sim N^{1/2}$ 时双变量长度 $M\asymp N\asymp c^2\gg c$ 与 $H_{\mathrm{dual}}\asymp 1$，完全落出 Theorem 7.1 有效窗 $[c^{2/5},c^{3/4}]$。
5. **P4（关键核错位：$S(am,n;c)$ vs 逆元核 $S(m\bar{n},N;c)$）**：原文 Theorem 7.1 界的是区间乘法核 $S(am,n;c)$（且对固定 $c$ 关于 $(a,c)=1$ 一致）；若反射同余求逆产生 $S(m\bar{n},N;c)=S(Nm,\bar{n};c)$，第二变量落于拟随机逆元集 $\mathcal{J}^{-1}$，区间低频 Fourier 能量从 **90.2%** 溃散为 **0.30%–1.11%** 白噪声，迫使 $H_2\asymp c$、Prop 4.10/Cor 4.11 退化为平凡界。
6. **P5（素数模放大归零）**：素数模 $q$ 下 $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ 无非平凡正规子群 $\Gamma_q(d)$，非阿贝尔放大退化为平凡 $\mathcal{L}=\{I\}$。

## 二、N3b：Richter–Teräväinen 移位素数和积构型（`arXiv:2610.03417v1`）

### 不能推出什么
不能推出强哥猜，不能给出单偶数 $A_N=\{N-p\}$ 上任何绕过奇偶障碍的素数对下界。原文 Theorem 1.1/1.3 避开奇偶仅因**不要求 $y\in\mathbb{P}-1$**（Prop 1.2 已明言 $\{x,y,xy\}$ 触碰 $\lambda(p-1)=+1$ 而不可及），四步证明仅用短区间 $U^{2k+3}$、水平 $3/7<1/2$ 的 BV、筛法基本引理与 Siegel–Walfisz。

### 精确死因（五重封死 B1–B5）
1. **B1（模 2 局部死锁）**：字面 $\{x,x+y,xy\}\subset A_N$ 要求 $x,x+y,xy$ 同为反射奇素数对应之偶数，对一切偶数 $N>8$ 强制 $p_3=2,\;xy=N-2$，**全奇素数解恒为 0**（$N\equiv 1\pmod 3$ 下粗糙 $\{x,x+2y,xy\}$ 另有 $p=3$ 局部死锁）。
2. **B2（$\Delta$-伸缩逐位失明）**：伸缩型构型计数在 `true, nu_rough, nu_rough_bal, del01, rnd` 上逐位相等（`diff = 0.0`）。
3. **B3（无限定与 $N^{1/5}$-粗糙被对手饱和／`rnd` 击穿）**：可容许版 $\{x,x+2y,xy\}\subset A_N$ 在无限定与 $N^{1/5}$-粗糙下完全不依赖 $r(N)>0$，被零对对手饱和或反超，40-seed `rnd` 比值落于 `0.99–1.08`（并拆穿了素数阶乘 $N=2310,30030$ 因 $q_{\min}^2>\sqrt{N}$ 产生的有限 $N$ 假阳性陷阱）。
4. **B4（Prop 1.2 $\{x,y,xy\}\subset A_N$ 被 $\nu$ 反超 $\approx 2\times$）**：因母对手 $\nu$ 仅留 $\lambda(N-p)=+1$ 且 $+1$ 乘法封闭，$\nu$ 的 $\{x,y,xy\}$ 计数反超真素数。
5. **B5（$N^{1/3}$-粗糙退化为 G6 `(d)`）**：收紧至 $N^{1/3}$-粗糙强制 $xy$ 恰含两粗糙素因子，迫使 $x,y$ 均素，直接退化为 $r(N)$ 命中集。

## 三、N4a：Tardy 稠密轨道（`arXiv:2608.26814v1`）与单位圆复积性形变 $f_\theta(n)=e^{i\theta\Omega(n)}$

### 不能推出什么
虽然 $\operatorname{Im} R_N(\pi/2;w)$ 确实打破了 K2 符号对称并在 $P_1\leftrightarrow P_3$ 替换对手上实现精确 $2W_1$ 双倍强分离（裸 $\lambda$ 完全失明），但它**不能推出强哥猜，不能绕过闸门 R（`rnd`），也不能规避移位素数非伪装积性相关或 Type II 墙**。

### 精确死因
1. **Tardy 原文五重迁移障碍**：依赖 Tao 2016 黑箱 Lemma 2.5（无界对数平均 $x\to\infty$，与固定 $N$ 反射互斥）；核心引擎靠素数幂旋转 $W_2=p_1^{m_1}$ 旋相位（直接摧毁素性与粗糙性）；有限阶 $\theta=\pi/2,\pi$ 不在稠密轨道族 $\overline{\mathcal{M}}$ 内；$o(1)$ 密度误差比哥猜主项大 $(\log N)^2$ 倍。
2. **精确 G5 推前与粗糙版 `(d)` 退化**：对一切 $\theta\in(0,\pi]$ 有无近似恒等式
   $$R_N(\theta;\nu)-R_N(\theta;w_{\mathrm{true}})=R_N(\theta+\pi;w_{\mathrm{true}}),$$
   且粗糙版 $\operatorname{Im} R_N^{\mathrm{rough}}(\pi/2;w)\equiv W_1^{\mathrm{r}}(w)$ 直接退化为哥猜计数本身（G6 `(d)`），全集版退化为移位素数非伪装积性相关（`(e)/(f)`）。
3. **闸门 R（`rnd`）无条件完全隐身**：任何单侧线性泛函 $\sum_{p\in P_N} w(p) F(N-p)$ 在单位权下逐 seed 精确恒等于 `true`（除至多 $p=N/2$），对数权下 40-seed `rnd` 中 `true` 的 $z$-score 全部落于 `[-0.08, +0.11]`。
4. **解析支点与非伪装壁垒**：$\forall\theta\in(0,\pi]$ 均严格非伪装；$\theta\to 0$ 矩展开塌缩回 Type I；$\theta=\pi/2$ 的 $L(s,f_{\pi/2})=\zeta(s)^i G_{\pi/2}(s)$ 在 $s=1$ 与每个非平凡零点 $\rho$ 均产生支点割线，且移位素数求和仍受 Type II 墙 `(a)/(f)` 锁死。

## 四、N4b：Ghrist–Ding $p$-进精度分级网络层上同调（`arXiv:2511.00677`）与超度量持续同调

### 不能推出什么
本节测试的精度分级网络层上同调、精确 Smith 标准型（SNF）算术条形码及 $p$-进加法/乘法超度量 Vietoris–Rips 持续同调均**不能区分真素数与粗糙/删点/随机对手**。

### 精确死因
1. **哥猜缺陷秩-1 层 $\mathcal{F}_q^{\mathrm{def}}$ 精确退化为 Type I**：4-圈和乐 $(1+A)(1+B)-(1+C)(1+D)=-(p_3-p_1)(p_4-p_2)$ 完全独立于 $N$；全部 8 个模型在留出偶数上的 SNF 算术条形码 `{2:1}` 或 `{1:1, 2:(q-3)/2}` **100% 相同**（并拆穿了包含边界素数 $p=q$ 时因 $N-q\in\mathbb{P}$ 引发 `infH0` 暴涨的假阳性陷阱）。
2. **加法超度量 $d_{\mathrm{ultra}}$ 完全脱敏于 $N$**：$(N-p_1)-(N-p_2)=p_2-p_1$ 消去 $N$，商尺度 Rook 图 $K_2\square K_4$ 在全 8 模型 $\times$ 4 留出点精确给出 $\beta_1=3$。
3. **乘法超度量 $d_{\mathrm{mult}}$ 严格零高维同调＋精确 $Q$-粗糙孤立定理**：强三角不等式强制一切 Vietoris–Rips 复形为团簇并，无条件 $\beta_k\equiv 0\ (\forall k\ge 1)$；且对任意素数截断 $Q<N^{1/3}$，全部 $Q$-粗糙反射数（同时包含所有真素数对与 $N^{1/3}$-粗糙半素数）在 $\mathbb{Z}_q$ 赋值坐标上全落入零向量团 $V_{\mathbf{0}}$，故 $d_{\mathrm{mult}}$ 与非超度量加和版 $d_{\mathrm{mult,sum}}$ 的高维同调与条形码在 `true, nu_rough, nu_rough_bal, del01, rnd` 上 **100% 一致**；强推 $Q\ge N^{1/3}$ 则直接变成试除素性测试，退化为 G6 完整证书 `(d)`。

## 代入检验（以后碰到类似提议先做这三条）
2. **复相位/单位圆积性泛函**：若泛函形式为单侧线性 $\sum_p w(p)F(N-p)$，哪怕打破 K2 与 $P_1\leftrightarrow P_3$，仍无条件死于闸门 R（`rnd`）与 G5 推前——必须引入真正的**双侧反射耦合** $w(p)w(N-p)$（同时仍须防退化为 G6 `(d)`）。

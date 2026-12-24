# 光滑块上的斜坡差分与频率估计

[总论](README.md) · [尾部证明](tails.md)

以下沿用 [Wakid §4.4](https://hexagonmath.org/pdf/2612.04274v1#page=11) 的分频调权思想。这里用二阶分布导数处理斜坡，并要求对指定约数、最小因子及随整数变化的截点同时一致。

## 频率引理

固定 \(C\ge0,\ L=\log N,\ 10^4\le s\ll\log L,\ Z=L/s,\ 0\le H\ll\log L,\ \rho=3/2-\sqrt2\)。令
\[
 {\cal A}=\{a\le N^{.002}:P^+(a)\le e^Z,\ \omega(a)\ge2,\quad s>10^4\Rightarrow a>N^{.001}\}.
\]
记 \(R=zL,\ r=\min(1,R/Z)\)。不限制最小素因子时取 \(R=\infty,\ r=1\)。对任意正整数 \(d\) 写
\[
 M(d,R)=\sum_{\substack{a\in{\cal A},\,d\mid a\\\log P^-(a)\le R}}
 \frac{(a/\varphi(a))^C}{a}\int_{\mathbb R}\sup_{|h|\le H}|G_a(x+h)|\,dx.
\]
这里 \(G_a(x)=\sum_{b\mid a}\mu(b)(x-\log b)_+\)，\(\omega\) 只计不同素数。对一切 \(d\ge1\)、\(0<R\le\infty\) 一致地，有仅依赖于 \(C\) 的 \(K>1\) 使
\[
 M(d,R)\ll
 e^{-s/2000}\sqrt L Z^{3/2}\frac{K^{\omega(d)}}{d^{1-1/(2Z)}}
 \bigl(r^\rho+(1+H)^{1/2}Z^{-\rho}\bigr).\tag{1}
\]
这里 \(R\) 为最小因子对数上限，与主文中短除数截点的记号分开。本页允许 \(a\) 带平方因子。若 \(R<\log 2\) 则该和为空。

## Fourier 还原和局部最大值

\(G_a(x)=\sum_{b\mid a}\mu(b)(x-\log b)_+\) 为连续折线。因 ω(a)≥2 时 \(\sum\mu(b)=\sum\mu(b)\log b=0\)（均对 b|a），支撑落在 [0,log rad(a)]。取 Fourier 核 \(e^{-itx}\)，由二阶分布导数，
\[
 \widehat G_a(t)=-t^{-2}\prod_{p\mid a}(1-p^{-it})\qquad(t\ne0).
\]
零点有可去奇性，且变换可积。这里直接对差分后的紧支撑函数做 Fourier 变换，单项 \(x_+\) 无需假定可积。若 \((a,b)=1\)，则
\(\sum_{d'\mid ab}\mu(d')(\log X-\log d')_+
=\sum_{u\mid b}\mu(u) G_a(\log X-\log u)\)，所以局部最大值覆盖 X 在所定对数窗中依点改变的情形。

按 \(T=2^j,\ j\in\mathbb Z\) 定义 \(I_T=\{T/2<|t|\le T\}\) 和 \(F_{a,T}={\mathcal F}^{-1}(1_{I_T}\widehat G_a)\)。各带和一致收敛（由 Fourier 绝对可积），只对原 G 的扩展支撑 [−H,log rad(a)+H] 用 Cauchy。任取此频带函数 F，有
\[
 \int\sup_{|h|\le H}|F(x+h)|^2 dx
 \le \|F\|_2^2+4H\|F\|_2\|F'\|_2
 \le (1+4HT)\|F\|_2^2.
\]
第一步由沿线段积分 \((|F|^2)'\) 后用 Fubini，第二步为 Plancherel。于是
\[
 \int\sup_{|h|\le H}|G_a(x+h)|dx
 \ll\sqrt L\sum_T (1+HT)^{1/2}
                 \|\widehat G_a\,1_{I_T}\|_2.                 \tag{2}
\]
各个频带自身没有紧支撑，不能直接对它们作全轴的同样 L¹ 估计。

## 两个 Euler 乘积及固定约数

设 \(u=TZ,\ m_p=\min(1,T\log p),\ y_p=\sqrt2\,m_p,\ \sigma=1/(2Z)\)，
\(W(a)=(a/\varphi(a))^C a^{-1+\sigma}\)。
当 s>10⁴ 时原系数不超过 \(e^{-s/2000}W(a)\)，s=10⁴ 时添常数 \(e^5\) 统一。令
\[
 b_{1,p}=y_p,\qquad b_{2,p}(t)=|1-p^{-it}|^2/y_p,
 \quad B_i(t)=\sum_{\substack{P^+(a)\le e^Z,\ d\mid a,\ \omega(a)\ge2\\
                               \log P^-(a)\le R}}
                      W(a)\prod_{p\mid a} b_{i,p}(t).
\]
由加权 Cauchy 和非负扩和，
\[
 \sum_{\substack{a\in\mathcal A,\ d\mid a\\\log P^-(a)\le R}} W(a)\|\widehat G_a\,1_{I_T}\|_2
 \ll T^{-3/2}(B_1\sup_{I_T}B_2)^{1/2}.                      \tag{3}
\]
两侧使用同一 Rankin 移位，故固定 d 只需付一次半移位。

两类 \(b_{i,p}\ll m_p\)。对 pᵏ∥d，要求 p 次数至少 k 的局部质量精确为
\[
 b_{i,p}(1-1/p)^{-C}\frac{p^{-k(1-\sigma)}}{1-p^{-1+\sigma}}
 \le K m_p\,p^{-k(1-\sigma)}.
\]
故指定 d 总成本至多 \(K^{\omega(d)}d^{-1+\sigma}\prod_{p\mid d}m_p\)。
若 \(P^+(d)>e^Z\)直接为空。未指定素数 p 首次出现的总质量为
\[
 c_{i,p}=b_{i,p}\sum_{k\ge1}W(p^k)
 = b_{i,p}\left(\frac1p+O_C\left(\frac1{p^2}+\frac{\log p}{Zp}\right)\right)
 \ll_C m_p/p.
\]
利用 \(p^\sigma-1\ll(\log p)/Z\) 即得。Mertens 给出误差之和 O_C(1)。

### 极低频 u≤1

此时 \(m_p=u\log p/Z\)。每项至少两颗不同素数，把所有 b 同除 u 后，整项可在外面提取 u²。新因子 \(\ll \log p/Z\)，未指定的 Euler 乘积至多
\(\exp(O_C(\sum_{p\le e^Z}(\log p)/(Zp)))=O_C(1)\)。
指定 d 处保留 \(\prod_{p\mid d}\log p/Z\)。若 d 内已有一颗 \(\log p\le R\)，该乘积至多 r。否则在未指定的 Euler 展开中标出一颗，额外成本至多
\(O_C(\sum_{\log p\le\min(R,Z)}\log p/(Zp))=O_C(r)\)。
若 R<log 2 直接取 0。两者统一，扣除 \(K^{\omega(d)}d^{-1+\sigma}\) 后，两个 B 均
\[
 \ll u^2 \min\left(r,\prod_{p\mid d}(\log p/Z)\right).       \tag{4}
\]
因此在 (3) 中 \(T^{-3/2}u^2=Z^{3/2}u^{1/2}\)，向零可和。这正是两颗素数所需的全部消去。

### 中频 1≤u 且 T≤1

\(\log p\le 1/T\) 的未指定因子贡献于乘积对数为 O_C(1)。其余素数第一积的对数至多 \(\sqrt2\log u+O_C(1)\)。第二积的对数至多
\[
 \sqrt2 \sum_{1/T<\log p\le Z}\frac{1-\cos(t\log p)}p+O_C(1)
 =\sqrt2\log u+O_C(1).
\]
补入被 d 排除的质数利用项的非负性。余弦和等于 \(\int_{1/T}^Z\cos(tv)dv/v+O(1)\)，由经典带误差素数定理分部求和，\(|t|\le1\) 使误差一致，且 \(|t|/T>1/2\) 使积分有界。若 RT<1，则指定 d 中的一颗小素数直接省 RT，否则须在未指定素数中提取一颗，成本 \(\ll_C T\sum_{\log p\le R}(\log p)/p\ll_C RT\)。若 RT≥1 不需提取。因此同样扣除固定成本后
\[
 B_i\ \text{的剩余因子}\ll u^{\sqrt2}
                 \min\left(1,RT,\prod_{p\mid d}m_p\right).   \tag{5}
\]
(3) 的主尺度即 \(Z^{3/2}u^{-\rho}\)。

### 高频 T≥2

第一积去掉固定成本后 \(\ll Z^{\sqrt2}\)。第二积对数的上界仍由 \(\sqrt2\sum_{p\le e^Z}(1-\cos(t\log p))/p+O_C(1)\) 给出，因为 T≥2 时 \(m_p=1\)。可用 [Wakid 引理 2.4(c)](https://hexagonmath.org/pdf/2612.04274v1#page=7)，或直接从经典素数定理得到足够的
\[
 \sum_{p\le e^Z}(1-\cos(t\log p))/p
 \le \log Z+O(\log\log(3+T)+1).
\]
具体取 \(V=A\log^2(3+T)\)，到 \(\log p\le V\) 的余弦和按绝对值至多 \(\log V+O(1)\)。若 V<Z，其余部分由 \(\pi(x)=\operatorname{li}(x)+O(xe^{-c\sqrt{\log x}})\) 分部求和，误差
\(O(1+(1+T)\int_V^\infty e^{-c\sqrt v}dv)=O(1)\)（A 充分大），主积分有界。故 (3) 去掉固定成本后
\(\ll T^{-3/2}Z^{\sqrt2}\log^{O(1)}(3+T)\)。
此处 RT<1 则 R<log 2，和为空。无需额外假设 RH 或 GRH。

## 频带求和

将 (3) 至 (5) 及高频界代回 (2)，先去掉公共因子
\(e^{-s/2000}\sqrt L Z^{3/2}K^{\omega(d)}d^{-1+\sigma}\)。
极低频用 \(1+HT=O(1)\)，总成本 \(\ll r\)。中频先用
\(\sqrt{1+HT}\le 1+\sqrt{Hu/Z}\)。
常数项产生的和满足
\[
 \sum_{1\le u\le Z}^{\rm dyadic}u^{-\rho}\min(1,ur)^\alpha
 \ll_\alpha r^\rho\qquad(\alpha>\rho),
\]
在 u=1/r 处分两段几何级数即得。另一项即使丢弃所有小素数和 d 的节省，也只有
\(\ll\sqrt{H/Z}\sum_{1\le u\le Z}^{\rm dyadic}u^{1/2-\rho}
\ll\sqrt H Z^{-\rho}\)。
高频贡献 \(\ll(1+H)^{1/2} Z^{-\rho}\)，因为
\(\sum_{T\ge2}^{\rm dyadic}T^{-1}\log^{O(1)}(3+T)\ll1\)。
从而得到 (1)。

## 附推论：直接移动截点

仅要控制 \(X=\sqrt m\) 与 \(R_0=\sqrt N/L^B\) 间的变化时，定义 \(M_{\rm diff}(d)\) 仿 M(d,∞)，将被积函数改为
\(\sup_{|h|\le H}|G_a(x+h)-G_a(x)|\)。则
\[
 M_{\rm diff}(d)\ll e^{-s/2000}\sqrt L Z^{3/2}
        K^{\omega(d)} d^{-1+1/(2Z)}(1+H)^{1/2}Z^{-\rho}.
\]
确实，单频带由
\(\sup_{|h|\le H}|F(x+h)-F(x)|\le\int_{-H}^H |F'(x+v)|\,dv\)
并用 Minkowski，L² 费用至多 \(2HT\|F\|_2\)。和 (2) 的差分版取较小值，得带成本
\(\ll\min(HT,\sqrt{1+HT})\ll\sqrt{HT}\)。
故极低频另付 \(\sqrt{H/Z}\) 后可和，中频只剩前述的 \(\sqrt{H/Z}\) 几何和，高频求和无变化。同一界适用于 \(G_a(x+h_1)-G_a(x+h_2)\)，由在 x 插入中间值多付因子 2。于是无需提前固定 m 就能用 \(x=L/2-\log u,\ H=B\log L+O(1)\) 覆盖两截点。此差分估计本身没有处理将平方自由指标插入或去除的费用。

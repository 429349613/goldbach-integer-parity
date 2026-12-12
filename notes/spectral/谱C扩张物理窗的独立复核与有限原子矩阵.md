# 谱 C 的扩张物理窗、无穷壳与有限原子矩阵

**纸面定理，沿用冻结声明的局部 Dirichlet GRH。** 设 \(L=\log N,\ m=\max(1,\lceil100\log L\rceil), X_F=N^{2m}\)。令 \(\Pi\) 为投向全部素数幂 \(j\le X_F\) 的真实 Hardy 对角原子 \(d_j\) 的张成空间之正交投影，\(G_F,D_F\) 为 Fu 的有限 Gram 及对角算子，\(K_N\) 为原连续模型。对所有充分大合格偶数，有
\[
 A_N=G_F-D_F-\Pi K_N\Pi,\quad
 \|T_N-A_N\|\ll L^{-16},\qquad
 \|(T_N-t_N I)_+-(A_N-t_N I)_+\|\ll L^{-16}\log L. \tag{1}
\]

## 1. 试验空间与分片

物理坐标 \(u=e^{-\tau}/N\)，\(w(u)=(Nu)^{-2\alpha}+(Nu)^{-2\beta}\)、\(\alpha=1/L,\beta=1/8,\ W=(2\pi w)^{-1}\)。Riesz 向量 \(v_h=\sqrt u\,Dh/(\sqrt{2\pi} w)\)、\(Dh=h/2-uh'\)，其范数平方为 \(\int W|Dh|^2\)。有 \(\langle d_j,v_h\rangle=\sqrt{j/N}\,h(j/N)\)，复约定可取共轭。这里不要求中心对称。

紧支光滑 \(v_h\) 在全空间稠密。若 \(g\) 与它们都正交，分布式 \(\int g Dh/\sqrt u=0\) 给 \((ug)'=0\)，即 \(g=C/u\)，在零端不属于 \(L^2(w\,du/u)\)，故 \(C=0\)。固定 \(N\) 和有限节点集时，正交于这些 \(d_j\) 的向量可用在这些节点全取零的紧支光滑权逼近。先用稠密性近似，节点上的误差由连续的原子评价趋零，然后用互不相交的固定基数函数逐点扣掉。巨大但有限的节点数只影响固定 \(N\) 的逼近步骤。

用统一光滑 dyadic 分割 \(h=\sum_R h_R,\ \operatorname{supp}(h_R)\subset[R/2,2R]\)，\(R=2^k\)。各 \(u\psi_R'\) 和覆盖重数有统一界。分部积分给
\[
 \int W|Dh|^2=\int W u^2|h'|^2+\int(3W/4+uW'/2)|h|^2,\qquad W'\ge0.
\]
所以 \(\sum_R\|v_{h_R}\|^2\ll\|v_h\|^2\)。用 \(W=1\) 得 \(\|h_R\|_2\ll\|Dh_R\|_2,\ \|h_R'\|_2\ll R^{-1}\|Dh_R\|_2\)。每壳上 \(\|Dh_R\|_2\ll\sqrt{w(R)}\|v_{h_R}\|\)。若 \(h_R\) 在该壳素数幂节点全取零，令 \(\Delta_R\) 为素数及端点的最大空隙，容许向上放宽到至少 \(1/N\)。逐格 Poincaré 及从端点积分给
\[
 \|h_R\|_2\ll(\Delta_R/R)\|Dh_R\|_2,\qquad
 \|h_R\|_\infty\ll(\sqrt{\Delta_R}/R)\|Dh_R\|_2 .
\]
在 \(NR\) 大时，RH 素数间隙可取 \(\Delta_R\ll\sqrt{R/N}\log(3NR)\)。[Carneiro–Milinovich–Soundararajan 原刊](<https://doi.org/10.4171/CMH/467>)

## 2. 累计奇异级数对连续模型的消去

记 \(\sigma=\mathfrak S(N)\)、\(\sigma_k=\mathfrak S(kN)\)。有 \(\sigma_k=\sigma\sum_{d\mid k}g(d)\)，其中 \(g(d)=\mu^2(d)1_{(d,2N)=1}\prod_{p\mid d}(p-2)^{-1}\)。令 \(c_N=\sigma\sum_{d\ge1}g(d)/d\)。Mertens 乘积给 \(\sum_{d\le H}g(d)\le\prod_{2<p\le H}(1+1/(p-2))\ll\log(2H)\)。分部求和得 \(H\sum_{d>H}g(d)/d\ll\log(2H)\)，所以
\[
 \left|\sum_{1\le k\le H}\sigma_k-c_N H\right|\ll\sigma\log(2+H),\qquad
 \sum_{k\le H}\sigma_k^r\ll_r\sigma^r H\quad(H\ge1,\ r=1,2). \tag{2}
\]
第二式按除数展开，再用欧拉积 \(\prod_{p>2}[1+((1+1/(p-2))^r-1)/p]<\infty\)。

对紧支物理权 \(h\)（负轴取零），模型密度及前缀为
\[
 M_h(y)=\sum_{k\ge1}\sigma_k[h(y+k)+h(y-k)-h(k-y)],\quad
 E_h(Y)=\int_0^Y\sqrt y M_h(y)dy .
\]
完整列范数平方是 \(2\pi\int_0^\infty |E_h(Y)|^2w(Y)dY/Y^3\)。此式由两个差族与一个和族的双权极化得到。[模型反演](<谱C的真实二阶矩与素数前缀.md>)

若 \(k\) 换成连续变量，三项对每个 \(y>0\) 的积分恰为 \(\int_y^\infty h+\int_0^y h-\int_0^\infty h=0\)。所以可对 (2) 的偏差积分分部。对固定 \(x\in[R/2,2R]\)，前缀换元后的 \(k\) 核是 \(\sqrt{x-k},\sqrt{x+k},\sqrt{k-x}\)，各限制其根号内在 \((0,Y]\)，总变差各至多 \(2\sqrt Y\)。直接对 \(M_h(y)\) 的三个平移作分部积分时，总变差至多 \(3\|h'\|_1\)。故对单壳有
\[
 |E_h(Y)|\ll\sigma\sqrt Y\log(2+R+Y)\|h\|_1,\quad
 |M_h(y)|\ll\sigma\log(2+R+y)\|h'\|_1. \tag{3}
\]

## 3. 覆盖整个物理轴

**无节点条件的大壳。** 设 \(R\ge2\)。用 \(\|h\|_1\ll\sqrt R\,\|Dh\|_2\)、\(\|h'\|_1\ll R^{-1/2}\|Dh\|_2\)。在 \(Y\le R\) 积分 (3) 第二式，在 \(Y\ge R\) 用第一式。因 \(\int_0^R w(Y)dY\le Rw(R)/(1-2\beta)\)，而 \(Y\ge R\) 时 \(w(Y)\le w(R)\)，得
\[
 \|K_Nv_h\|\ll \sigma\log(2R)\sqrt{w(R)}\|Dh\|_2
       \ll\sigma\log(2R)(NR)^{-2/L}\|v_h\|. \tag{4}
\]
后式同时使用输入与输出的阻尼。对 \(R>R_0\ge2\) 的壳取系数平方和开根，至多
\[
 \ll \sigma\sqrt L\log(2R_0)+L^{-2/L}. \tag{5}
\]

**有零节点的大壳。** 在 \(Y\ge1\) 用 (3) 第一式及 \(\|h\|_1\ll\Delta_R\|Dh\|_2/\sqrt R\)，得该段范数 \(\ll\sigma\log(2R)\log(3NR)\|Dh\|_2/\sqrt N\)。归一化输入并对 \(R=2^j\ge1\) 累加，系数平方和除以 \(\sigma^2\) 至多 \(N^{-1}\sum_{j\ge0}(1+j)^2(L+j)^2e^{-2j\log2/L}\ll L^5/N\)。

对 \(Y<1\) 用两个估计。在 (3) 第二式中用 \(\int_0^1 w(Y)dY\ll1\)，范数 \(\ll\sigma\log(2R)\|Dh\|_2/\sqrt R\)。另一端用 (2) 一次矩和 \(O(R)\) 个平移给 \(\|M_h\|_{L^2(0,1)}\ll\sigma R\|h\|_2\) 及相应的一致范数界。对 \(c=\alpha,\beta\) 有
\[
 \int_0^1 \left|\int_0^y\sqrt u M_h(u)du\right|^2y^{-3-2c}dy
 \le (1+c)^{-2}\int_0^1|M_h(y)|^2y^{-2c}dy
\]
（分部积分，上端边界非正）。乘 \(N^{-2c}\)，在 \(y\ge1/N\) 用 \(L^2\) 界，在 \(y<1/N\) 用 \(\|M_h\|_\infty^2/[(1-2c)N]\)。因 \(N\Delta_R\ge1\)，合计范数 \(\ll\sigma\Delta_R\|Dh\|_2\)。在 \(R\le\sqrt N\) 用后者，在 \(R>\sqrt N\) 用前者，系数平方和开根为 \(O(\sigma L N^{-1/4})\)。这里 \(N^{-1/2}\) 为平方和的幂次，开根得到 \(N^{-1/4}\)。

**下端到零。** 若 \(R\le1/4\)，正整数 \(k\) 两侧脉冲宽度至多 \(2R\)，\(h(y+k)\) 恒零。完整对的前缀绝对值 \(\ll R\|h\|_1/\sqrt k\)，因为 \(|\sqrt{k+x}-\sqrt{k-x}|\ll R/\sqrt k\)。不完整脉冲限在 \(|Y-k|\le2R\)，绝对值至多 \(\sigma_k\sqrt Y\|h\|_1\)，重叠有固定界。由 (2) 及 \(\sum_k\sigma_k^2/k^2\ll\sigma^2\)，在全部 \(Y\) 上有
\[
 \|K_Nv_h\|\ll\sigma\sqrt R\|h\|_1\ll\sigma R\|h\|_2. \tag{6}
\]
最早脉冲前 \(Y<1/2\) 的列为零。若 \(R<1/N\)，不需节点，(6) 折算输入后各壳费用 \(O(\sigma R(NR)^{-\beta})\)，平方和开根 \(O(\sigma/N)\)。若 \(1/N\le R\le1/4\)，有零节点时各壳费用 \(O(\sigma\sqrt{R/N}\log(3NR))\)，合计 \(O(\sigma L/\sqrt N)\)。\(NR\) 有界时直接用 \(\|h\|_2\ll\|Dh\|_2\)，\(R\asymp1\) 的固定数目过渡壳可用上述大壳界调整常数。单独的固定物理窗删除可参见[先前证明 §5](<谱C的算术零列试验与完整正部预算.md>)。

## 4. 傅氏截止的衔接

Fu 定义 \(X_F=((N:\mathbb R)^m)^2\)。polyVector 对 \(n\le X_F\) 求和，系数含 \(\Lambda(n)\chi(n)n^{-1/2}\) 与平滑 Perron 权，向量为 \(d_n\)；primeGram 为这些向量的有限秩一和。primeDiagonal 的指标是 \(j+1\le X_F\)，由对角素数幂系数乘 \(d_{j+1}\) 构成。在 \(\Pi\) 中保留全部正素数幂至 \(X_F\)，端点取整及与 \(N\) 不互素时消失的节点只会增加冗余。因此 \(G_F-D_F=\Pi(G_F-D_F)\Pi\)。截止原定义 · polyVector 与 primeGram · 对角求和范围

若 \(v_h\perp\{d_j:j\le X_F,\ j\text{ 为素数幂}\}\)，则 \(2NR\le X_F\) 的壳上有全部零节点。取 \(R_0=X_F/(2N)\)，其余壳直接用 (5)，得 \(O(\sigma\sqrt L(\log X_F+L)L^{-400})\)，因为 \((NR_0)^{-2/L}\ll e^{-4m}\le L^{-400}\)。用第 1 节的稠密性和平方和分片费，即得
\[
 \|K_N(I-\Pi)\|\ll \sigma\big[L^{5/2}N^{-1/2}+L N^{-1/4}
       +\sqrt L(\log X_F+L)L^{-400}\big]=O(L^{-16}). \tag{7}
\]
由自伴性，\(\|K_N-\Pi K_N\Pi\|\le2\|K_N(I-\Pi)\|\)。与 Fu 的 \(\|T_N-(G_F-D_F-K_N)\|\ll L^{-16}\) 相加。正部用已证的对数模连续性及 \(\|T_N\|\ll L^2\)，得到 (1)。这里没有把未知的远端真实离散列直接舍掉。[正部扰动的具体不等式](<谱C的预解式上界与两个真实模数证书.md>)

## 5. 有限阵条目与仍需支付的回流

令 \(x_i=i/N\)。从 \(Dh\) 反解，原子 \(d_i\) 对应的权为
\[
 h_i(u)=2\pi x_i\sqrt u\sum_{s=\alpha,\beta}
       \frac{N^{-2s}}{2+2s}\max(u,x_i)^{-2-2s},\qquad
 \langle d_j,d_i\rangle=\sqrt{j/N}\,h_i(j/N).
\]
这些原子是不同断点的阶梯尾乘 \(1/u\)，故线性无关、Gram 正定。有限算术项直接依 Fu 的定义求和。连续模型每个条目使用 \(h_i,h_j\) 的两个差卷积和一个和卷积。每个 \(h_i\) 在零为 \(O_{i,N}(\sqrt u)\)，在无穷远为 \(O_{i,N}(u^{-3/2-2\alpha})\)，常数和 \(L^1\) 范数均可由显示式取得。对 \(k>2\max(x_i,x_j)\)，三个积分的绝对值总和为 \(O_{i,j,N}(k^{-3/2-2\alpha})\)；和卷积按 \(u<k/2\) 和 \(u\ge k/2\) 分开即可。由 (2)，\(k>K\) 的尾为 \(O_{i,j,N}(\sigma/\sqrt K)\)。可用紧支截断及有界统治函数给出这些非紧支权的模型表达。令 \(G\) 为原子 Gram，对固定 \(N\) 每个条目的绝对误差 \(\eta\) 转为正交坐标下的范数误差最多支付 \(\dim(\Pi)\|G^{-1}\|\eta\)。连续模型条目因此可以逐步收紧到指定精度。

若为了实际计算再把这张有限矩阵压缩到更小空间 \(P\)，远端回流须单独估计。设 \(X=A_N-tI,\ A=PXP,\ B=(I-P)XP,\ D=(I-P)X(I-P)\)，\(v\in\operatorname{ran}P\)。准确的 Schur 补含 \(B^*(D-is)^{-1}B\)。无需估计 \(\|D\|\)：把 \(X_0=A\oplus D\) 代入两次预解式恒等式，线性差块在 \(v,v\) 上为零，对实输入与实算子即有
\[
 s|\langle[(X-is)^{-1}-(A-is)^{-1}]v,v\rangle|
      \le \|B(A-is)^{-1}v\|^2 .
\]
一般复情形用 \(is,-is\) 两范数之积。全频的正部积分因而只需要这些特定试验方向朝外的列。另一充分上界来自平方根的算子凹性，
\[
 PX_+P\ \preceq\ \tfrac12[A+(A^2+B^*B)^{1/2}]
       \quad\text{在 }\operatorname{ran}P\text{ 上}.
\]
可令 \(P\) 包含要测试的 \(\Pi J\)。单独知道 \(Bv\) 不足以控制所有 \(B(A-is)^{-1}v\)；对应方向遍历 \(v\) 在 \(A\) 下的循环子空间。对 (1) 的原始巨大 \(\Pi\)，外部费用已由 (7) 与 Fu 的截断支付。剩余问题是在巨大的确定有限矩阵上，对每个充分大偶数证明中央正尾最小特征值低于 \(\sigma/4\) 并保有足够余量。原子上限为 \(N^{200\log\log N+O(1)}\)，本节未进行这种规模的对角化。

### 一个预先明确的连续模型截断

上述归一化误差可以给具体截止。把所有保留节点 \(j_i\) 从小到大排序，令 \(x_i=j_i/N\) 及
\[
 H_i=\sum_{s=\alpha,\beta}\frac{N^{-2s}}{2+2s}x_i^{-2-2s},\qquad H_{n+1}=0 .
\]
则 \(G_{ij}=2\pi x_ix_jH_{\max(i,j)}\)。所以
\[
 z^*Gz=2\pi\sum_{k=1}^n (H_k-H_{k+1})
                   \left|\sum_{i\le k} x_i z_i\right|^2 .
\]
相邻节点间距至少 \(1/N\)，保留 \(s=\alpha\) 的导数得到
\(H_k-H_{k+1}\ge N^2 X_F^{-3-2/L}\)；最后一项直接由 \(H_n\) 得同界。再用前缀和的差分范数至多 2 及 \(x_1=2/N\)，得到 \(\lambda_{\min}(G)\ge2\pi X_F^{-3-2/L}\)。

由 \(h_i\) 显式式子，在 \(x_i\) 处分开积分得 \(\|h_i\|_1\ll\sqrt{x_i}\le\sqrt{X_F/N}\)，且 \(u\ge\max(x_i,1)\) 时 \(h_i(u)\ll(X_F/N)u^{-3/2}\)，均有绝对常数。对 \(k>2X_F/N\)，每条矩阵元的三卷积绝对和 \(\ll (X_F/N)^{3/2} k^{-3/2}\)。于是把原连续模型的整数平移和截止到 \(K=X_F^{12}\)，正交矩阵范数额外成本至多
\[
 \ll \sigma N^{-3/2}X_F^{11/2+2/L}K^{-1/2}
      =\sigma N^{-3/2}X_F^{-1/2+2/L}=o(L^{-16}).
\]
这里使用 \(\dim\Pi\le X_F\)。故 (1) 中压缩的连续模型亦可换为这个预先明确的有限平移阵。平移内的一维积分可把无穷端映射到有界区间，或直接用所给幂次尾作区间求积。有效的有限化与是否有可承受的计算规模是两回事。

另外，(2) 的平均密度常数可算为 \(c_N=N/\varphi(N)\)。将 \(\prod_{p\nmid2N}(1+1/[p(p-2)])\) 与 \(\sigma_N\) 的局部因子相乘，不整除 \(N\) 的素数全部抵消，每个整除 \(N\) 的素数只留 \(p/(p-1)\)。本报告用到的是累计偏差，未从该平均密度推断真正谱尾消失。

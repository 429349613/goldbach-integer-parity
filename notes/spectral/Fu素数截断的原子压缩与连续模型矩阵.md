# Fu 素数截断的原子压缩与连续模型矩阵

对 \(N>e^{10}\) 取 \(\alpha=1/\log N<\beta=1/8\)。写出 Fu 的素数幂截断算术算子与同一有限原子空间上的连续模型压缩。各矩阵元的计算还需一维积分与无穷平移和，以下分别给其截断误差。

## 原子及其 Riesz 测试

取 \(d_j(\tau)=\sqrt{2\pi}\,j e^\tau1_{\tau\le-\log j}\)，空间权为 \(e^{2\alpha\tau}+e^{2\beta\tau}\)。原子内积和测试 \(h_j(u)=\langle d_{Nu},d_j\rangle/\sqrt u\) 均为显式分段幂。

**纸面结论。** 有限原子空间上的连续模型可任意精度计算。三平移分别绝对收敛；合并后的 \(k\) 项（含奇异级数）为 \(O_{i,j,N}(k^{-2-4\alpha}(1+\log Nk))\)。改用相邻原子差的正交格基后，除末行、末列外，每项只用有限多个平移。下面给出尾的显式常数、算术矩阵、冻结试验平面的坐标，以及有限压缩与 Fu 原算子之间还差的量。

令 \(c\in\{\alpha,\beta\}\)，\(p_c=3/2+2c\in(1,2)\)，\(\zeta_j=j/N\)。直接积分得
\[
 G_{ij}=2\pi i j\sum_c\frac{\max(i,j)^{-2-2c}}{2+2c},\qquad
 h_j(u)=\sum_c h_{j,c}(u),\quad
 h_{j,c}(u)=
 \begin{cases}
   2\pi N j^{-1-2c}\sqrt u/(2+2c),&0<u\le\zeta_j,\\
   B_{j,c}u^{-p_c},&u\ge\zeta_j,
 \end{cases}\qquad
 B_{j,c}=\dfrac{2\pi jN^{-1-2c}}{2+2c}.
\]
两支在断点相等；在 \(u\le0\) 延零。处处 \(0\le h_{j,c}(u)\le B_{j,c}u^{-p_c}\)。设 \(D h=h/2-u h'\)。由李–刘物理 Riesz 表示 \(v_h(\tau)=\sqrt u\,D h(u)/(\sqrt{2\pi}\,w_N(\tau)),\ u=e^{-\tau}/N\)，其中 \(w_N=\sum_c(Nu)^{-2c}\)。代入两支恰得 \(v_{h_j}=d_j\)：左段 \(D h_j=0\)，右段 \(v_{h_j}=\sqrt{2\pi}\,j/(Nu)\)。函数连续故不存在断点原子导数，端点取值也不影响 Hardy 内积。[李–刘原论文 §2、§7](<https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf>) · [物理公式](<谱C的真实二阶矩与素数前缀.md>)

## 1. 模型符号、平移和及尾常数

记 \(M\) 为完整的李–刘连续模型，\(n\) 偶时 \(\mathfrak S(n)=2C_2\prod_{\ell\mid n,\ell>2}(\ell-1)/(\ell-2)\)。对非负实原子测试
\[
 M_{ij}=\langle M d_j,d_i\rangle=\sum_{k=1}^{\infty}\mathfrak S(kN) I_{ij}(k),\qquad
 I_{ij}(k)=C_{ij}(k)+C_{ji}(k)-R_{ij}(k),
\]
\[
 C_{ij}(k)=\int_0^\infty h_i(y)h_j(k+y)\,dy,\qquad
 R_{ij}(k)=\int_0^k h_i(y)h_j(k-y)\,dy .
\]
这就是原式 \(\int h_i(y)[h_j(y+k)+h_j(y-k)-h_j(k-y)]dy\) 的两次变量置换，故没有额外的 \(2\)、\(N\) 或 \(2\pi\)。\(k=0\) 不在模型和中。\(M\) 本身的反射项取负；在残差 \(A-M\) 中各符号再反转一次。连续 \(k>0\) 的两差平移积分之和与反射积分相消，保留原模型的 Mellin 极点消去。

用
\[
 A_i=\|h_i\|_1=\sum_c B_{i,c}\zeta_i^{1-p_c}
        \left(\tfrac23+\tfrac1{p_c-1}\right).
\]
若 \(k>2\max(\zeta_i,\zeta_j)\)，则
\[
 |C_{ij}|+|C_{ji}|+|R_{ij}|
 \le \sum_c(1+2^{p_c})(A_iB_{j,c}+A_jB_{i,c})k^{-p_c}.
\]
反射积分只须在 \(k/2\) 分割，分别使较大物理坐标进入精确幂次尾。对所有偶数 \(n\)，\(\mathfrak S(n)\le n/\varphi(n)\le\zeta(2)(1+\log n)\)：第一步将没有整除 \(n\) 的 Euler 因子放宽到 1；第二步用 \(p/(p-1)=(1+1/p)/(1-1/p^2)\) 及 \(\sum_{d\mid {\rm rad}(n)}1/d\le1+\log n\)。因此三平移独立求和都绝对收敛。

为了将紧支光滑模型式延拓到 \(h_j\)，先在两端截断，在 \(\zeta_j\) 附近光滑化；所得函数可统一由固定倍数的 \(h_j\) 上托。由 \(\|v_h\|^2=(2\pi)^{-1}\int |Dh(u)|^2/w_N\,du\)，左截止的导数误差由 \(h_j=O(\sqrt u)\) 支付，右截止用 \(h_j=O(u^{-3/2-2\alpha})\) 支付；中间连续折点在局部 \(H^1\) 内光滑逼近。故 \(v_h\to d_j\) 强收敛。上面独立的绝对收敛界给模型级数的支配收敛，从而此延拓使用实际的有界模型算子。

**合并符号后的尾。** 将 \(R_{ij}\) 在 \(k/2\) 分割，得到
\[
 I_{ij}(k)=\sum_{(a,b)=(i,j),(j,i)}
 \left[\int_0^{k/2} h_a(y)\{h_b(k+y)-h_b(k-y)\}\,dy+
       \int_{k/2}^{\infty}h_a(y)h_b(k+y)\,dy\right].
\]
因此
\[
 |I_{ij}(k)|\le\sum_{c,d} B_{i,c}B_{j,d}\,\mathcal D(p_c,p_d)\,
     k^{-(p_c+p_d-1)},\qquad
 \mathcal D(p,q)=2^{p+q}
 \left(\frac q{2-p}+\frac p{2-q}\right)+
 \frac{2^{p-1}}{p-1}+\frac{2^{q-1}}{q-1}.
\]
前段用 \(|(k+y)^{-q}-(k-y)^{-q}|\le2qy(k/2)^{-q-1}\)，积 \(y^{1-p}\)；后段用 \((k+y)^{-q}\le k^{-q}\) 并积 \(y^{-p}\)。这里 \(p_c<2\) 很重要。对整数 \(K\ge\max(1,2\zeta_i,2\zeta_j)\)，完整模型未算的绝对误差有显式界
\[
 \zeta(2)\sum_{c,d}B_{i,c}B_{j,d}\mathcal D(p_c,p_d)
 K^{-b}\left(\frac{1+\log(NK)}b+\frac1{b^2}\right),
 \qquad b=p_c+p_d-2 .
\]
这是递减函数 \(x^{-1-b}(1+\log Nx)\) 的积分界。最慢的 \(b=1+4\alpha\)。

**有限项的区间计算。** \(C_{ij}\) 在 \(y=\zeta_i,\zeta_j-k\) 处分段，\(R_{ij}\) 在 \(y=\zeta_i,k-\zeta_j\) 处分段，只留落在积分域内的断点。每段、每种 \(c,d\) 都是两个明确单调的幂之积，取两个因子的端点区间后相乘，即得可逐步细化的上下黎曼和。取 \(T>\max(1,\zeta_i,\zeta_j)\)，\(C_{ij}\) 在 \(y>T\) 的尾至多 \(\sum_{c,d}B_{i,c}B_{j,d}T^{1-p_c-p_d}/(p_c+p_d-1)\)。\(\mathfrak S(kN)\) 的有限乘积直接分解整数 \(kN\)；若双生素数常数仅乘到整数 \(P\ge3\)，剩余积落在 \([(P-1)/P,1]\)，下端来自对全部整数的望远镜乘积。如此每个有限矩阵元都能作任意给定绝对精度的包围。

## 2. 只剩末行末列需要无穷级数的正交格基

设所用原子是 \(j_1<\cdots<j_s\)。写 \(Q(j)=2\pi\sum_c j^{-2-2c}/(2+2c)\)，令
\[
 e_a=d_{j_a}/j_a-d_{j_{a+1}}/j_{a+1}\quad(a<s),\qquad e_s=d_{j_s}/j_s .
\]
这些向量在 \(\tau\) 上有互不相交的区间支撑；\(\|e_a\|^2=Q(j_a)-Q(j_{a+1})\)，末项平方范数为 \(Q(j_s)\)。故 \(G\) 正定，且无需先将近邻原子当成正交。测试函数 \(g_a=h_{j_a}/j_a-h_{j_{a+1}}/j_{a+1}\) 对 \(u\ge j_{a+1}/N\) 恒为零，因为 \(B_{j,c}/j\) 与 \(j\) 无关；末格测试为 \(g_s=h_{j_s}/j_s\)。

当 \(a,b<s\)，只须算到 \(k\le(j_{a+1}+j_{b+1})/N\)，之后三平移全部为零。对 \(a<s,b=s\)，取 \(S=j_{a+1}/N,\ k>2j_s/N\)，只剩 \(\int_0^S g_a(y)[g_s(k+y)-g_s(k-y)]dy\)，绝对值至多
\[
 2\!\left(\int_0^S y|g_a(y)|\,dy\right)
   \sum_c (B_{j_s,c}/j_s)\,p_c\,2^{p_c+1}\,k^{-p_c-1}.
\]
这里的矩可按分段幂直接积分，或用 \(S(A_{j_a}/j_a+A_{j_{a+1}}/j_{a+1})\) 放宽。仅末末元用 §1 的 \(k^{-2-4\alpha}\) 合并界。归一化格基时各条界再分别除以对应的两个格范数。

## 3. 有限算术矩阵、广义谱与冻结平面

取 \(m=\max(1,\lceil100\log\log N\rceil),\ X=N^{2m}\)。Fu 的权 \(w_X(n)\) 在 \(n\le\sqrt X\) 等于 1，在 \(\sqrt X<n\le X\) 等于 \(\log(X/n)/\log\sqrt X\)，其余为 0。取所有满足 \(n\le X,(n,N)=1,\Lambda(n)w_X(n)\ne0\) 的原子作有限集 \(J_0\)。令 \(D\) 为从系数空间到 Hardy 空间的合成映射 \(Dx=\sum_{n\in J_0}x_n d_n\)，则 \(D^*D=G\)。置
\[
 q_n=\Lambda(n)w_X(n)/\sqrt n,\qquad
 K_{nm}=q_nq_m
 [\,1_{n\equiv m\ (N)}-1_{n\equiv-m\ (N)}-1_{n=m}\,].
\]
\(2/\varphi(N)\) 的奇特征正交给前两项，Fu 的截断对角给最后一项，故截断算术算子恰为 \(DKD^*\)，无需另除 \(N\)。\(N>2\) 且剩余可逆时 \(K_{nn}=0\)，这是符号及归一化的一个核对。若只取较小试验索引 \(I\subset J_0\)，须用交叉矩阵 \(G_{I,J_0}K_{J_0,J_0}G_{J_0,I}\)，不能删除全部其他求和原子再算压缩。Fu 的素数 Gram 算子 · 实际对角向量及系数

令 \(P=DG^{-1}D^*\) 为正交投影。对 Fu 的 \(\widetilde T=DKD^*-M\)，
\[
 A=D^*\widetilde T D=GKG-(M_{ij}),\quad A x_\ell=\lambda_\ell Gx_\ell,\qquad
 x_\ell^*Gx_h=\delta_{\ell h}.
\]
等价地，标准 Hermitian 矩阵为 \(G^{-1/2}AG^{-1/2}\)。\(Dx_\ell\) 是 \(P\widetilde T P|_{P H}\) 的规格化本征向量。若矩阵元误差上界为 \(\varepsilon_{ij}\)，归一前可用 \(\|G^{-1}\|\max_i\sum_j\varepsilon_{ij}\) 界住本征值误差；直接在规格化格基中则用行和误差即可。重根时冻结平面的贡献应按整个本征空间求和。

令 \(J a=a_0v_{f_0}+a_1v_{f_1}\)，\(B=D^*J\) 的矩阵为
\[
 B_{nr}=\sqrt{n/N}\,f_r(n/N)\quad(r=0,1),\qquad PJ=DG^{-1}B .
\]
在正交格基中只需相邻 \(B_{j_a,r}/j_a\) 作差再除以格范数。令 \(\widehat T=P\widetilde T P\) 在 \(P^\perp H\) 上取零，对 \(t>0\) 有精确的有限公式
\[
 J^*(\widehat T-tI)_+J=\sum_{\lambda_\ell>t}(\lambda_\ell-t)
              B^*x_\ell x_\ell^*B .
\]
冻结题实单位方向的最小值用该二阶实对称矩阵的最小本征值，单位长度指 \(a\in\mathbb R^2\) 的欧氏范数。[冻结平面与目标高度](<谱C的真实二阶矩与素数前缀.md>)

**可传回原算子的结论。** \(\widehat T=DKD^*-PMP\) 为有限秩；Fu 实际的 \(\widetilde T=DKD^*-M\) 还保有完整连续模型。Fu 控制的是 \(\|T-\widetilde T\|\le C L^{-16}\)，未包括 \(\|M-PMP\|\)。故本页给的是 Fu 算子的真实有限压缩及该压缩的正部；要把数值作为原题的逐向量正部上界，还须控制模型在格外的作用或另给经过核验的预解误差。对任意真实有限 Ritz 本征方向，标量 Jensen 可给完整正部的单方向下界；这不提供所需的上界。截止 \(X\) 随 \(N\) 巨大，计算方案在原则上有限，未宣称已对实际 \(X\) 全量数值算谱。Fu 保留完整模型的定义及误差

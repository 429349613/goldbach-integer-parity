# 谱 C 的一次矩最优下界与真模数全段核验

**结论（纸面推导与区间计算）**　把原题库的两枚权加入更大的试验空间，给出其中全部真实的一次矩，包括所有交叉项。即便再要求紧性、自伴性、已知的全局 Hilbert–Schmidt 上界，只凭这些数据能逐点判 C 为假的门槛，恰好仍是公开的 $\lambda_{\min}(L_N)>\sigma_N/4$。这个结论容许覆盖随 $N$ 增长的 Fourier 区间，明确尺度见 §3。下述完成算子只用于界定这些数据的推论。冻结题还指定真实算子的完整算术核。

## 1　最优性针对哪个判决

沿用冻结的 $J=J_N:\mathbb R^2\to H_N$、$U$、$t=\sigma/(4U)$、$\sigma=\mathfrak S(N)$，令 $Q=\operatorname{Re}J^*J$、$L_N=\sigma I-B_N-tQ$。真实的 $H_N=\operatorname{Re}J^*(T_N-t)_+J$ 满足 $H_N\succeq L_N$ 且 $H_N\succeq0$。C 要求所有充分大的合格偶数满足 $\lambda_{\min}(H_N)\le\sigma/4$。令 $P$ 投影到试验空间 $V\supset\operatorname{ran}J$，$D=PT_NP|_V$。取实系数，复化和真实共轭相容。$D$ 给出 $V$ 中每一对向量的一次矩。冻结题 · 勘查 §7.4

**扩张引理。** 固定单位向量 $e\in V$、实数 $s$，写 $\alpha=\langle(D-s)e,e\rangle$、$r=\|(1-ee^*)De\|$。若 $\alpha\ne0$，存在保持 $D$ 的紧自伴扩张 $\widetilde T$，使 $\langle(\widetilde T-s)_+ e,e\rangle=\alpha_+$，并有
$$
\|\widetilde T\|_{\rm HS}\ll\|D\|_{\rm HS}+|s|+r^2/|\alpha|.\tag{1}
$$
若 $r=0$ 直接取 $D$。否则令 $f=(De-(s+\alpha)e)/r$。在 $(e,f,W)$ 上的真实压缩为
$$
D=\begin{pmatrix}s+\alpha&r&0\\r&d&u^*\\0&u&D_W\end{pmatrix}.
$$
添一个正交单位向量 $g$，置 $f_\pm=(f\pm g)/\sqrt2$。新算子在 $(e,f_+)$ 与 $(f_-,W)$ 上的两个对角块分别取
$$
\begin{pmatrix}s+\alpha&\sqrt2r\\\sqrt2r&s+2r^2/\alpha\end{pmatrix},\qquad
\begin{pmatrix}2d-s-2r^2/\alpha&\sqrt2u^*\\\sqrt2u&D_W\end{pmatrix}.
$$
压回 $V$ 即为 $D$。第一个块减 $sI$ 后秩一且与 $\alpha$ 同号，给出精确等号。其余只改有限秩项，逐块即得 (1)，外部剩余维度可作零延拓。这项构造控制**完整算子先取正部**的结果。

取 $L_N$ 最小特征值的实单位方向 $a$，$v=Ja$，$q=\|v\|^2$，$e=v/\sqrt q$，$m=\langle(D-t)e,e\rangle=\lambda_{\min}(L_N)/q$。$q$ 上下各有一个与大 $N$ 无关的正常数，这来自两枚固定权在真实 Riesz 范数下的正定极限 Gram。若 $|m|\ge\sigma/(16q)$，引理取 $s=t$，所得 $\langle(\widetilde T-t)_+v,v\rangle=q\max(m,0)$。若 $|m|<\sigma/(16q)$，取 $s=t-\sigma/(8q)$。此时 $\alpha\in[\sigma/(16q),3\sigma/(16q)]$，谱定理给 $\langle(\widetilde T-t)_+v,v\rangle\le q\alpha\le3\sigma/16$。因此每当 $\lambda_{\min}(L_N)\le\sigma/4$，都能完成到**满足**该模数 C 门槛的算子，连等号点也包含。反之若 $\lambda_{\min}(L_N)>\sigma/4$，所有扩张都违反该门槛。

## 2　同一批真矩阵元也容许相反裁决

令 $q_* = \lambda_{\min}(Q)>0$，选等距同构 $U_0:\mathbb C^2\to\operatorname{ran}_{\mathbb C}J$。在 $V\oplus\mathbb C^2$ 取
$$
T_R=\begin{pmatrix}D&R U_0\\R U_0^*&0\end{pmatrix},\qquad R=4(\|D\|+t+\sigma/q_*).
$$
仍压回完整的 $D$。对 $X=T_R-t$，有 $\|X\|\le M=R+\|D\|+t$。利用 $x_+\ge(x+x^2/M)/2$（$|x|\le M$），以及 $\|Xv\|^2\ge R^2\|v\|^2$，所有冻结方向的正尾至少为
$$
\frac{\|v\|^2}{2}\left(\frac{R^2}{M}-(\|D\|+t)\right)\ge\frac{11R}{40}\|v\|^2>\sigma/4\qquad(v=Ja,\ |a|=1).
$$
该扩张的 HS 范数至多 $\|D\|_{\rm HS}+2R$。所以若公开下界没有越线，中央及跨区间一次矩可以同时容许一个通过及一个未通过的模型。这项不确定性明确保留了题中双方向、严格性和正部的顺序。

若另有某个具体模数的数值谱端点 $-M_-I\preceq X=T-t\preceq M_+I$，$M_\pm>0$，有限维试验空间的最优约束可精确写出。置 $A=D-tI$，$Y=PX_+P|_V$，则其可行域恰是
$$
Y\succeq0,\qquad Y-A\succeq0,\qquad Y/M_++(Y-A)/M_-\preceq I.\tag{*}
$$
必要性由谱定理逐点验证。反过来令 $E_+=Y/M_+$、$E_-=(Y-A)/M_-$、$E_0=I-E_+-E_-$，用等距嵌入 $z\mapsto(\sqrt{E_+}z,\sqrt{E_-}z,\sqrt{E_0}z)$ 压缩三点谱 $\operatorname{diag}(M_+I,-M_-I,0)$ 即可实现。这里是有限维且只约束算子范数；若另外有数值 HS 限，还需按重数计算，§1 避免了复制整个维数。给指定方向的完整二阶矩 $b=\|Xv\|^2$、一阶矩 $m=\langle Xv,v\rangle$ 后，符合该两端点的标量谱测度对正部的**最优下界**是
$$
\max\left(0,m,\frac{b+M_-m}{M_++M_-}\right).
$$
因为 $x^2\le M_+x_++M_-(-x)_+$。若第三项占优，用端点 $M_+,-M_-$ 及 0 分配质量以匹配一二阶矩，剩余在 0 的质量非负由可行性 $b\le(M_+-M_-)m+M_+M_-\|v\|^2$ 保证。若 $m$ 或零占优，则 $m\ne0$ 时在 $b/m$ 及 0 上放质量即可，可行性保证 $b/m$ 在对应半轴的端点以内。$b=m=0$ 只需 0。此处必须给出真实二阶矩或足够强的单侧界，光有试验空间内的列投影不能代替它。Fu 对实际截断算子的 $O((\log N)^{-16})$ 误差在上述一次矩证书中没有被设为零；证书直接计算精确算术配对。若把完整截断核作为额外输入，两类模型不必匹配它，已有的正部误差仍须支付。[真实截断误差的正部传递](<谱C的预解式上界与两个真实模数证书.md>)

## 3　恢复真实跨尺度压缩，同时支付全局范数预算

取 $2\le L\le(\log N)^d$，$d$ 固定，$K=[1/L,L]$。令 $V$ 是全体 Fourier 密度支撑于 $u=e^{-\tau}/N\in K$ 的真实 Hardy 子空间。以下界对这整个无限维空间一致，特别包括任意挑出的跨区间混合矩。若区间需要包含两枚冻结权，取 $L\ge3$。写 $w(\tau)=(Nu)^{-2/\log N}+(Nu)^{-1/4}$，在 $K$ 上 $w\le2$。令 $G=\sqrt{2\pi}\,wv/\sqrt u$，则 $\|G\|_{L^2(du)}\le\sqrt{4\pi}\|v\|_H$。用上端条件解 $f/2-uf'=G$，得到
$$
 f(x)=\sqrt{x}\int_x^L G(s)s^{-3/2}ds\quad(0<x<L),\qquad f(x)=0\quad(x\ge L).
$$
把 $G$ 在 $K$ 外取零。于是对单位 $v$，点值泛函 $\ell_x(v)=f(x)$ 满足 $\|\ell_x\|\ll x^{-1/2}$ 于 $x\in K$，且 $\|\ell_x\|\ll L\sqrt{x}$ 于 $x<1/L$。低端的 $f$ 是某常数乘 $\sqrt{x}$。该补足处理了普通紧支撑试验权在 $K$ 中漏掉的余维一方向。把 $G$ 先作光滑逼近，再截掉 $f$ 在 $(0,\epsilon)$ 的尾部。对固定 $N$，截点引入的 $Df$ 在 $[\epsilon,2\epsilon]$ 上为 $O(\sqrt\epsilon)$（常数可依 $f,N$），因 $w^{-1}$ 在该段最终有界，Riesz 范数误差趋零。另在 Mellin 式的有限算术和及连续模型积分中取极限，得到相同的和差表示。[上一报告 §2、§4–5](<漏点正谱秩的中心压缩界.md>)

按上一报告 §5，每个 $1\le h\le2L$ 产生 $n\pm m=\pm hN$ 的真实素数幂配对与相应连续模型。对各项的绝对系数，把两个坐标边缘平均成正测度 $\mu$。在 $I=[x,2x]\cap K$ 有 $\mu(I)\ll_d xL\sigma$，在 $(0,1/L)$ 有 $\mu(0,1/L)\ll_d\sigma$。低端用长 $N/L$ 的整数区间做同一二维上筛。若两端允许小于筛限 $z=(xN)^{1/100}$ 的真素数，在任一条线性式上至多有 $O(z)$ 个这种整数，附加权误差是 $O(z\log^2(LN)/N)=o(1/L)$，逐移位一致。高次素数幂的 $O(\sqrt{LN}\log^2(LN)/N)$ 同样可付。连续主项的坐标质量逐条为 $O(|I|\mathfrak S(hN))$。这些界保留了真实 $\Lambda\Lambda$ 和。[Ford 二维上筛，定理 2.4](<https://ford126.web.illinois.edu/sieve2023.pdf#page=18>)

每条离散或连续配对给 $\ell_x^*\ell_y$ 的秩一项，其迹范数至多 $(\|\ell_x\|^2+\|\ell_y\|^2)/2$。以 dyadic 区间求和，低端另付 $L\mu(0,1/L)$，得
$$
 \|D\|_{\rm HS}\le\|D\|_1\ll_d L\sigma\log(2L).\tag{2}
$$
沿冻结方向还可省去 $L$ 的平方损失。$e=Ja/\sqrt q$ 的物理函数及其范数一致有界，支撑于 $[3/8,5/8]$。以它固定一端进行配对，另一端若存在则 $y\asymp h$，含 $h=1$。每条移位在中央的算术及连续绝对质量 $\ll_d \mathfrak S(hN)$。故
$$
 r\le\|De\|\ll_d \sum_{h\le2L}\frac{\mathfrak S(hN)}{\sqrt h}\ll_d\sigma\sqrt L.\tag{3}
$$
末步用 $\sum_{h\le H}\mathfrak S(hN)\ll H\sigma$ 及分部求和。代 (2)、(3) 入 (1)，两类完成均有 HS 范数 $O_d(L\sigma\log(2L))$。特别取 $k=\lfloor\log^2 N\rfloor$、$L=k/(\log k)^3$，由 $\sigma\ll\log\log N$ 得 $O(\log^2 N/\log\log N)=o(\log^2 N)$。因此李–刘的 $O(\log^2N)$ 全局 HS 界，即使常数事先固定，也无法在充分大的 $N$ 分辨上述完成。原算子在 $K$ 以外的真实矩阵元、真实向量二阶矩及更高谱信息并未被两种模型强制保留。[李–刘定理 6.2](<https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=36>)

## 4　无界多个真实模数同时容许两种完成

冻结第一枚权 $F_0$ 有 $\int F_0^2=1$。有两个独立的一阶平均
$$
 \sum_{X<N\le2X,\ 2\mid N}(B_N)_{00}\sim X,\qquad
 \sum_{X<N\le2X,\ 2\mid N}\sigma_N\sim X.\tag{4}
$$
第一式先写 $N=n+m$，积分域是 $X<n+m\le2X$、$n/(n+m)\in [3/8,5/8]$。按素数定理，缩放的 von Mangoldt 测度在该紧区间上弱收敛到 Lebesgue 测度，乘积测度也收敛，域边界测度为零。换坐标 $r=n+m,u=n/r$ 的 Jacobian 为 $r$，正好消掉 $1/N$，得到 $X\int F_0^2=X$。漏的奇数和含一个 2 的幂，贡献 $o(X)$。不互素的两素数幂有同一素底，两个指数均为 1 时只剩对角，去除后的其他对至多 $O(\sqrt X\log^2X)$，乘 $O(\log^2X/X)$ 后也为 $o(X)$；对角同样为 $o(X)$。第二式写 $\sigma_N/(2C_2)=\sum_{d\mid N,\ d\ {\rm odd}}g(d)$，$g(d)=\mu^2(d)\prod_{p\mid d}(p-2)^{-1}$。偶数区间中 $d$ 的倍数有 $X/(2d)+O(1)$ 个，$\sum_{d\le2X}g(d)\ll\log X$，而 $C_2\sum_{d\text{ odd}}g(d)/d=1$，给出第二式。

事实上每个充分大 dyadic 区间中有 $\gg X$ 个偶数满足 $(B_N)_{00}\ge0.9\sigma_N$。记这些偶数为 $S$。§3 的中央二维上筛给 $(B_N)_{00}\ll\sigma_N$，由 (4) 得 $\sum_{N\in S}\sigma_N\gg X$。又有 $\sum_{X<N\le2X,\ 2\mid N}\sigma_N^2\ll X$，因平方后的局部因子为 $1+2/(p-2)+1/(p-2)^2$，按平方自由约数展开再用倍数数目 $\ll X/d$，其均值的 Euler 积收敛。Cauchy–Schwarz 给 $|S|\gg X$。在这些实际 $N$ 上，$\lambda_{\min}(L_N)\le (L_N)_{00}\le0.1\sigma_N$。在项目的逐模局部 GRH 前提下，§1–3 的两种完成在这样一组正下密度的模数上同时存在。此结论关乎观测数据的辨别力，未给真实 $T_N$ 指派其中任一完成。

## 5　覆盖 22,028 至 500,000 的有向区间证书

第一轮剩下 13 个 $N$，依次为 24758、26098、26482、27458、27986、28192、31216、34066、35452、36802、40834、46976、68608。计入冻结的真实 Gram 移位 $Q/(4U)$ 后，用 65,000 格实球积分并含端部误差，对每个模数证明一个对角元严格超过 $161/200$，或移位矩阵减 $161I/200$ 后行列式严格为负。$N=26482$ 的第二个对角元减去 $161/200$ 为 $[0.001\mathbin{\pm}0.000668]$。完整运行的末行是 `238987 even moduli [22028, 500000] certified at 1-161/200.`

通过未移位判别的模数再减去 $tQ$，在所选的非零方向严格下降。§1–3 给相应一次矩约束的最优判决以及充分大 $N$ 的范数代价。全核正部未被有限区间计算替代。本文未作 Lean 形式化。

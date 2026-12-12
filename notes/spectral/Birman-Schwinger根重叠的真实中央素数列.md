# Birman–Schwinger 根重叠的真实中央素数列

**证据等级为纸面推导。** 对充分大合格偶数 \(N\) 使用冻结的局部 GRH，写 \(L=\log N,\ \sigma=\mathfrak S(N),\ t=\sigma/(4U),\ T=FF^*-V,\ V=D+M\)。\(F\) 的列是原奇特征对数导数的归一化列，\(D\) 为正素数幂对角、\(M\) 为原连续模型。已证 \(V\succeq-o(\sigma)I\)，因此对 \(\lambda\ge t\) 背景预解 \(W_\lambda=(V+\lambda I)^{-1}\) 真正可用。记 \(v_f=J_N f\) 为某一冻结实方向。[已证的背景一侧界和根空间公式](<正极点在一个冻结方向的全列预算与可见谱项数.md>)

本文在 \(t<\lambda\le L^{1-\delta}\) 的全部真实 Birman–Schwinger 根上，把冻结向量的背景预解重叠同时换成有限个**普通中央真素数的角色和**。算术权中不含 \(\log p\)，高次幂有幂次小的总误差。误差针对根投影的自然斜率归一化，由同一个真实空间上的谱正交一次支付。它不能控制剩余角色向量在根空间上的相位，或不带任何另给信息时判断完整正部。

## 用正对角的一阶平均构造试验列

对中央测试 \(h\) 置 \(D_1h=h/2-u h'\)，\(w(u)=(Nu)^{-2/L}+(Nu)^{-1/4}\)。对实函数使用下式；复函数用相应共轭。若 \(g\) 紧支于 \(I=[3/8,5/8]\)，其 Riesz 列的精确配对为
\[
  \langle v_g,v_h\rangle
   =\frac1{2\pi}\int_I\frac{D_1g\,D_1h}{w}du
   =\int_I A_Ng(u)h(u)du,\qquad
  A_Ng=\frac1{2\pi}\left[\frac{D_1g}{2w}
                       +\left(\frac{uD_1g}{w}\right)'\right].             \tag{1}
\]
在固定中央窗上 \(w,w^{-1}\) 的任意固定阶导数一致有界。对任意固定 \(k\ge0\) 定义
\[
 h_{-1}=f,\qquad h_j=\frac{A_N h_{j-1}}{\log(Nu)}
              \quad(0\le j\le k),\qquad z_j=v_{h_j}.
\]
这些函数保持同一中央紧支，且每个固定阶 \(b\) 均有 \(\|h_j\|_{C^b}\ll_{b,k,f}L^{-j-1}\)，故 \(\|z_j\|\ll L^{-j-1}\)。这里不要求 \(h_j\) 镜像对称；原来的冻结输入仍是 \(f\)。

真实背景作用满足
\[
              r_j=z_{j-1}-V z_j,qquad
              \|r_j\|\ll_{k,f}(\sigma+N^{-1/2}L^3)L^{-j-1},
                \qquad z_{-1}=v_f.                                      \tag{2}
\]
为证，真实对角与 \(v_h\) 配对为 \(N^{-1}\sum^*\Lambda(n)^2 h_j(n/N) h(n/N)\)。本模 GRH 含 Riemann 假设，\(\sum_{n\le x,(n,N)=1}\Lambda(n)^2=\int_1^x\log u\,du+O(\sqrt{x}\log^3(2xN))\) 对 \(x\asymp N\) 成立，由加权 PNT、素数高次幂及 \(p\mid N\) 的底数逐项还原。将和换成 \(\int_I\log(Nu) h_j(u)h(u)du\) 的误差由一次分部及固定区段的 \(H^1\) 嵌入统一上界为 \(O(N^{-1/2}L^3\|h_j\|_{C^1}\|v_h\|)\)。具体地 \(\|h\|_{H^1(I)}\ll\|v_h\|\)，可由 \(h(u)=\sqrt{2\pi u}\int_u^\infty v_h(y)w(y)dy/y^2\) 及原 Riesz 导数公式直接获得。积分恰是 (1) 的 \(\langle z_{j-1},v_h\rangle\)。

连续模型对任一中央光滑 \(h_j\) 有 \(\|M z_j\|\ll\sigma \|h_j\|_\infty\)；这用到所有物理格。在相邻完整格中，用同一 \(\sigma(mN)\) 配 \(\sqrt{m-u}h_j(u)\) 和 \(\sqrt{m+u}h_j(u)\)，差至多 \(C m^{-1/2}\|h_j\|_1\)。末格、首格和未配上的边界项直接积分。因为 \(\sigma(mN)/\sigma\ll_\epsilon m^\epsilon\)，全前缀 \(Y\gg1\) 满足 \(O_\epsilon(\sigma \|h_j\|_\infty(1+Y)^{1/2+\epsilon})\)；在 \(Y<3/8\) 为零。用完整物理密度 \(2\pi w(Y)dY/Y^3\) 积分即可，\(0<\epsilon<1/2\)。由紧支测试稠密得到 (2) 的整个 Hilbert 范数。[真实素数幂对角和余项](<真实素数幂对角在全空间支付模型极点.md>) · [不对称中央输入的完整模型](<真实中央配对给首步复预解的方向性节省.md>)

## 同时支付根空间上的斜率与所有误差

取 \(K_\lambda=F^*W_\lambda F,\ H_\lambda=F^*W_\lambda^2 F=-K'_\lambda,\ E_\lambda=1_{\{1\}}(K_\lambda)\)。对于每个真根，记 \(P_\lambda\) 为 \(T\) 的 \(\lambda\) 特征投影，设
\[
       U_\lambda=W_\lambda F E_\lambda
        (E_\lambda H_\lambda E_\lambda|_{\operatorname{ran}E_\lambda})^{-1/2}.
\]
此映射从整块根空间等距满射到 \(\operatorname{ran}P_\lambda\)，因此 \(U_\lambda U_\lambda^*=P_\lambda\)。在下式将
\[
 B_\lambda=(E_\lambda H_\lambda E_\lambda|_{\operatorname{ran}E_\lambda})^{-1/2}E_\lambda
\]
看成由全角色系数空间映到根空间的算子。关键恒等式为
\[
        B_\lambda F^* W_\lambda= U_\lambda^*,\qquad
        B_\lambda y=U_\lambda^*F y
                       \quad\text{对任意角色向量 }y.                    \tag{3}
\]
第二式由 \(E_\lambda K_\lambda=E_\lambda\) 成立。尤其 \(B_\lambda y\) 可能很大时，其跨全部真实根的费用仍有 \(\sum_\lambda\|B_\lambda y\|^2\le\|Fy\|^2\)，无需假定不同 \(E_\lambda\) 本身正交。

记 \(Z_\lambda=\sum_{j=0}^k(-\lambda)^j z_j\)。将 (2) 相加后
\[
 v_f-(V+\lambda)Z_\lambda
    =\sum_{j=0}^k(-\lambda)^j r_j+(-\lambda)^{k+1}z_k .
\]
令 \(\|d\|_{t,\Lambda}^2=\sum_{t<\lambda\le\Lambda}(\lambda-t)\|d_\lambda\|^2\)，数不同根并保留其整块重数。三角不等式和每个固定列的 \(P_\lambda\) 正交性给
\[
 \left\| B_\lambda F^*W_\lambda v_f-
                      \sum_{j=0}^k(-\lambda)^j B_\lambda F^*z_j
    \right\|_{t,\Lambda}
 \le \sqrt\Lambda\left(\sum_{j=0}^k \Lambda^j\|r_j\|
                                            +\Lambda^{k+1}\|z_k\|\right).    \tag{4}
\]
对任意固定 \(0<\delta<1\)，取 \(\Lambda\le L^{1-\delta}\) 并令 \((k+1)\delta>(1-\delta)/2\)，则 (4) 为 \(o(1)\)。左边比较的是加权重叠的平方根，因此若主量达到固定 \(O(\sqrt\sigma)\) 门槛并保留余量，此误差可支付；并非对任一可能很大的未控主量都直接断言平方误差 \(o(1)\)。

## 只需给根的显式算术系数

写 \(g_j=A_Nh_{j-1}\)，它在 \(I\) 上的每个固定阶光滑范数为 \(O_{k,f}(L^{-j})\)。使用原始奇角色归一，\(F^*z_j\) 的第 \(\chi\) 个系数是（按内积约定可全部共轭）
\[
 \sqrt{\frac{2}{N\varphi(N)}}\sum_{aN\le n\le bN}
            \frac{\Lambda(n)}{\log n}\,g_j(n/N)\overline{\chi(n)},
                 \quad a=3/8,\quad b=5/8 .                               \tag{5}
\]
下面将 (5) 的和仅取普通素数，记所得系数向量为 \(y_j\)。每颗素数系数就是 \(g_j(p/N)\)，无 \(\log p\) 权；\(p^d,d\ge2\) 的原系数是 \(g_j(p^d/N)/d\)。中央区最多 \(O(\sqrt N L)\) 个这类整数，且全部位置模 \(N\) 两两不同。乘法正交给
\[
  \|F^*z_j-y_j\|_2\ll_{f,k}N^{-1/4}\sqrt L\,L^{-j}.
\]
结合 (3)，在 (4) 的右端仅需另付
\(\sqrt\Lambda\,\|F\|\sum_{j\le k}\Lambda^j\|F^*z_j-y_j\|_2\)，因 \(\|F\|\le({\rm tr}\,G)^{1/2}\ll L\)，在该范围为幂小。于是可将 (4) 中全部 \(F^*z_j\) 替换为 (5) 中的普通真素数部分。结果不需要新模数扫描或估计逆预解作用在任意候选试验空间的条件数。

对每个单独的奇角色，真实局部 GRH 的光滑显式公式给 \(\left|\sum_n\Lambda(n)h_j(n/N)\bar\chi(n)\right|\ll_{f,k}\sqrt N L\,L^{-j-1}\)，非本原删去的中央素数幂亦可吸收。对普通素数版 \(y_j\)，直接删高幂逐角色至多 \(C_{f,k}\sqrt N L^{-j}\)（平方幂最多 \(\sqrt N\) 个，更高幂总数 \(O(N^{1/3}L)\)）。因此
\[
     \|y_j\|_\infty\ll_{f,k}\varphi(N)^{-1/2}L^{-j},\qquad
     \|y_j\|_2\ll_{f,k} L^{-j-1/2}.
\]
后一式再用单位群正交及中央素数 \(\ll N/L\)。例如，对任意固定角色集 \(S\)（允许随 \(N\) 或已知真根资料变化），把全部 \(y_j\) 的 \(S\) 上坐标置零，额外的总加权重叠误差至多
\[
       C_{f,k}\sqrt\Lambda\,L\sqrt{|S|/\varphi(N)}
                         \sum_{j=0}^k(\Lambda/L)^j .                     \tag{6}
\]
故在上述根带内，在任意 \(|S|\le\varphi(N)L^{-3-\epsilon}\) 的字符中不可能独自携带一个常量级冻结重叠。该结论按目前使用的完整 Hardy 范数上界逐 \(N\) 成立，\(S\) 中的真实根坐标无需彼此假定独立。若各根仅涉及不同的集合，(6) 只能直接用于它们的并集或另用分根估计。另须留意 \(A_N f\) 一般并非镜像偶函数，不能在两端同时为素数的轨道上无条件删掉 (5) 的差值。

## 真背景范数与高根的共同斜率

实际上完整背景满足 \(\|V\|_{\rm op}\ll L\)。极点 \(O(L)\) 和正则项 \(O(\sigma)\) 的算子界已经在两条真实 Hardy 边界上取得；下面只需改进正对角 \(D\) 的算子范数。单边界 \(b=1/L,1/8\) 上，正对角的二次型为
\[
 \sum_{(n,N)=1}\frac{\Lambda(n)^2}{n^{1+2b}}
         \left|\int \frac{g(t)}{1+b\pm it}\,e^{\pm it\log n}dt\right|^2 ,
\]
共轭约定不影响范数。测度 \(\sum \Lambda(n)^2 n^{-1-2b}\delta_{\log n}\) 在每个对数单位段 \([x,x+1]\)、\(x\ge0\) 的质量 \(\ll (1+x)e^{-2bx}\ll L\)，由 \(\sum_{n\le X}\Lambda(n)^2\ll X\log(2X)\)。括号中的 Fourier 函数 \(G\) 有 \(\|G\|_{H^1(\mathbb R)}\ll\|g\|_2\)，由分母及 Plancherel 得到。按单位段用一维 Sobolev 控 \(\sup |G|^2\)，就有此正二次型 \(\ll L\|g\|^2\)。对两个边界分量的和再用 \(|A+B|^2\le2|A|^2+2|B|^2\)，所以 \(\|D\|_{\rm op}\ll L\)。[真实对角秩一列和两线归一](<全域真实Beta模型的迹类与去极点估计.md>)

记 \(V\succeq-\epsilon_N I\)，\(\epsilon_N=o(\sigma)\)。由于
\[
 \frac{W_\lambda}{\lambda+CL}\preceq W_\lambda^2
                \preceq\frac{W_\lambda}{\lambda-\epsilon_N}
\]
且 \(E_\lambda F^*W_\lambda FE_\lambda=E_\lambda\)，在每个根空间上，
\[
 (\lambda-\epsilon_N)I\preceq
 (E_\lambda H_\lambda E_\lambda|_{\operatorname{ran}E_\lambda})^{-1}
           \preceq(\lambda+CL)I.                                         \tag{7}
\]
对 \(\lambda/L\to\infty\) 的实际根，逆斜率是 \(\lambda(I+o(1))\)，不需猜设异常接近水平的根。跨多个高根也可比较：令 \(P=1_{[A,\infty)}(T)\)，\(T_P=PTP|_{P\mathcal H}\)。从真实本征空间到角色空间的映射 \(F^*PT_P^{-1/2}\) 的 Gram 为
\[
              I+T_P^{-1/2}PVPT_P^{-1/2}.
\]
它与单位矩阵的范数距离至多 \(CL/A\)，包含不同根和同根的全部交叉。因此对 \(A\gg L\) 的高根，真实正交归一基 \(u_j\) 的角色系数 \(F^*u_j/\sqrt{\lambda_j}\) 作为**联合**列族逼近等距。另对 \(P_a=1_{[a,2a)}(T)\)，由 \(P_a FF^*P_a=P_a(T+V)P_a\)，有 \(\|P_aF\|\ll \sqrt{2a+CL}\)。

## 对全部正根同时删除任意一小组字符

在全参数构造中，令 \(x=\log u,\Phi=\sqrt u f(u)\)，\(c=e^2/(2\pi),\ R_0=c(1-\partial_x^2)\)。用 \(H_\lambda^{(f)}=(L+\lambda R_0)^{-1}R_0\Phi\)、\(h_\lambda=u^{-1/2}H_\lambda^{(f)}(\log u)\) 及 \(y_\lambda=F^*v_{h_\lambda}\)。已证对真背景根重叠的全参数直和误差 \(O_f(\sigma/\sqrt L)\)。以下估计的是该显式 \(y_\lambda\)；不改变真实 \(K_\lambda\) 或其根。对任何一组模 \(N\) 奇角色 \(S\)，令 \(I_S\) 是在这些角色坐标上的正交投影，则
\[
                 \|B_\lambda I_S y_\lambda\|_{t,\infty}
                   \ll_f L\sqrt{|S|/\varphi(N)}.                        \tag{8}
\]
于是 \(o(\varphi(N)/L^2)\) 枚角色的任意共同选集在全部正根的重叠平方根中只耗 \(o(1)\)。这比仅在固定阶中用 \(\|F\|\ll L\) 所得 (6) 强。\(I_S\) 对每个 \(N\) 可以自选，必须对该 \(N\) 的所有根共同使用。

具体证明所需两组逐字符上界。从显式指数 Green 核的 (4)，函数 \(h_\lambda\) 与 \(\lambda\partial_\lambda h_\lambda\) 及任意固定阶对数空间导数，在短壳 \(U<u<2U\) 的上界均为 \(C_{f,j}\min(U^{1/4},U^{-5/4})/(L+\lambda)\)。对每个奇字符用本原紧支显式公式作光滑二倍分解。每壳 \(n\asymp NU\gg1\) 的真实加权素数幂和绝对值至多 \(C_f\sqrt{NU}\log(2N^2 U)\) 乘上该壳的光滑上界（在非本原情况下，删 \(p\mid N\) 的幂同样可付；\(NU<1/2\) 无整数）。按 \(U\) 求和，两端均按几何级数收敛。由 \(\sqrt{2/(N\varphi(N))}\) 的真实归一得到
\[
 \|y_\lambda\|_\infty+\|\lambda\partial_\lambda y_\lambda\|_\infty
             \ll_f\frac{L}{(L+\lambda)\sqrt{\varphi(N)}}.               \tag{9}
\]
另置 \(y_\infty=F^*v_f\)，\(\|y_\infty\|_\infty\ll_f L/\sqrt{\varphi(N)}\)。因 \(\Phi-\lambda H_\lambda^{(f)}\) 的数据满足同一衰减而幅度为 \(L/(L+\lambda)\)，同法给 \(d_\lambda=y_\lambda-y_\infty/\lambda\) 及其 \(\lambda\partial_\lambda\) 的上界
\[
             \ll_f \frac{L^2}{\lambda(L+\lambda)\sqrt{\varphi(N)}} .
\]
导数作用于整个 \(d_\lambda\)，故保持高根处的额外节省。[Green 核的两组衰减估计，式 (3)–(4)](<全根参数的实际背景逆与常系数近似.md>)

在任何二倍参数段 \(a\le\lambda<2a\) 上，(3) 与正交性及参数分部给任一可微 \(q_\lambda\) 的斜率归一后误差
\[
  \|B_\lambda q_\lambda\|_{t,[a,2a)}
  \le\sqrt{2a}\,\|P_a F\|
        \left(\|q_a\|+\int_a^{2a}\|\partial_\lambda q_\lambda\|d\lambda\right).
\]
在 \(t<\lambda\le L\) 对 \(q_\lambda=I_S y_\lambda\) 使用 (9)，每壳的平方 \(\ll L^2 (|S|/\varphi(N))a/(L+a)\)；二倍相加没有对数损失。\(\lambda>L\) 的 \(I_S d_\lambda\) 同理，总平方至多 \(C L^2 |S|/\varphi(N)\)，因为按壳多出 \((L/a)^2\)。最后对高根的固定向量 \(q=I_S y_\infty\)，
\[
  \sum_{\lambda>L}\frac{\lambda-t}{\lambda^2}\|P_\lambda Fq\|^2
    \le \|T_P^{-1/2}PF q\|^2\le C\|q\|^2
                    \ll L^2 |S|/\varphi(N),
\]
此处 \(P=1_{(L,\infty)}(T)\)，用上面的联合 Gram 上界。合并即可得 (8)。即使 \(S\) 由某一批留存真实零点或误差较大的实际字符确定，这些矩阵估计也未要求相位独立。其余多数角色的根空间投影仍须实算或另估。

## 在整个正半轴上取消逐根求解和根斜率

还可将全参数结果与同一真实背景的秩一响应直接接合。对任意固定 \(A>0\)，已有的低零展开给出 \(y_x=F^*v_{h_x}\) 的近似
\[
            Y(x)=\sum_{i=1}^m c_i(x)y_i,\qquad
   m\ll_{A,f}(1+\log L)(1+\log\log L),
\]
送入原根直和后的误差 \(O_{A,f}(L^{-A})\)。下面的 \(x\) 是真实算子的谱参数。每个固定源向量 \(y_i\) 只用本原低零的真实复相位，与 \(x\) 无关。具体地，若 \(d_i\) 是正实数 \(c(1+\gamma^2)\) 的某二倍段中点，\(j_i\) 是该段几何展开的阶数，则按上述文献的归一
\[
 c_i(x)=\frac1{L+xd_i}
         \left(-\frac{x d_i}{L+x d_i}\right)^{j_i},
 \qquad d_i\ge c>0,\quad
 j_i\le C_A\log(2L),\quad \|y_i\|_2\ll_f L .
\]
最后的范数界由各角色单位高度零点数与
\(d_\gamma|\widetilde f(1/2+i\gamma)|\) 的可和衰减即得，不付截高的幂。令
\[
    w_{ij}(x)=
      \begin{cases}(x-t)c_i(x)c_j(x),&x>t,\\0,&x\le t.\end{cases}
\]
这是全实轴 Lipschitz 实函数；\(|c_i(x)|\le1/L\) 且
\(x|c'_i(x)|\le (1+j_i)/L\)（按 \(x d_i/(L+x d_i)\) 直接对数微分）。因此 \({\rm Lip}(w_{ij})\le (3+j_i+j_j)/L^2\)，不需要在任何可能是重根的位置硬截谱。由 (3)，\(Y\) 的整个正根加权平方**精确**等于
\[
                 \sum_{i,j}\Re\langle F y_i,w_{ij}(T)F y_j\rangle .       \tag{10}
\]
源系数 \(c_i\) 是实数，故只需实极化。对 \(i<j\)，成对交叉项等于 \([D_{ij}(y_i+y_j)-D_{ij}(y_i-y_j)]/2\)，其中 \(D_{ij}(y)=\langle Fy,w_{ij}(T)Fy\rangle\)。对角项直接取 \(D_{ii}(y_i)\)。

对任一这样的实权 \(w\) 和角色向量 \(y\)，置 \(v=Fy\)、\(\Phi(x)=\int_t^x w(e)de\)（\(x<t\) 亦为零），取 \(h>0\)。令 \(T_s=T+s v\otimes v\)。因 \(t>0\)、\(T_s\) 紧，迹 \(\operatorname{tr}\Phi(T_s)\) 有限。逐谱簇求迹导数或先用紧谱区间多项式逼近 \(\Phi'\)，有 \(d\operatorname{tr}\Phi(T_s)/ds=\langle v,w(T_s)v\rangle\)。\(w\) 在阈值处连续，重根取其整簇迹。同一个 Hilbert–Schmidt 分差界给 \(\|w(T_s)-w(T)\|_{\rm HS}\le {\rm Lip}(w)|s|\|v\|^2\)。积分后得一个无须凸性、也无需任何真谱间隙的双侧误差
\[
 \left|\frac{\operatorname{tr}\Phi(T_h)-\operatorname{tr}\Phi(T)}h
                  -\langle v,w(T)v\rangle\right|
         \le\tfrac12 h\,{\rm Lip}(w)\|v\|^4 .                            \tag{11}
\]
当 \(x>t\) 不在原算子的谱中，用真实正实背景置
\[
        R_y(x)=y^*K_x(I-K_x)^{-1}y
                =\langle v,(x-T)^{-1}v\rangle .
\]
右边是 Woodbury 公式的结果。每个 \(x\) 正秩一扰动只能使 \(n_+(T;x)\) 增 0 或 1，由秩一惯性或行列式引理，其增量几乎处处精确是 \(1_{hR_y(x)>1}\)。故 (11) 中的割线为全轴实际标量积分
\[
                  \frac1h\int_t^\infty w(x)\,1_{hR_y(x)>1}\,dx .         \tag{12}
\]

## 预先选定的实网格与同一组背景矩

式 (12) 还可不计算 \((I-K_x)^{-1}\)，并在真谱簇没有已知间距时控制积分误差。记 \(S\ge\|T\|+h\|Fy\|^2+1\)，取 \(L\) 足够大使 \(\epsilon_N<t/4\)。上面使用的 \(y_i,y_i\pm y_j\) 均有 \(h\|y\|^2<1\)，可统一取 \(S=C L^2\) 或 \(S=L^3\)。对 \(t\le x\le S\)，用同一个 Hermitian 矩阵近似 \(K_x\) 至算子误差 \(e\)。将指标置为近似矩阵的两个惯性之差
\[
  n_+\big(\widetilde K_x-(I+hyy^*)^{-1};0\big)
                   -n_+\big(\widetilde K_x-I;0\big).
                                                                         \tag{13}
\]
该数总为 0 或 1，因为两矩阵仅差一项正秩一。精确输入时是 (12) 的指标（在阈值根上可任取一种约定）。对近似输入，精确和近似的任一惯性有别时，\(K_x\) 或 \((I+hyy^*)^{1/2}K_x(I+hyy^*)^{1/2}\) 的某个本征值距 1 至多 \(2e\)。

为估这种位置的总长度，注意对 \(x>\epsilon_N\)，\(\Delta>0\) 有
\[
        K_{x+\Delta}\preceq
           \frac{x+CL}{x+CL+\Delta}K_x .
\]
这是在 \(V\) 的谱上比较两个正逆后再压缩；同式对上述合同矩阵成立。因此一个落在 \([1-2e,1+2e]\) 的有序本征值，在 \(x\) 向左右各移动 \(C_0(S+CL)e\) 后必分处 1 的不同侧，可用连续性给出该邻域内的真根。取 \(e\) 足够小使半径小于 \(t/4\)。涉及的 \(T,T_h\) 在 \(t/2\) 以上至多共有 \(r\ll L^2/t+1\) 枚根，因 \(T\preceq FF^*+\epsilon_N I\) 且 \(T_h\) 是一个额外正秩一更新。这里从未要求根简单，也未限制某两根的距离。

将固定区间 \([t,S]\) 按预定网格分格（宽度至多 \(\Delta\)，例如等长），各取一个确定的样点读 (13)，乘上**该格上权函数 \(w\) 的积分**。若结果与真实指标在该格内某处有别，该格必遇到上述根集的 \(O((S+CL)e+\Delta)\) 邻域：样点的误判已由上段覆盖，真指标在没有 \(T,T_h\) 根的区间恒定。故该求积与 (12) 的距离至多
\[
             C\,h^{-1}\|w\|_\infty
                    r\left(\Delta+(S+CL)e\right).                        \tag{14}
\]
此式不依赖不稳定格点上超越函数的相位。浮点算惯性时还应将输入矩阵的逆、合同与本征值误差计入 \(e\)，或将近似矩阵取为准确有理数后直接作惯性计算。\(w_{ij}\) 在 (10) 中的上确界 \(O(1/L)\)，因为 \(|c_i(x)|\le1/(L+cx)\)，与符号无关。举例，采用前一节的 \(h=L^{-A-10}\)、\(S=L^3\)，可取 \(e,\Delta\le L^{-3A-30}\) 使全部积分的额外误差 \(O_{A,f}(L^{-A})\)。次数及网格规模是存在的误差预算，未主张这些高维惯性计算已经在一个给定模数运行。

所有实网格还可复用同一批背景矩。用 \(V\) 的真实谱区间 \([A_0,B_0]=[-t/2,CL]\)，或换成实际可核验的包络。令 \(v_0=(A_0+B_0)/2,\ d=(B_0-A_0)/2,\ m_x=(x+v_0)/d>1,\ q_x=m_x-\sqrt{m_x^2-1}\)。对 \(|u|\le1\)，Chebyshev 恒等式给
\[
    (x+v_0+du)^{-1}
      =\frac{1}{d\sqrt{m_x^2-1}}\!
              \left[1+2\sum_{j\ge1}(-q_x)^j T_j(u)\right].
\]
余项至多 \(2q_x^{p+1}/[d\sqrt{m_x^2-1}(1-q_x)]\)。置 \(a_x=x+A_0,\ b_x=x+B_0\)，则 \(q_x=(\sqrt{b_x}-\sqrt{a_x})/(\sqrt{b_x}+\sqrt{a_x})\)，余项前因子 \(\le2/a_x\)。因 \(a_x\ge t/2\)，\(1-q_x\gg\sqrt{t/(L+t)}\)。所以要达到 (14) 所需的任意固定负对数精度，保留
\[
       p=O_A\!\left(\sqrt{1+L/t}\,\log(2L)\right)
\]
阶就够，已计入两端 \(\|F\|^2\ll L^2\) 的放大。所有节点只需对同一组真实矩阵
\(F^*T_j((V-v_0 I)/d)F,\ 0\le j\le p\) 作不同标量线性组合。不同于直接计算原 \(T\) 的正部，这些矩阵的内算子只含真素数幂对角与已知连续模型；两端仍是完整真奇角色列。它们有 \(\varphi(N)/2\) 个角色坐标，低维源空间不意味着这些背景矩本身可以降成相同小维数。式 (13)–(14) 给出了判定还需要哪类真实背景矩及其全局精度，没有替代它们的算术估计。

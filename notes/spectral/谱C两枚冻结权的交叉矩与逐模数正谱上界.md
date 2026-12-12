# 谱 C 两枚冻结权的交叉矩与逐模数正谱上界

**证据等级**　纸面严格的充分判据与有限维最优化。设 \(T=T_N,\ \sigma=\mathfrak S(N),\ t=\sigma/(4U),\ X=T-tI\)。\(J=J_N\) 把系数欧氏平面的两根标准基送到原题的冻结向量。全部内积在实化 Hardy 空间取实部。原题要求每个充分大且合格的偶数满足 \(\lambda_{\min}(H)\le\sigma/4\)，其中 \(H=J^*X_+J\)。下面给这个阈值一个四阶矩阵证书，以及在给定两列的一、二阶矩信息下所能得到的最优通用判据。对所有充分大 \(N\) 的算术上界仍待证明。冻结声明

## 真算术输入与一张四阶矩阵

记
\[
 Q=J^*J,\qquad C=J^*XJ=\sigma I-B_N-tQ,\qquad S=J^*X^2J.
\]
\(B_N\) 的第 \(i,j\) 项是 \(\Lambda(n)\Lambda(N-n)F_i(n/N)F_j(n/N)\) 在中央约化类上的有序和除以 \(N\)。\(S\) 包含两条完整列在 Hardy 空间的有号交叉内积。证明可以使用任一经核验的 \(S_*\succeq S\)。若仅计算输出的正交频带 \(P\)，而两支带外列有严格平方预算 \(e_0,e_1\)，则可取
\[
 S_*=(PXJ)^*PXJ+2\,\operatorname{diag}(e_0,e_1).
\]
这是由 \(\|\sum_i a_i(1-P)XJe_i\|^2\le2\sum_i a_i^2e_i\) 得到的全算子上包。有带外交叉项的区间信息时，可把这个对角预算进一步收紧。[真首矩与完整物理列](<谱C的真实二阶矩与素数前缀.md>) · [低带检验向量的误差及带外回流](<冻结谱C的单边界低频检验向量.md>)

取任意实 \(2\times2\) 矩阵 \(K\)，其对称部分 \(W=(K+K^{\mathsf T})/2\) 半正定，且 \(\operatorname{tr}W=1\)。定义
\[
 G_*=\begin{pmatrix}Q&C\\ C&S_*\end{pmatrix},\qquad
 D_K=\frac12\begin{pmatrix}0&K\\ K^{\mathsf T}&0\end{pmatrix}.
\]
则
\[
 \lambda_{\min}(H)\ \le\ \operatorname{tr}(WH)
 \ \le\ \operatorname{tr}\!\left[(G_*^{1/2}D_KG_*^{1/2})_+\right]. \tag{1}
\]

**证明。** 令 \(L=(J,XJ)\)，\(P_+=\mathbf1_{(0,\infty)}(X)\)。则 \(0\preceq Z=L^*P_+L\preceq G_*\)，而 \(Z\) 的两个非对角块都等于 \(H\)，因为 \(XP_+=P_+X=X_+\)。故 \(\operatorname{tr}(D_KZ)=\operatorname{tr}(WH)\)，反对称自由度 \(K_{12}-K_{21}\) 不改变左侧。在 \(\operatorname{ran}G_*\) 上写 \(Z=G_*^{1/2}EG_*^{1/2},\ 0\preceq E\preceq I\)。对任意自伴 \(D\)，\(\max_{0\preceq E\preceq I}\operatorname{tr}(ED)=\operatorname{tr}(D_+)\)。这也处理 \(G_*\) 的奇异情形。

若只取 \(K=aa^{\mathsf T}\)，(1) 退为标量两矩界 \(\tfrac12(a^{\mathsf T}Ca+\sqrt{(a^{\mathsf T}Qa)(a^{\mathsf T}S_*a)})\)。例如 \(N=30030\) 的既有局部 GRH 条件证书给第一方向 \(1.234972<1.280302<\sigma/4\)，本判据在 \(K=e_0e_0^{\mathsf T}\) 时直接包含该例。该点证来自既有计算。原有完整带宽的真实证书

## 反对称系数能穿过旧判据的阈值

以下有理例检验交叉项的区分力。取 \(\sigma=1,\ J:\mathbb R^2\hookrightarrow\mathbb R^3\) 嵌入前两坐标，
\[
 X=\begin{pmatrix}-4&4&-4\\4&-4&2\\-4&2&2\end{pmatrix},\qquad
 C=\begin{pmatrix}-4&4\\4&-4\end{pmatrix},\qquad
 S=\begin{pmatrix}48&-40\\-40&36\end{pmatrix}.
\]
旧有的算子凹性给 \((C+\sqrt S)/2\) 作上界。这里 \(\sqrt S=(S+8\sqrt2 I)/\sqrt{84+16\sqrt2}\)，旧界的最小本征值在 \((.284,.285)\)。例如先用有理区间 \(1.41421<\sqrt2<1.41422\) 包住两个对角元及非对角元，再代入二阶实对称本征值公式即可。[此前的算子凹性上界](<谱C扩张物理窗的独立复核与有限原子矩阵.md>)

取 \(K=\left(\begin{smallmatrix}0&-1/3\\1/3&1\end{smallmatrix}\right)\)，其对称部分是第二坐标的投影。式 (1) 右侧的非零谱等于 \(L D_K L^{\mathsf T}\) 的非零谱。后者为
\[
 \begin{pmatrix}-4/3&2&-1/3\\2&-8/3&1/3\\-1/3&1/3&0\end{pmatrix},
 \qquad \det(xI-LD_KL^{\mathsf T})=x(3x^2+12x-2)/3 .
\]
正部迹为 \(\sqrt{42}/3-2<1/4\)。两个方向的完整二阶能量分别是 48 与 36。此有限维例说明判据间的严格区别。它的 \(X\) 是例中指定的矩阵，与真正的 \(T_N-tI\) 分开。

## 所给两权矩信息允许的最优阈值

若另有可信谱范围 \(-M_-I\preceq X\preceq M_+I\)，可解以下固定大小的半定规划。变量全是二阶实对称矩阵与一个实数 \(\gamma\)。在下列约束中最大化 \(\gamma\)：
\[
\begin{gathered}
 Q_++Q_-=Q,\quad H_+-H_-=C,\quad S_++S_-\preceq S_*,
 \qquad H_+\succeq\gamma I,\\
 \begin{pmatrix}Q_\pm&H_\pm\\H_\pm&S_\pm\end{pmatrix}\succeq0,\qquad
 H_\pm\succeq0,\quad S_\pm\preceq M_\pm H_\pm . \tag{2}
\end{gathered}
\]
真谱测度在两半轴分别取第零、一、二阶矩即是可行点，负半轴的一阶矩取绝对值，零点质量分配给任一侧。因此若 (2) 的最优值至多 \(\sigma/4\)，原题该 \(N\) 成立。已知 \(S\) 的精确值时可令 \(S_++S_-=S\)，而给可验的 \(M_\pm\) 前 (1) 依然可用。初始矩数据与 (2) 中谱投影各阶矩的区别仅在是否分清了谱的正负。

**最优性。** (2) 的每个可行点都来自某个实自伴算子及两根测试向量，空间维数至多 8。给一侧的 \(Q_0,H_0,S_0\)，块正性给 \(\ker Q_0\subset\ker H_0\)。又由 \(0\preceq S_0\preceq M_0H_0\) 得 \(\ker H_0\subset\ker S_0\)。于是可在 \(\operatorname{ran}Q_0\) 上归一化。设
\[
 A=Q_0^{-1/2}H_0Q_0^{-1/2},\qquad B=Q_0^{-1/2}S_0Q_0^{-1/2},
 \qquad R=(B-A^2)^{1/2}.
\]
块矩阵 Schur 补及谱上界给 \(A^2\preceq B\preceq M_0 A\)。因此 \(\ker A\subset\ker R\)。记 \(A^\dagger\) 为 Moore–Penrose 逆，取
\[
 D=\begin{pmatrix}A&R\\ R&RA^\dagger R\end{pmatrix}
 =\begin{pmatrix}A^{1/2}\\R(A^\dagger)^{1/2}\end{pmatrix}
   \begin{pmatrix}A^{1/2}\\R(A^\dagger)^{1/2}\end{pmatrix}^{\!\mathsf T}.
\]
反序相乘得 \((A^\dagger)^{1/2}B(A^\dagger)^{1/2}\preceq M_0 I\)，故 \(0\preceq D\preceq M_0 I\)。在向量映射 \(v\mapsto(Q_0^{1/2}v,0)\) 上压缩 \(I,D,D^2\)，结果恰为 \(Q_0,H_0,S_0\)。为两侧分别这样做，拼成 \(D_+\oplus(-D_-)\) 即得实现。在只给出 (2) 所用数据的自伴算子类中，没有更小的统一上界。真正 Hardy 算子的素数核还带有其他算术约束。

达到 C 门槛可凭 (1) 的一个有界算术矩阵证书，或凭 (2) 的严格对偶上界。单独算出 (2) 的浮点可行点给的是最优值的下界。全称结论仍需对每个充分大合格 \(N\) 控制相应的整列、交叉项或足以替代它们的谱信息。

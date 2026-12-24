# Aquila §9.2 全铰链小因子估计的候选证明

2026-12-12。独立审查用的纸面推导，未形式化。目标仅为 [Hexagon 2612.00985v1，第 28 页 Hypothesis 2 (P3)](https://hexagonmath.org/pdf/2612.00985v1#page=28)，不涉及 P1、P2 或真实带号误差。更弱的三个固定光滑权已有较短的单矩路线。

令 $L=\log N,\ v_j=(\log j)/L$，固定 $0<a<1/4$，$s\in[a,1-a]$，$H_s(u)=(s-u)_+$。记 $A(m)=\Lambda(N-m)$ 或原文 (16) 的 $b_m$，$\mathfrak S=\mathfrak S(N)$。拟证一致上界
\[
\limsup_{2\mid N\to\infty}\sup_s
 \frac L{\mathfrak S N}\sum_{\substack{1<m<N\\P^-(m)\le N^\rho}} A(m)
 \left|\sum_{d\mid m}\mu(d)H_s(v_d)\right|\ll_a \rho^{1/20}
\quad (0<\rho<a).
\]
以下 $T$ 取二进制值，所有固定常数与 $N,\rho,s$ 无关。使用经典定维上界筛、Mertens 估计和带 $\exp(-c\sqrt{\log x})$ 余项的素数定理。

## 一、带通及末因子

因两行均 $\ll L$，乘 $\tau(m)$ 后可舍去 $m<N^{1-a/4}$、来源为小于 $N^{1/3}$ 的素数或真素数幂（仅对 $\Lambda$ 行），以及 $P^+(m)>e^{\sqrt L}$ 的重复最大因子。最后一项按 $p^2\mid m$ 求和，用 $\tau(p^2j)\le3\tau(j)$。对 $\Lambda$ 行可再删去 $(m,N)>1$ 的项，因来源只可能是 $N$ 的素因子。最大因子不超过 $e^{\sqrt L}$ 的全光滑项由 Rankin 指数 $1-1/\sqrt L$ 和 $\prod_{p\le e^{\sqrt L}}(1-p^{-1+1/\sqrt L})^{-2}\ll L^{O(1)}$ 舍去。所有舍去项的归一化总成本为 $o(1)$。

将铰链在 $[0,1]$ 外光滑截断为平移模板 $h(u-s)$，$h(w)=(-w)_+$ 于 $[-1,1]$，支撑在 $[-2,2]$。$\widehat h$ 在 $|t|\ge1$ 满足 $|\widehat h^{(j)}(t)|\ll_j |t|^{-2-j}$，因二阶导数为原点单位质量加光滑函数。取光滑分区，$T=1$ 含低频，其余 $|t|\asymp T$，振幅 $h_T(t)$ 满足 $|h_T^{(j)}|\ll_j T^{-2-j}$。$T>L^4$ 的总成本由 $\sum_{m<N}\tau(m)\ll NL$ 得 $O(L^3/L^4)$。保留每段的积分
\[
 I_T(m,s)=\int h_T(t)e^{-its}\prod_{p\mid m}(1-e^{it v_p})\,dt .
\]

写 $m=bP$，$P$ 为唯一最大素因子，按 $N^{z/2}<P\le N^z$ 分组，$z=2^{-j}\ge L^{-1/2}$。再按 $M<m\le2M$ 分组，等分每组为 $\asymp\max(1,T/L)$ 个区间 $J$，长度 $\ell$，其 $v_m$ 跨度 $\ll1/T$。有贡献的 $b$ 满足 $\ell/b\gg N^{z/2}/L^4$。固定 $b$ 后双线性筛给出
\[
 \sum_{P:\,bP\in J} A(bP)
 \ll \frac{\mathfrak S\,\ell}{b z^2 L}\frac b{\varphi(b)}
\]
（仍保留上述限制）。对 $\Lambda$ 行用 $P,N-bP$ 双根筛至 $R=N^{z/1000}$，按 $p\mid bN$ 改为单根，代价 $\ll\mathfrak S b/\varphi(b)$，最后乘 $L$。对 (16) 在 $p\le R$ 排除 $P=0\bmod p$，并在 $2<p\le\min(R,e^{\sqrt L}),\ p\nmid bN$ 排除第二根。归一化因子 $K_{w_1}=\mathfrak S\prod_{2<p\le w_1,p\nmid N}(p-1)/(p-2)$ 抵消第二根，$p\mid b$ 代价 $\ll b/\varphi(b)$，$R<p\le w_1$ 的损耗至多常数，因为 $\log R\ge\sqrt L/1000$。其余修正因子一致有界。筛的整数余项用水平 $R^{20}$ 和 $\sum_{d\le R^{20}}2^{\omega(d)}\ll R^{20}\log R$ 吸收。

这里用有界系数的上界 $\beta$ 筛，筛维至多二，若余项另带固定次除数权也能吸收。对 $I_T$ 在每小区间与 $m\ge N^{1-a/4}$ 的交内取上确界，再用 $\sum\ell\ll N$。$z\le1/4$ 时 $b>N^{1/4}$，铺开 $b$ 前插入 $b^{1/(zL)}e^{-1/(4z)}$。$z>1/4$ 时只加 $b^{1/(zL)}$。因 $\sum_z z^{-2}e^{-1/(4z)}<\infty$，下文只需按
\[
 w(b)=b^{1/(zL)}/\varphi(b),\quad P^+(b)\le N^z
\]
给出一致估计。$P^-(m)\le N^\rho$ 在 $b>1$ 时转为 $P^-(b)\le N^\rho$。$b=1$ 仅涉及 $v_m\le\rho$，取 $\rho<a$ 即排除。

## 二、冻结小素数和重幂

令 $Y=\max\{e^{(\log L)^4},N^{1/T}\}$，写 $b=cu$，$u$ 收集所有 $p>Y$ 且在 $b$ 中只出现一次的因子。$c$ 由 $p\le Y$ 的幂和 $p>Y$ 的二次以上幂组成。原先 $(c,u)=1$，以下在完成拆分后按非负上界放宽。定义
\[
 D(c)=\prod_{p\mid c}\min(2,C T v_p),\qquad C\ge 4
\]
取 $C$ 足够大以覆盖带通。每个因子估计在 $p\le N^{1/T}$ 时可换成 $C T v_p$，在其余范围为 2。写 $\sigma=1/\log Y$。对任何固定 $\epsilon>0$，有
\[
 \sum_c w(c)c^\sigma D(c)(1+\omega(c))\ll_\epsilon T^\epsilon.
\]
确实，可用 $2^{\omega(c)}$ 吸收括号。$p\le N^{1/T}$ 的一次幂代价为 $O((T/L)\sum(\log p)/p)=O(1)$，$N^{1/T}<p\le e^{(\log L)^4}$ 仅在 $T>L/(\log L)^4$ 出现，代价至多 $(\log L)^{O(1)}$ 的乘积。高幂统一可和。$p^{1/(zL)}\le e$，$p^\sigma\le e$ 在 $p\le Y$ 成立。若 $T\rho<1$，最小素因子一定属于 $c$，从其因子抽出 $(T\rho)^{1/2}$ 后改用 $C\sqrt{T v_p}$，仍由分部求和得到同一界。下文将该收益写作 $B=\min(1,\sqrt{T\rho})$。

$v_c>a/4$ 时上式额外给出 $\exp(-aL/(4\log Y))$，它对 $T\le L^4$ 可吸收任何固定 $T$ 幂，因为 $L/\log Y=\min(T,L/(\log L)^4)$。对 $u$ 只用 $2^{\omega(u)}$ 的平凡界，其 $w$ 总和 $\ll T^2$，故此尾可舍至 $O_a(B T^{-2})$。

余下 $v_c\le a/4$。展开 $P$ 因子，第一项频率中心为 $s$，第二项利用
\[
 e^{it v_P}\prod_{p\mid u}(1-e^{itv_p})
 =(-1)^{\omega(u)}e^{it(v_m-v_c)}
   \prod_{p\mid u}(1-e^{-itv_p}).
\]
第二项换 $t\mapsto-t$，中心为 $v_m-v_c-s$，至少 $a/2$。$p\mid c$ 中 $p>N^{1/T}$ 者直接展开为平移，全部平移量绝对值和不超过 $a/4$，代价计入 $D(c)$。其余因子作为振幅，函数及 $T$ 倍导数分别受 $D(c)$ 对应部分及其 $(1+\omega(c))$ 倍控制。故只需估计
\[
 Y_u(x)=\int A_T(t)e^{-itx}\prod_{p\mid u}(1-e^{itv_p})\,dt,
\quad x\ge a/4,\quad |A_T|+T|A'_T|\ll T^{-2},
\]
其中 $x$ 取长度 $O(1/T)$ 的小区间，振幅不随 $u$ 改变。中心移动取上确界用一点值加 $\int |Y'_u(x)|dx$，因 $Y'_u/T$ 的振幅仍满足相同条件，只需证明各固定中心的一阶绝对矩上界。

## 三、正交分解与局部化

取 $\alpha=\sqrt2$。在固定 $c$ 后，把非负上界 $w(u)|Y_u(x)|$ 的求和范围扩大至所有 $Y<p\le N^z$ 的平方自由乘积 $u$，此时不再要求 $(u,cN)=1$，因而下文的欧拉积不会缺失任何该区间的素数。以 $\alpha^{\omega(u)}$ 作 Cauchy 权。第一项 $\sum w(u)\alpha^{\omega(u)}\ll T^\alpha$，第二项权 $w(u)\alpha^{-\omega(u)}$ 的总质量 $\ll T^{1/\alpha}$。这里
$\sum_{Y<p\le N^z}(p^{1/(zL)}-1)/p\ll1$。
归一化第二项后各素数独立取入，概率 $\pi_p=w(p)/(\alpha+w(p))$。设 $X_p$ 为取入指标，$W(t)=\prod_p(1-\pi_p e^{itv_p})$。在带通内
\[
 |W(t)|\ll 1,\qquad |W'(t)|\ll1/T.
\]
$T=1$ 时素数集为空。其他 $T$ 下取对数，二次项绝对值及其导数为 $O(1/Y)$。一次项由素数定理换为常数倍 $\int_{v_Y}^z e^{v/z+itv}\,dv/v$ 及导数，误差 $\ll L^{O(1)}\exp(-c(\log L)^2)$，因 $T\le L^4$。由 $Tv_Y\ge1$ 和一次分部积分，两者分别 $O(1)$ 与 $O(1/T)$。素数集为空则直接成立。

展开
\[
 \prod_p(1-X_p e^{itv_p})
 =\sum_d(-1)^{\omega(d)}\prod_{p\mid d}(X_p-\pi_p)
 e^{itv_d} \prod_{p\nmid d}(1-\pi_p e^{itv_p})
\]
（$d$ 遍历该素数集的子集乘积）。正交性使二阶矩等于各系数平方乘 $\prod_{p\mid d}\pi_p(1-\pi_p)$ 的和。$\omega(d)\le T^2$ 时，去掉相应 Euler 因子仍保留 $W,W'$ 两界，因为 $T^2/Y\ll 1/T$。对每项积分一次分部，系数绝对值
\[
 \ll T^{-1}(1+T|v_d-x|)^{-1}.
\]
$\omega(d)>T^2$ 的尾项用 $\prod_p(1+\pi_p)\ll T^{1/\alpha}$ 作振幅粗界，余下乘积和插入 $2^{\omega(d)-T^2}$，得到任意幂节省。

最后在离零至少 $a/8$、宽 $1/T$ 的任意区间 $I$ 内，
\[
 \sum_{v_d\in I}\prod_{p\mid d}\pi_p
 \ll_a T^{1/\alpha-1}.
\]
乘 $v_d=\sum_{p\mid d} v_p$ 后固定其余因子，标记素数满足 $\sum_{v_p\in I'}v_p\pi_p\ll1/T$，由 $p>Y$ 和同一素数定理得出。余因子总和 $\ll T^{1/\alpha}$。于是按距 $x$ 的 $1/T$ 段累加平方衰减，$v_d<a/8$ 者直接付 $O_a(T^{-2})$。归一化概率下
\[
 \mathbb E |Y_u(x)|^2\ll_a T^{-3+1/\alpha},
 \qquad
 \sum_u w(u)|Y_u(x)|\ll_a T^{-3/2+\alpha/2+1/\alpha}
 =T^{-3/2+\sqrt2}O_a(1).
\]
取 $\epsilon=0.02$，连同冻结因子和最大素因子分组，总代价
$\ll_a\sum_{T\ {\rm dyadic}} B\,T^{-3/2+\sqrt2+0.02}\ll_a\rho^{1/20}$。

## 审核重点

关键增益来自 $x$ 与零有固定距离和二次均值中的正交性，逐项直接取绝对值会丢失。建议复核上界筛的短区间一致性、$c$ 中重复幂与频率平移、$W'$ 的带宽、正交项的局部化及基准 (16) 的局部因子。若任何一处不能闭合，退回三个固定光滑权的路线。即使全铰链界成立，也未消去固定下限的形状分布假设或带符号余项。

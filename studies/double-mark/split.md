# 最大素因子与最短前缀

## 命题及两个范围

记 \(L=\log X,\ \ell=\log L,\ \kappa=\sqrt{\log\ell}/\ell,\ y=X^\kappa,\ H=X^\delta,\ D=X^\lambda\)。只要求 \(1<y<H<D\) 以及 \(D^2<C\le X\)。设
\[
 S(n)=\prod_{p\le y}p^{v_p(n)},\quad f=\mu*\mu,\quad
 W(C)=-\sum_{\substack{d\mid C\\d\le D}}f(d),\quad
 F(C)=\mu^2(C)1_{S(C)\le H}\{\mu(C)-W(C)\}.
\]
在任意整数窗 \(I=[A,B]\subset(D^2,X]\) 内，可以把 \(F(C)\) 精确还原为 \(C=ab\) 的三类标记。每个 \(C\) 至多一对，且每个 \(F(C)\ne0\) 都有一对。支撑满足
\[
 P^-(a)>y,\qquad D\le b\le U=\max(D^2,H\sqrt B).
\]
允许标记的系数本身为零。以下把非平方自由的剩余项延拓成零，短除数项 \(W\) 仍用原式。

1. 较小区域可取 \(b_-<\lambda<\min(b_+/2,c/3)\)，\(0<\delta<\min(\lambda,b_+-c/2)\)，此时 \(C>D^3\)。例如 \(u=v=.45\) 有 \(b_-=.15,b_+=.35,c=.55\)，取 \(\lambda=.16,\delta=.01\) 得 \(b\) 的指数在 \([.16,.32]\)。\(u=v=4/9\) 有 \(b_-=b_+/2=1/6\)，该选择失效。
2. 同一证明只用 \(C>D^2\)。因 \(b_+<1/2<c\)，可删本步骤的 \(\lambda<c/3\)，仍取 \(b_-<\lambda<b_+/2,\ 0<\delta<\min(\lambda,b_+-c/2)\)。故本步骤不需 \(10u+6v>7\)。例如 \(u=.39,v=.49\) 时 \(\rho=.51,c=.61,b_-=.23,b_+=.47,\ 10u+6v=6.84\)。取 \(\lambda=.232,\delta=.01\)，\(b\) 的指数在 \([.232,.464]\subset(.23,.47)\)，这里 \(.61<3\lambda\)。这只验证分解，其他估计的适用域另核。

对紧长方体取 \(b_-\) 的上确界、\(b_+\) 的下确界与 \(c\) 的上确界即可。三者都可在 \(u,v\) 同取下端时取得。若沿用第一种范围，可先有限细分使 \(\lambda<\inf c/3\)。第二种范围自动有 \(2\lambda<\inf c\)。端点经过整数舍入仍用原始实不等式，下述比较完全保留取等。

## 直接构造和逆向唯一性

取平方自由且 \(S(C)\le H\) 的 \(C\)，令 \(P=P^+(C),R=C/P\)。

* 若 \(P<D\)，将素因子从小到大相乘，取首次到达或超过 \(D\) 的前缀 \(b\)，令 \(a=C/b\)。前缀含全部小素因子，因为 \(S(C)<D\)。有 \(b/P^+(b)<D\)，故 \(b<D^2<C\)，\(a>1\)。此处允许 \(b>\sqrt C\)。
* 若 \(D\le P\le R\)，取 \(b=P S(C),a=R/S(C)\)。有 \(b\le H\sqrt C\)，且 \(a>1\)。
* 若 \(P>R\ge D\)，取 \(a=P,b=R<\sqrt C\)。
* 余下 \(P>R,\ R<D\) 因 \(C>D^2\) 而 \(P>D\)。所有短除数恰为 \(R\) 的全体除数，
  \[
  \sum_{d\mid C,\ d\le D}f(d)=(\mathbf 1*\mu*\mu)(R)=\mu(R)=-\mu(C).
  \]
  该分支不标记。包括素数 \(C\)，且当 \(R=D\) 时已归第三支。\(C=1\) 不在命题范围，若强行代入则 \(\mu(1)-W(1)=2\)。

反过来，在 \(a,b\) 均平方自由、\(a\ge2,\ P^-(a)>y,\ S(b)\le H,\ D\le b\le U\) 的公共单边支撑上，另加 \(ab\in I\)。设 \(p=P^+(b),s=S(b)\)，依下表选择。每列“单边条件”仅用自身变量。

| 支 | \(a\) 单边条件 | \(b\) 单边条件 | 跨变量条件 |
|---|---|---|---|
| 1 | \(P^+(a)<D\) | \(p<D,\ b/p<D\) | \(p<P^-(a)\) |
| 2 | 无附加条件 | \(p\ge D,\ b=ps\) | \(P^+(a)<p,\ \lceil p/s\rceil\le a\) |
| 3 | \(a\) 为素数 | 无附加条件 | \(b<a\) |

第一支的严格次序使 \(b\) 恰是最短前缀，第二支因 \(a\) 全粗且 \(p>P^+(a)\) 使 \(P=p,\ R=as\ge p\)，第三支使 \(P=a,\ R=b\)。每支都迫使 \((a,b)=1\)，从而 \(C\) 平方自由且 \(S(C)=S(b)\)。三个支互斥，逆向唯一。精确还原式为
\[
 1_{C\in I} F(C)
 = \sum_{ab=C}1_{ab\in I}
 \sum_{\sigma=1}^3 1_{\sigma}(a,b)
 \left(\mu(a)\mu(b)+
 \sum_{\substack{r\mid a,\ t\mid b\\rt\le D}} f(r)f(t)\right).
\]
公共单边支撑计入 \(1_{\sigma}\)。互素性保证每个 \(d\mid C\) 唯一分成 \(d=rt,\ r\mid a,\ t\mid b\) 且 \(f(d)=f(r)f(t)\)。没有除以选择数，也无需按素因子尺度分型。若去掉跨变量约束后单看一项，互素性不再保证，恢复只在全组合后成立。

## 完全分离、代价和聚合顺序

令 \(M=2(X+1)\)，\(e_M(z)=\exp(2\pi i z/M)\)。对取值于 \([0,X]\) 的整数 \(x,w\) 有
\[
 1_{x\le w}=\sum_{h\bmod M}k_h e_M(-hx)e_M(hw),
 \quad k_h=M^{-1}\sum_{z=0}^X e_M(-hz).
\]
差 \(w-x\) 无绕回误判。几何级数给 \(k_0=1/2,\ |k_h|\le 1/(2\min(h,M-h))\) 对 \(1\le h<M\)，所以 \(\sum_h|k_h|\ll\log X\)。严格比较可由 \(1-1_{w\le x}\) 处理，或将正整数右端减一。用
\[
 1_{ab\in I}=1_{a\le\lfloor B/b\rfloor}-1_{a\le\lfloor(A-1)/b\rfloor},
 \qquad 1_{rt\le D}=1_{r\le\lfloor D/t\rfloor}
\]
及表中至多两条比较。对第二支取 \(x=\lceil p/s\rceil,w=a\)，已避免 \(as\) 超过模数的问题。所有横跨 \(a,b\) 的指标均精确拆开。例如短除数和本身分成
\[
  \sum_{h\bmod M} k_h
  \left(\sum_{r\mid a,\ r\le D} f(r)e_M(-hr)\right)
  \left(\sum_{t\mid b,\ t\le D} f(t)e_M(h\lfloor D/t\rfloor)\right).
\]
对每个固定频数组合，将其余相位和单边条件分别乘入两括号。另保留 \(\mu(a)\mu(b)\) 项。于是得到有限和 \(\sum_\nu c_\nu\alpha_\nu(a)\beta_\nu(b)\)，并有
\[
 \sum_\nu|c_\nu|\ll L^4,\quad
 |\alpha_\nu(a)|\le 3^{\omega(a)},\quad
 |\beta_\nu(b)|\le 3^{\omega(b)}.
\]
事实上平方自由时 \(\sum_{r\mid a}|f(r)|=\prod_{p\mid a}(1+2)\)，其余点单边系数为零。单侧上界均为 \(X^{O(1/\ell)}=X^{o(\kappa)}\)。还可先依原始支撑切分 \(a,b\) 的对数小盒，删掉与 \(ab\in I\) 无交集的盒，保留单边 \(b\le U\) 与 \(A/U\le a\le B/D\)。这样逐频也满足长度与粗糙支撑。

上述代价为带绝对权的范数。频数组合个数本身至多 \(O(M^4)\)，没有主张项数为 \(X^{o(1)}\)。若要求对一般截点矩阵本身用次幂个秩一项精确表示，取 \(t_j=\lfloor D/j\rfloor,\ 1\le r,j\le\lfloor\sqrt D\rfloor\)，则 \(1_{rt_j\le D}=1_{r\le j}\)，秩为 \(\lfloor\sqrt D\rfloor\)。这里利用的是固定频估计对两侧系数的齐次性。

对 \(n=jC\) 原式先写
\[
 \mu^2(n)\mu(C)
 =\mu^2(n)\left[W(C)+F(C)
 +1_{S(C)>H}(\mu(C)-W(C))\right].
\]
仅在 \(C\in I\) 使用。短项 \(W\) 没有光滑部限制，自由变量 \(C/d\) 仍自由。先在原式付掉最后一项。其后对剩下的有限线性组合做平方筛，平方筛的截断与厚尾先按同一整数标签和原始全组合聚合。对任意公共整数权 \(V(a,b)\)，逐点先求 \(\sum_\nu c_\nu\alpha_\nu(a)\beta_\nu(b)\) 再乘 \(V\) 即得表中系数，故即使 \(V\) 为截断平方权，分支外重数也全消失。若 \(V\) 随频率改变就不能直接如此合并。零频须另证各支还原到同一个整数主项，尤其若已将 \(a\) 换成连续积分，整数 Fourier 等式不能直接套用。只有存在统一幂余量的非零频可逐频以 \(L^4 X^{O(1/\ell)}\) 计费。这里没有证明该非零频界或零频相消。

## 坏光滑部的原支撑估计

若 \(S(C)>H\) 且 \(C\mid n\)，则 \(S(n)>H\)。令 \(\eta=\log(1/\kappa)/\log y\)，充分大时 \(0<\eta<1/4\)。枚举全部光滑除数，得
\[
 \#\{n\le X:S(n)>H\}\le
 XH^{-\eta}\prod_{p\le y}(1-p^{-1+\eta})^{-1}.
\]
因 \(p^\eta\le1+(\kappa^{-1}-1)\log p/\log y\)（凸函数的割线），由 PNT 部分求和，乘积的对数为 \(O(\ell+\kappa^{-1})\)。负项 \(-\eta\log H=-\delta\kappa^{-1}\log(1/\kappa)\sim-\delta\ell\sqrt{\log\ell}\)。故坏数为 \(O_J(XL^{-J})\) 对每个固定 \(J\) 成立。

具体地 \(\sum_{d\mid C}|f(d)|\le\sum_{d\mid C}\tau(d)\le\tau(C)^2\)。原式的标记数至多 \(\tau(m)\tau(n)\)，对数权有界，坏项可由 \(\tau(m)^K\tau(n)^K\) 的固定次幂控制。固定 \(m=X-n\)，Hölder 给出
\[
 \sum_{n\in E}\tau(X-n)^K\tau(n)^K
 \le |E|^{1/2}\left(\sum_{m\le X}\tau(m)^{4K}\right)^{1/2}
 \ll_K |E|^{1/2}X^{1/2}(1+L)^{(2^{4K}-1)/2},
\]
其中 \(E\subset[1,X-1]\) 为上述坏集。使用 \(\tau(m)^r\le d_{2^r}(m)\) 和逐因子调和求和。前一不等式可逐素幂验证，将 \((x_1,\dots,x_r)\in[0,e]^r\) 的整数点映成 \(e\) 个子集 \(\{j:x_j\ge i\}\)（\(1\le i\le e\)）的重数表，各 \(x_j\) 可从表恢复。取足够大 \(J\) 即得任意对数次节省，未把 \(X^{o(1)}\) 的逐频代价乘到稀疏集上。

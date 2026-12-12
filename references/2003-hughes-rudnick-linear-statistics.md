# Linear statistics of low-lying zeros of L-functions

C. P. Hughes, Z. Rudnick

Quart. J. Math. 54 (2003) 309–333；arXiv math/0208230；已审

https://arxiv.org/abs/math/0208230

原文（pdftotext 前 10 页：Thm 3.1、4.1、5.1 陈述与 §4 非对角处理）

## 原文结论

对每个奇素模数 \(q\)，以 \(1/(q-2)\) 等权平均全部非主特征，再令素数 \(q\to\infty\)。这些特征均本原。每枚特征的统计量是 \(W_f(\chi)=\sum_j f(\gamma_{\chi,j}\log q/(2\pi))\)，不假定 GRH，允许 \(\gamma_{\chi,j}\) 为复数。作者定义 2.1 要求固定实偶 \(f\) 满足 \(f(x)\ll(1+|x|)^{-1-\delta}\)，且 \(\widehat f\) 紧支。[作者原文，第 1–2 页](<https://arxiv.org/pdf/math/0208230#page=1>) · [定义 2.1，第 4 页](<https://arxiv.org/pdf/math/0208230#page=4>)

| 原文 | Fourier 支撑 | 所得量 |
|---|---|---|
| 定理 3.1 | \([-2,2]\) | 族均值为 \(\int f+O_f(1/\log q)\) |
| 定理 4.1 | \([-1,1]\) | 族内中心方差趋于 \(\int_{-1}^1 \lvert u\rvert\widehat f(u)^2du\) |
| 定理 5.1 | \([-\alpha,\alpha]\)，\(m\alpha<2\) | 第 \(m\) 阶振荡矩趋于相应高斯矩 |

定理 4.1 的平方取在同一 \(\chi\) 的全部零点统计上。原文第 8 页另述 Özlük 在 GRH 下对高度与模数都作平均的结果。[定理 3.1](<https://arxiv.org/pdf/math/0208230#page=5>) · [定理 4.1 及证明](<https://arxiv.org/pdf/math/0208230#page=7>) · [定理 5.1](<https://arxiv.org/pdf/math/0208230#page=9>)

## 奇族、端点与冻结谱 C

- **端点。** 定义 2.1 给 \(f\in L^1\)。连续的 \(\widehat f\) 若支于 \([-1,1]\)，则 \(\widehat f(1)=\widehat f(-1)=0\)。在 \(n\asymp q\) 的窗，参数是 \(1+O(1/\log q)\)。若再取固定 \(\widehat f\in C_c^\infty\)，该窗权衰减任意次对数幂。定义 2.1 的一般测试并不要求无限阶平坦。[定义 2.1](<https://arxiv.org/pdf/math/0208230#page=4>)
- **正交式。** 原文式 (4.2) 用非主全族，出现 \(n\equiv m\)、\(nm\equiv1\) 以及剔主修正。另取奇族，以 \(2/(q-1)\) 归一时，两个正交式在单位类上分别是 \(1_{n\equiv m}-1_{n\equiv-m}\)、\(1_{nm\equiv1}-1_{nm\equiv-1}\)，同余均模 \(q\)。当 \(n,m<q\)，\(n+m=q\) 迫使至少一端为偶数，有非零 \(\Lambda\) 权时该端为 2 的幂。因此素模结果没有旧卡所写的二奇素边界主项。若目标是 \(N=2q\)，中央非对角和 \(n+m=2q\) 至少有一端大于 \(q\)。[原文式 (4.2)，第 7–8 页](<https://arxiv.org/pdf/math/0208230#page=7>)
- **合数模。** 模 \(2q\) 的奇特征由导子 \(q\) 的奇本原特征诱导。更一般的合数模有不同本原导子。使用本原零点和模 \(N\) 的算术项时，要追踪缺失的 Euler 因子、中心化及导子协方差。项目的单侧复测试可恢复中央 Hermitian 首矩，完整正谱须另估。[新主文，式 (2)–(4)](<../notes/spectral/合数模奇族方差的逆元项与中央单侧首矩.md>)

## 证据与引用

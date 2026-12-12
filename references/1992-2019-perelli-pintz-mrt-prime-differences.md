# 素数差的位移范围与硬窗（Perelli–Pintz 1992，Matomäki–Radziwiłł–Tao 2019）

两篇结果都在位移变量上计例外。把它们用于给定素数窗时，需要分别核对位移可有多大，以及两个素数各自允许落在哪个区间。下文 \(\Lambda\) 是 von Mangoldt 函数，\(\mathfrak S(t)\) 是素数差的 Hardy–Littlewood 奇异级数。对非零偶数 \(t\)，它等于 \(2\prod_{\ell>2}(1-(\ell-1)^{-2})\prod_{\ell\mid t,\,\ell>2}(\ell-1)/(\ell-2)\)，奇数 \(t\) 时为零。乘积遍历素数。

## Perelli–Pintz 的两端同窗定理

A. Perelli 与 J. Pintz，*On the exceptional set for the \(2k\)-twin primes problem*，*Compositio Mathematica* **82** (1992)，355–372。第 355 页定义 \(\Psi(Y,2k)=\sum_{Y\le m,n\le 2Y,\ n-m=2k}\Lambda(m)\Lambda(n)\)。第 356 页的定理对固定 \(0<\epsilon<1/2\)、\(C>0\)，在 \(Y^{1/2+\epsilon}<H<Y/4,\ 0\le V<Y/4\) 给出
\[
 \sum_{\substack{V\le k\le V+H\\k\ge1}}
 \left|\Psi(Y,2k)-(Y-2k)\mathfrak S(2k)\right|^2
 \ll_{\epsilon,C} HY^2(\log Y)^{-C}.
\]
原文推论允许独立指定 \(A,B>0\)。上述区间内除 \(O_{\epsilon,A,B}(H(\log Y)^{-B})\) 个 \(k\) 外，每项误差绝对值至多 \(O_{\epsilon,A,B}(Y(\log Y)^{-A})\)。这里 \(H\) 是半位移 \(k\) 的区间长度。允许 \(2k\) 与 \(Y\) 成固定比例，此时两个素数同落在 \([Y,2Y]\) 所留下的交长是 \(Y-2k\)。[原刊定义和定理，第 355–356 页](<https://www.numdam.org/item/CM_1992__82_3_355_0.pdf#page=2>)

## Matomäki–Radziwiłł–Tao 的短位移平均

K. Matomäki、M. Radziwiłł 与 T. Tao，*Correlations of the von Mangoldt and higher divisor functions I. Long shift ranges*，*Proceedings of the London Mathematical Society* **118** (2019)，284–350。定理 1.3(i) 固定 \(A>0,\ 0<\epsilon<1/2\)，要求
\[
 X^{8/33+\epsilon}\le H\le X^{1-\epsilon},\qquad 0\le h_0\le X^{1-\epsilon}.
\]
对 \(|h-h_0|\le H\)，除 \(O_{A,\epsilon}(H(\log X)^{-A})\) 个整数 \(h\) 外，
\[
 \sum_{X<n\le2X}\Lambda(n)\Lambda(n+h)
   =X\mathfrak S(h)+O_{A,\epsilon}(X(\log X)^{-A}).
\]
定理在起点 \(n\) 上指定硬窗。若再限制 \(n+h\in(X,2X]\)，端部至多损失 \(O((|h|+1)\log^2X)\)，在该范围内可吸收到误差中。上限 \(|h|\le 2X^{1-\epsilon}\) 依赖固定的 \(\epsilon\)，故 \(h=.04X+O(1)\) 最终超出原定理。[期刊版](<https://doi.org/10.1112/plms.12181>) · [定理 1.3(i)，作者稿第 8 页](<https://arxiv.org/pdf/1707.01315#page=8>)

## 中央硬窗的实际用法

对 \(0<|t|\le .04X\)，取起点窗 \(I\subset[.5X,.8X]\) 与第二个窗 \(J=[.46X,.84X]\)，则 \(I+t\subset J\)，交长恒为 \(|I|\)。两端各自用前缀之差。主弧用 MRT 命题 4.1 的 \(\Lambda\) 前缀公式，次弧用 Vaughan 第 3 章的素数指数和估计，再以 Bessel 不等式按 \(t\) 取平方和。这样对任意 \(A,B>0\) 可取同一组 \(O_{A,B}(X(\log X)^{-B})\) 个例外，使其余位移对所有 \(I\) 同时有误差 \(O_{A,B}(X(\log X)^{-A})\)。例如 \(I=(.60X,.65X]\) 的加权主项为 \(.05X\mathfrak S(t)\)。这个计数遍历窗内起点 \(n\)，固定中心所指定的单个起点还需单独控制。[MRT 命题 4.1，作者稿第 37 页](<https://arxiv.org/pdf/1707.01315#page=37>) · [R. C. Vaughan，*The Hardy–Littlewood Method*，第 2 版，第 3 章](<https://doi.org/10.1017/CBO9780511470929.006>) · [中央窗证明与端点网格](<../notes/sieve/素数与预筛比较列在中央窗的平移相关.md>)

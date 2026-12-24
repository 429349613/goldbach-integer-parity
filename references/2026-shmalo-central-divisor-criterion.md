# Shmalo（Zenodo:25167054 / 25166433）：$\sqrt{X}$ 中心截断 Möbius 除数和与素数对判据

2026-12-15。核读 Yitzchak Shmalo（Hebrew University / Axia BRAG），[Zenodo:25167054](https://zenodo.org/records/25167054)（2026-12-13，17 页 PDF），*Central divisor sums and a square root criterion for prime pairs*；附同日姊妹篇 [Zenodo:25166433](https://zenodo.org/records/25166433)，*Prime matchings for short lists of Goldbach sums*。核读了 `25167054` 第 1–4 页（引言、Theorem 1–2、Corollary 3、Lemma 4–5）。无形式化声明，属无条件初等/解析筛法结果。

## 1. 主定理（Zenodo:25167054）

设 $L=\log X$，$1\le|h|\le X/2$，$K(h)=|h|/\varphi(|h|)$，$M_h=\{m\in(X,2X]:m-h\text{ 为素数}\}$。记 Ford 常数 $\delta=1-\frac{1+\log\log 2}{\log 2}\in(0.086,0.087)$，$R(t)=t^\delta(1+\log(1/t))^{-3/2}$。

- **Theorem 1（$\sqrt{X}$ 邻域光滑带号除数和的绝对值上界，p. 2）**：对任意支在 $[-2,2]$ 的光滑函数 $f$，对 $1\le H\le L/10$ 与所有 $1\le|h|\le X/2$ 一致成立
  \[
   \sum_{m\in M_h}\left|\sum_{d\mid m}\mu(d)\,H\,f\!\left(\frac{\log d - L/2}{H}\right)\right|
   \ll_f K(h)\frac{X}{L}R(H/L).
  \]
  若限制到含素数平方因子的 $m$，右边可再除以 $H$。作者把原有 $3/50$ 幂改进至完整的 Ford 指数 $\delta$ 与附加对数幂节省，并将均匀性一直下推至 $H=1$。
- **Theorem 2 与 Corollary 3（恰好截断于 $\sqrt{X}$ 的素数对等价判据，p. 3）**：对偶移位 $2\le|h|\le X/2$ 与 $\sigma\in\{\lambda,\mu\}$，定义精确截断在 $\sqrt{X}$ 的对数除数和
  \[
   A_0(m) = \sum_{\substack{d\mid m\\ d<\sqrt{X}}} \mu(d)\log\frac{\sqrt{X}}{d}.
  \]
  无条件证明（无需任何 Elliott–Halberstam 假设）
  \[
   \frac{L}{X\mathfrak S_h}\sum_{m\in M_h}\big|\Lambda(m)-(1-\sigma(m))A_0(m)\big| \ll R(1/L),
  \]
  从而对任意此类偶移位序列（允许 $h$ 随 $X$ 变化，含孪生素数 $h=2$ 及大移位），
  \[
   \Pi_h(X)\sim \mathfrak S_h\frac{X}{L^2}
   \iff
   \sum_{m\in M_h}\sigma(m)\sum_{\substack{d\mid m\\ d<\sqrt{X}}}\mu(d)\log\frac{\sqrt{X}}{d} = o\!\left(\frac{X}{L}\right).
  \]
  注：绝对值界（式 (3)）允许对 $M_h$ 取任意子集而总误差上界不变。

## 2. 姊妹篇速记（Zenodo:25166433）

对充分大 $M$ 构造 $[1,M]$ 中长度 $o((\log M)^4)$ 的有序移位表；对任意偶数 $n$（$n^{2/15+\varepsilon}\le M\le n^{1-\varepsilon}$），仅用该表前缀产生的和 $n+2h$ 即可把 $n$ 以下除 $o(\pi(n))$ 外的所有素数配对（即使删去至多 $\alpha\pi(n)$ 个素数，$\alpha<1/2$，仍有匹配下界）。这属于短移位族上的平均/匹配结构，不给出固定 $n$ 的单个 $1+1$ 表示。

## 3. 与本地研究的对照及边界

- **直接对接本地 [固定目标带符号整除和](2026-12-12-signed-divisors.md)**：Corollary 3 无条件把“移位素数支撑上的素性识别”精确化简为 $\sum_{m\in M_h}\sigma(m)A_0(m)=o(X/L)$，把 Murty–Vatwani / Huang–Li 中原本需要互补水平 EH 才能处理的 $\sqrt{X}$ 临界带误差完全无条件压成 $O(R(1/L))=O(L^{-\delta}(\log L)^{-3/2})$。
- **未破壁垒（作者明确承认）**：$A_0(m)$ 外面乘着 $\sigma(m)\in\{\lambda(m),\mu(m)\}$，而 $d$ 一直跑到 $\sqrt{X}$。即使已知 $\sum_{p\le x}\mu(p+2)=o(\pi(x))$，带除数权 $A_0(m)$ 的带号矩抵消依然完全开放（与本库对 $d\le\sqrt{N}$ 带号整除行的观察完全一致：单靠不带 $\sigma$ 的除数和或只控单点 $\sum\mu(N-p)$ 不足以跨过 $\sqrt{X}$ 截点）。
- **适用范围注意**：该文设定是 $X<m\le 2X$、$m-h$ 素、$1\le|h|\le X/2$（素数差）；迁移到固定偶数 $N$ 的 $m+p=N$（对应 $m=N-p$ 的镜像反射）需核对 Lemma 5 与移位符号的对称改写，且同样只给出等价判据而非 $o(X/L)$ 上界。

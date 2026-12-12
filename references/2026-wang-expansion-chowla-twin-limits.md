# "Why expansion methods for Chowla do not reach twin primes: a method-limitation theorem and an explicit parity compiler"

Liang Wang

Zenodo 23736249（v1.3，2026-10-29；concept 23687596，旧版 23734041 v1.2 见民间约化卡），自存档预印本（未审）

https://zenodo.org/records/23736249

LaTeX 源 main.tex 的节目录与定理列表、§4.1 Bombieri 单侧奇偶结构（第 374–420 行）、§6 定理 A 及证明、推论 6.11、Remark lww-ceiling、t-族（第 840–1032 行）；§3 编译器与 §7–8 未读

**定理 A**：对“膨胀–谱证书”类（含 Helfgott–Radziwiłł、Pilatte 移位 2 版本），在 \(z=x^\eta\) 粗糙对上，分辨率 \(\gg\eta\min(1,\eta/\kappa)\log x\)。证明只用一条边的上下界，筛输入为两侧粗糙的 \(1/\log^2 z\) 对比单侧的 \(1/\log z\)；证明结构我们读过，各步可信。**推论 6.11**：这类证书的粗糙可达范围是 \(z\le\exp(O(\sqrt{\log x}))\)。**定理 E**：熵递减证书只能到 \(z\le(\log x)^{O(\varepsilon^4)}\)。**Remark lww-ceiling**：Lü–Wang–Wu（arXiv:2610.20242）的 \(\sum\mu(p+2)=o(\pi(x))\) 机制，在插入 \(1[P^-(p+2)>z]\) 后只到 \(z\le\exp((\log x)^c)\)，\(c<1/5\)（矩记账上限 1/4），在 \(x^\eta\) 处无法启动。§4.1 用 (U) 条件自证 Bombieri 单侧结构 \(\Sigma_r=(1+(-1)^{r+1}(\delta-1))\cdot\)主项。【文献：原文源码；未审】

**对 ν♯_k 的判定**：没有排除机制，反而给出 ν♯_k 的**安全窗**。
- ν♯_k 的偏差是 λ(N−p) 在 \(N^{1/k}\)-粗糙移位素数上的单点和，相对于粗糙质量（≍π(N)·k/log N）不相消。LWW 型机制如果移植到 Goldbach 并带粗糙限制，可达范围是 \(\log z\le(\log N)^{c}\)，即 \(k\ge(\log N)^{1-c}\)，c<1/5。因此判死用的 k=6、8、10、⌈log log N⌉ 远在可达范围之外；只有 k∈[(log N)^{4/5+ε}, o(log N)] 这一段才可能被 LWW 型方法触及。【纸面梗概，依赖作者对 LWW 的结构分析，未核 LWW 原文】
- 定理 A 和 E 讨论的是孪生 λλ，不含素数变量。ν♯_k 改的是素数权、不改 λ，所以任何只关于 λ 的相关定理都不能排除它（与杀手阶梯 F8/I9 同理）。
- Bombieri 单侧结构（r=2 时为 \((2-\delta)\)·主项）是 P2_rough 下界被奇偶阻断的标准表述，见 lit-rough 汇总 §2。

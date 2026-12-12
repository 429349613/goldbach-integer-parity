# A Bombieri-Vinogradov Result to Address the Parity Problem

Angel Calzado

"INTEGERS 26 (2026), #A117，2026-10-07，DOI 10.5281/zenodo.23217103"

https://math.colgate.edu/~integers/aa117/aa117.pdf

全文（原刊第 1–14 页，含引理 2–6 与 §3 证明；2026-12-08 lit-rough 补读）

对 \(z=x^{1/5}\)，记 \(S\) 为序列筛后总数，\(S_q\) 为其中被素数 \(q\) 整除的数。定理 1 式 (5)–(6) 给出 \(\#\{p\in\mathcal A\}\ge K S-\sum_{z<q\le\sqrt x}\Delta_q\)，其中 \(\Delta_q=S_q-S/(q-1)\)。若每行另有 \(S_q\ll S/(q-1)\)，式 (8) 将上限缩短至 \(\sqrt x/(\log x)^B\)。这个充分条件允许有向误差仍带非零主项。定理 2 针对固定偶数平移 \(p+a\)，Remark 1 提出对 \(2N-p\) 的对应应用。[原刊定理](<https://math.colgate.edu/~integers/aa117/aa117.pdf#page=3>)

证据为期刊原文。其素数倒数预算趋于 \(\log(5/2)\)，报告另算被标记除数之后的 Buchstab 漂移，覆盖几乎所有偶数的移动窗。逐个偶数的单侧预算仍是额外的算术问题。[原刊引理 1](<https://math.colgate.edu/~integers/aa117/aa117.pdf#page=4>) · 推导

## 2026-12-08 lit-rough 全读补记：对 ν♯_k 的判定

- **身份**：Zenodo 23217103 的唯一文件就是 `aa117.pdf`（296 KB），PDF 首页印有该 DOI；两者是同一篇，即 INTEGERS 26 (2026) #A117。【文献：原文】
- **证明链**（第 12–13 页）：先证 \(S'=S-\sum_{z<q\le\sqrt x}S_q\le\#\{p\in\mathcal A\}\)，因为每个非素数的粗元素权都 \(\le0\)。再用恒等式 \(S'=(1-\sum 1/\varphi(q))S-\sum\Delta_q\) 与 \(\sum1/\varphi(q)\to\log(5/2)=0.916\)。各步正确，但只是条件定理。【纸面严格，lit-rough 逐步核对】
- **关键假设**是对 \(1_{\mathbb P}(n)f_z(n+a)\) 在素数模 \(q\in(x^{1/5},\sqrt x/(\log x)^B]\) 上的 BV。主项取朴素的 \(S/\varphi(q)\)，要求 \(\sum|\Delta_q|<0.084S\)。作者只说它“似乎在现有技术范围内”（第 4 页），没有给出证明。
- **对 ν♯_k**：取 k≥5 时，在 \(N^{1/5}\)-粗糙支撑上 ν♯_k 与 ν 逐点相同，没有素数，因此必有 \(\sum\Delta_q\ge0.084S_\nu\)，即 ν♯_k 违反这条假设。数值上，留出 N=5000002、9999998 时，ν 的 \(\sum\Delta_q\) 为 +0.76U、+0.74U；真素数为 +0.006U、−0.002U；对照组 Af、Ar 的绝对值 ≤0.015U。镜像权 1−λ 为 −0.74U。脚本：`calzado_check.py`。【数值】
- **判词**：这条假设本身携带奇偶信息。同样 k≥5 时，ν♯_k 对普通 BV 只偏 c_kU，但在 \(f_z\) 限制后的 BV 上偏约 0.75U。原因是 q|N−p 时余因子的 u≤4，λ 在其上有固定符号均值。所以论文不提供无条件的排除机制，只是把问题重述成“粗糙限制的移位素数 BV”。它属于塌缩 (f)，即带 λ 的 Type I 族，见 lit-rough 汇总。

# 固定真素数源的奇偶检验与先例

2026-12-24 · [联合检验](../notes/sieve/parity-scout.md) · [正参数的临界判据](../notes/sieve/positive-samples.md) · [多尺度同余障碍](../notes/sieve/parity-local-rank.md)

## 研究台核对

AI4S 公开单题与主站原题逐字对照，下列三项 statement 一致。状态只针对所列签名。

- [五次根粗筛上的 Liouville](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-liouville) 为 open，有 6 项直接依赖。要求中央窗的带号和低于样本量乘 \(2/5-\eta\)，没有平方自由限制。联合观测的合数上界不能给此符号差。
- [两种正权消去半素数](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-two-positive-weights-semiprime-null) 为 open，直接依赖 0 项。五次根粗筛上要求 \(4F_N(1/4)-F_N(1/2)\) 至少为质量的十分之一，其中指数为 \(\Omega\)。本次四点读数不预筛，指数减一且有 \(\log\log N\) 缩放。两者都需要独立供应精度。
- [下界权与奇偶障碍](https://www.goldbach.tech/api/v1/tasks/L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction) 为 proved，有 1 项直接依赖。对非素点非正的权，Liouville 扭和的绝对值至少为其总和。逐点证书同样受这个障碍约束。

## 公开材料

- arXiv 上 [Friedlander–Iwaniec，Asymptotic sieve for primes](https://arxiv.org/pdf/math/9811186#page=6) 的 (B) 是额外的双线性分布条件。不能从整除边际直接引用。[Ford，Poisson Approximation of prime divisors of shifted primes](https://arxiv.org/pdf/2408.03803#page=3) 的定理 1 讨论移位素数的小因子向量。移位依赖和因子范围都需要核对，不能直接给随目标变化的 \(N-p\) 全分解在正参数下的临界误差。
- [Hexagon 2612.02214v1，定理 1.1](https://hexagonmath.org/pdf/2612.02214v1#page=2) 研究隐藏部分因子后预测若干线性型的 Liouville 符号。样本、观察方式及结论与真素数补数上同时通过所有因子测试不同。
- [Zenodo 23560521](https://zenodo.org/records/23560521) 的摘要强调有限 Bonferroni 截断的非负修正需要付清。只核摘要，未将其条件路线作为前提。
- 本地 [IP-19](../notes/full-signed-cutoffs.md) 定义了允许重新配重的旧行。[近零阻尼](../notes/sieve/未预筛的近零阻尼与素数伙伴的分辨精度.md) 已有阶乘估计和插值思路。[冻结阻尼行的漏点](../notes/sieve/保留冻结阻尼矩的真素数子集与全范围漏点.md) 明确了按原误差不能分出的对手。[SV-61](../studies/centered-loss/graph.md) 把条件运输与实际整数分别处理。

检索覆盖 shifted primes、prime divisors、Poisson、sieve parity、Goldbach、Liouville、correction 与 erratum 等关键词。只核上述相关段落或摘要，未逐篇复核证明，未作首创判断。没有借用函数域结果或对外提交。对照本地旧稿，可保留的增量是联合行的有限最小值、原始同余行对同色合数的统一上界、交替单侧读数的刚性及真素因子矩阵的局部谱下限。仍缺对同一偶数的独立算术下界。

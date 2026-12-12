# On the reciprocity law for the twisted second moment of Dirichlet L-functions (and Conrey 2007 / Bettin–Conrey 2013 cotangent sums)

Sandro Bettin, J. Brian Conrey

Trans. Amer. Math. Soc. 368 (2016), 6887–6914 (arXiv:1501.02216); Conrey (2007); Bettin–Conrey, Int. Math. Res. Not. (2013)

https://arxiv.org/abs/1501.02216

摘要与核心公式检索（配 Q1-U2 数值验证）

## 结论（核心机制）
- Conrey (2007) 与 Bettin (2016) 对模 $q$ 奇/偶本原 Dirichlet 特征的扭二阶矩 $M^{\pm}(h; q) = \frac{1}{\varphi^*(q)}\sum_{\chi(-1)=\pm 1}^* |L(\frac12,\chi)|^2 \chi(h)$ 建立精确互反律，将 $M^{\pm}(h; q)$ 与对偶模数 $h$ 下的 $M^{\pm}(-q; h)$ 联系起来，并可推广至偏移参数 $L(\frac12+\alpha,\chi)L(\frac12+\beta,\overline{\chi})$ 与 Dedekind/Bettin–Conrey 余切和。
- 关键性质：精确保持特征奇偶号 $\chi(-1) = \pm 1$，但在扭转长度上仅当 $h < q^{1/2}$ 时产生对偶降维。

## 对单固定偶数强哥猜的意义（Q1-U2 严审结论）
- Bettin–Conrey 互反作用于**正幂 2/0 矩**（物理端对应除数函数 $d(n)$ 与余切和），无法直接处理含无穷多极点的 $1/L$。
- 若经牛顿二阶磨光 $\frac{1}{L}=M_H(2-LM_H)+\frac{(1-LM_H)^2}{L}$（$H=N^\alpha$）将 $1/L$ 化为正幂 $L\cdot M_H^2$，主项扭转长度达 $H^2=N^{2\alpha}$，遭遇精确常数裂谷 $\alpha_{\mathrm{BC}}=\frac14 < \alpha_{\mathrm{rough}}=\frac13 < \alpha_{\mathrm{bal}}=\frac12$（Lean 定理 `newton_mollifier_blind_on_rough` 证得 $\alpha\le 1/3$ 主项对 `nu_rough_bal` 零差异，$1/3<\alpha<1/2$ 对 `reopt_bal(α)` 零差异）。
- 直接构造的 4 个保留 $\chi(-1)$ 的 2/0 Bettin–Conrey 泛函在 6 个留出偶数上全落 v3.1 第 1 档（统一零对 LP `reopt_BC` 配平误差 $\le 2.1\times 10^{-15}$）。

## 证据等级
- 原文脉络：文献（已刊；检索摘要与核心公式，非逐页精读）。
- 哥猜 $\alpha$-壁垒与 2/0 第 1 档封口：Lean 已核验（`BinaryRigidityObstruction.lean`）＋纸面严格＋数值（[Q1-U2 报告](<../notes/methods/Q1-U2-远距零点对海森堡对偶与BettinConrey牛顿磨光壁垒验证.md>)）。

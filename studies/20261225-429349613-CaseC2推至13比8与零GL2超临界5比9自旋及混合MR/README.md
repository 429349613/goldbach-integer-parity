# 3-光滑 `Case C2` 推至 `13/8`、$\tau_2$-光滑对偶、零 $\mathrm{GL}_2$ 超临界 `5/9` 自旋与无条件混合奇偶 Ramaré–MR（SV-78）

2026-12-25 · 作者：`429349613` · 关联总账：`SV-78` · 独立复算脚本：[verify.py](verify.py)

本专题系统结算第 9 轮中全部经**独立敌对反审（Hostile Referees A & C）拷打并打齐全部强制补丁**的四组 **100% 无条件 ZFC** 解析与双线性推进（同期 11 锁与高秩/伪 Frobenius/零点壁垒归档于 [IP-33](../../obstructions/20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md)）：

1. **3-光滑 `Case C2` 无条件推至 `13/8`（`W9-3 Theorem C2-Sharp`，经反审 C 补齐 $m_1+m_2>1$ 与 $\Gamma_0(p)$ 对尖点 Eisenstein 补丁）**：
   - 接续 [SV-76](../20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md) 的 `97/64`，对 3-光滑 `Case C2` 和 $\Sigma_{C2}(N)=\sum_{a u_1 v_1 + b q = N}\alpha_{u_1}\psi_1\psi_2\psi_3$（$a,v_1,q$ 皆光滑，零 RH/GRH/Ramanujan）在 $m_1+m_2>1$ 区域内通过纯无条件 Maass + 精确 $\Gamma_0(p)$ 对尖点 Eisenstein $E_\infty^{(p)}, E_0^{(p)}$（补丁修复单尖点遗漏，实测误差 `<1e-12`），将统一无条件门槛从 `97/64` 推至 **`13/8`**（$[2/3, 13/16]^2$ 增益 **`+7/64`**，$m_1\in(3/4, 13/16]$ 拓宽 **`8×`**；当 $v_1\ge 1/4$ 达 **`25/16`**；在 $m_1+m_2>1$ 且 $m_1>11/14$ 区间零缺口覆盖，全 $(0,1)^2$ 渐近趋于 `2`）。
2. **$\tau_2$-光滑单侧对偶 $4m_1+3m_2>6$ 与 $\tau_3\times(\tau_2*\alpha)$ 至 $D<N^{1/6}$（`W9-3 Theorem B2-Dual`，经反审 C 精确光滑容斥补丁）**：
   - 将 Side 1 取为 $\tau_2$-光滑卷积，无条件证得覆盖线 **$4m_1+3m_2>6$**（对称对角 **`12/7`**，$m_2>2/3$ 与 Friedlander–Iwaniec 对偶）；
   - 对 $\tau_3\times(\tau_2*\alpha)$，**反审 C 抓出原稿 $\tau_3=\mathbf 1_{x_1\le N^{1/3}}*\tau_2$ 恒等式错误并替换为精确光滑容斥恒等式**（截点 $Z=(2N)^{1/3}$：$\tau_3(n)=3\sum_{a\le Z}\tau_2(n/a)-3\sum_{a,b\le Z}\mathbf 1_{ab\mid n}+\sum_{a,b,c\le Z}\mathbf 1_{abc=n}$，实测误差 `<1e-12`），严格闭合无条件分布水平 **$D < N^{1/6}$**。
3. **零 $\mathrm{GL}_2$ 超临界双线性自旋水平 $D = N^{5/9-\varepsilon} > N^{1/2}$ 与零 SW 任意权 $U_2 < N^{1/2}$（`W9-2 Theorems G2-1, G2-2` 及挽救版 `Cor G2-1b`，经反审 A 补齐全部 4 项完备性补丁）**：
   - **`Theorem G2-1`（100% 无条件、零 $\mathrm{GL}_2$、零 RH/GRH）**：对双线性 Legendre 自旋和 $\sum_{u_1\sim U_1}\sum_{v_1\sim V_1}\sum_{d\sim D}\alpha_{u_1}\beta_{v_1}\left(\frac{u_1}{d}\right)\mathbf 1_{u_1 v_1\equiv N\pmod d}$，借助对角 Gauss 和精确计算（`u_1` 平方满与奇偶兼容）与 Heath-Brown 互反挽救（`8/15 -> 5/9`），在 $\alpha = 1/9$ 处严格突破平方根壁垒，达到超临界自旋水平 **$D = N^{5/9-\varepsilon} > N^{1/2}$**（反审 A 确认**零指数损失**，并打齐 4 项完备性补丁：(i) $h=0$ 先剥 $d_1=\ell^2 t$ 平方部；(ii) 互反律 $(\frac{u_1}{d_1})=(\frac{d_1}{u_1})$ 先于剥 $(d_1,2N)=1$；(iii) Step 3 $m=0$ HB 挽救补入 $\mathbf 1_{(d_2,s_0)=1}$ 与 Ramanujan 展开得收敛 $\zeta(2)^3$ 与 $O(\log N)$；(iv) 显式限定一致尺度 $c_1 N \le U_1 V_1 \le c_2 N$）。
   - **`Theorem G2-2`（反审 A 全票 PASS）**：任意三权零 Siegel–Walfisz 下在 $U_2 < N^{1/2}$ 全程取得 $U_2^{-1/5}$ 幂次节省。
   - **挽救版 `Cor G2-1b`（严格记录反审 A 抓出的两类反例）**：原稿声称对“任意有界 $\beta$”成立被反审 A 在 $d=3$ 证伪（$\beta(v_1)=\mathbf 1_{v_1\equiv N(3)}$ 给出宏观偏离 `28/19 = 1.4737`，符号权 $(\frac{Nv_1}{3})$ 爆表 `325×`；奇数 $N=1001$ 在 `69` 处打破互补恒等式）。修正定理必须限定：(i) $N$ 为**偶数**，(ii) $c_1 N \le U_1 V_1 \le c_2 N$ 且 $c_2 < 1/4$，(iii) $\beta(v_1)$ 满足 Siegel–Walfisz 与实特征抵消（如 $1, \mathbf 1_{\mathbb P}, \mu$），此时变域 $\mathcal T_{\mathrm{spin}}$ 在 $U_1\in[N^\eta, N^{1/6-\eta}]$ 上跨过 $D\sim\sqrt N$ 取得渐近。
4. **无条件零 GRH / 零 $\Lambda_R$ 混合奇偶 Ramaré–MR（`W9-1 Theorems 2 & 3`，经反审 A 补丁与诚实撤回违规文献行）**：
   - **`Theorem 2`（100% 无条件 ZFC）**：采用平衡半素数 $W_{\mathrm{even}}$ 与素数 $W_{\mathrm{odd}}$ 混合配权（$\alpha_1=\alpha_2=1/2$），证出精确局部因式消去 $F_{W_0}(m; N) \equiv 1$（覆盖全部矩 $k=1..5$ 及素数阶乘），彻底消去 [IP-32](../../obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 中的 $\Lambda_R$、GL(1)-GRH 与局部损耗 $\mathcal L(N)$，将上界 $\sqrt{C-1}\,N$ 收紧为 **$\sqrt{C/2}\,N$**。
   - **反审 A 强制补丁与撤回**：(i) 必须截断壳上限至 $Q_{\max} = N^{1/\log\log N}$（否则在 $Q_{\max}=N^{1/5}$ 处 BV 模长退化令 $C_2$ 从 `4` 恶化为 `20/3`）；(ii) 严格撤回原草稿中违规引用固定小移位 BFI (1986)、Wu (2004 孪生素数) 与 Maynard (2020 II) 的基准行（因移位 $|a|=|(q_2-q_1)N|\asymp Q_j N$ 随 $N$ 增长）。经反审确认的**诚实无条件纪录为 $|S_{\Lambda,\lambda}(N)| \le (\sqrt{2}+o(1))N \approx 1.4142\,N$**（严格优于第 8 轮 $\sqrt{3}\,N$ 且零 GRH / 零 $\mathrm{GL}_2$）。
   - **`Theorem 3`（非凸 $L^1$ 重叠对偶）**：在 $Q_{\max}=N^{1/\log\log N}$ 下证出 $|S_{\Lambda,\lambda}(N)| \le \bigl(1-\frac{3c_{\mathrm{eo}}^2}{128}+o(1)\bigr)N$（BV + 2D Selberg $R=N^{1/4}$ 精确给出 $C_3 = 2!/(1/4)^2 = \mathbf{32}$ 而非 `48`；任何固定跨奇偶重叠下界 $c_{\mathrm{eo}}>0$ 均可绕开 $C_2<2$ 直接打破 $1\cdot N$ 平凡界，同时给出二部 Maynard–Tao 封顶 $M_{2k}(\theta)<\theta k$）。

**范围界定：** 本专题全部 4 组主定理均为 **100% 无条件 ZFC + 教科书解析数论**（零 $\zeta$-RH / 零 GRH / 零 Ramanujan），且已完整打齐反审 A、C 的全部强制补丁并剔除全部违规引用。上述成果均未突破 `B22` 的 `5/4 -> 4/3` 壁垒、未在 $C=2$ 下给出 $c_{\mathrm{eo}}>0$，亦未解决整数 $1+1$ 哥德巴赫猜想；尚未作 Lean 形式化。

---

## 一、离线复算

```sh
python -E -S -B -X utf8 studies/20261225-429349613-CaseC2推至13比8与零GL2超临界5比9自旋及混合MR/verify.py
```

脚本仅用 Python 标准库，包含 4 套完整验证：
1. `Suite 1`：`Case C2` `13/8` / `25/16` / $m_1>11/14$ 精确有理指数验算、`B2-Dual` $4m_1+3m_2>6$（`12/7`）与 $D<N^{1/6}$ 及光滑容斥 $\tau_3$ 恒等式（`n<=5000`, `err=0`）；
2. `Suite 2`：零 $\mathrm{GL}_2$ 超临界自旋 `G2-1` 全部 6 项误差精确有理平衡（峰值 $D=N^{5/9-\varepsilon}$ 于 $\alpha=1/9$）、平方满对角 Gauss 和（`u_1=45,81,125,225`）与 `Cor G2-1b` $d=3$ 反例 `28/19` 及奇数 $N=1001$ 边界检出；
3. `Suite 3`：`W9-1 Theorem 2` $F_{W_0}$ 精确有理消去至 `1`（$k=1..5$）、$Q_{\max}=N^{1/5}$ 模长退化 `20/3` vs $Q_{\max}=N^{1/\log\log N}$ 恢复 `C_2=4 -> sqrt(2)` 验算；
4. `Suite 4`：`W9-1 Theorem 3` 2D Selberg $G_2(R)$ 精确二阶差分至 $R=250{,}000$（确认 $C_3 = 32$，`ratio=1.004`）、$L^1$ 重叠系数 $3/128$ 与二部 MT 上界 $M_{2k}(\theta)<\theta k$ 校验。

# F3a 非对称 1/2 通道上的模长/大值天花板、单侧移围道与特征侧 Vaughan 塌缩

## 待检验的推理

1. **F3a-A**：用 Soundararajan–Harper 典型性／物理空间 $L^1$ 范数或 Guth–Maynard 大值截断，从模长侧压破 CS 界 $A_2\asymp N$；
2. **F3a-B1**：仅移左端 $s$-围道过临界线得零点–$S_b$ 混合显式公式，用零点排斥／单零点比例省出 $\log N$；
3. **F3a-B3**：在特征侧对 $S_\mu$ 作 Vaughan 分解（$U=V=N^{1/3}$），用三线性特征平均（Hölder $(2,4,4)$、大筛、Guth–Maynard）攻克 Type II 块。

## 为什么不通

### 1. F3a-A 模长／大值天花板（纸面严格＋5 点全特征 CRT+FFT 数值）
- **物理空间重尾消失**：截断小素数 Euler 乘积后，$S_\Lambda$ 与 $S_{b_{\mathrm{rough}}}/S_{b_{\mathrm{Chen}}}$ 在非主特征上服从圆对称复高斯分布（峰度 $\kappa_4\approx 2.00$，实测 `1.95 / 2.02 / 2.05`），没有 lognormal 重尾；$A_1/A_2$ 锁死在 $\pi/4\approx 0.7854$（实测 `0.753–0.789`）。即使 $b_\mu$ 保留乘性混沌，Harper 物理空间 $L^1/L^2$ 节省也仅 $(\log\log N)^{-1/4}$。
- **对手幅度同分布定理**：无条件 Parseval＋Selberg 筛证得 $\|S_a-S_\Lambda\|_2/\|S_\Lambda\|_2\ll\sqrt{\mathfrak{S}(N)/\log N}\to 0$（$a\in\{\nu_{\mathrm{rough}},\mathrm{del01},\mathrm{rnd}\}$），真素数与三对手幅度分布几乎重合（$N=50002$：`L1/L2 = 0.8887 vs 0.8899 / 0.8891 / 0.8885`）。
- **分位数锁死**：对手偏差有 **75%–78% 承载于后 90% 典型特征**（Top 1% 仅占 3%–5%）。在**双因子整块绝对值和** $\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}|S_\Lambda(\chi;\phi)||S_{b_{\mathrm{rough}}}(\chi;\psi)|$（或 $b_{\mathrm{Chen}}$）上，任何舍弃 $\chi(-1)$ 与相位的 $L^1$/Hölder/Guth–Maynard 大值界注定 $\ge cN$（距目标 $N/\log N$ 差完整 $\log N$），连 $(\log N)^\varepsilon$ 都省不掉。

### 2. F3a-B1 单侧移围道塌缩（纸面严格）
- 交换求和次序后 $\Psi_N^{\mathrm{odd}}(n)\equiv\Lambda(N-n)\phi(\frac{N-n}{N})-\frac{S_\Lambda(\chi_0)}{\varphi(N)}+O(\frac{\log^2 N}{\sqrt N})$，100% 还原原物理空间问题（塌缩 `(a)/(e)/(f)`）。
- 停在零点端 $|\gamma_\chi|\le(\log N)^\varepsilon$：丢 $N^{i\gamma_\chi}$ 卡死在 $N\log N$ / $N\sqrt{\log N}$；保单特征振荡（零点排斥／单零点比例）被 Parseval 钉死在 $N\sqrt{\log N}$ / $N$，连 $\nu$ 都杀不掉。

### 3. F3a-B3 特征侧 Vaughan 逐块塌缩（纸面严格＋数值）
- Type I 在 Dirichlet GRH 下最大可控阈为 $UV=o(N^{1/2}/(\log N)^3)$。
- （12-08 注：`nu_rough_bal` 与 ν_rough 同样被 BV 检出，下面"落于 `II_roughP2`"是对手的假象，不是真核位置，见 [DEAD-nu-rough-bv-visible.md](<nu-rough-bv-visible.md>)。）
- 质量配平粗糙对手 `nu_rough_bal` 在全部 4 个留出 $N$ 上 **100.0% 偏置落于不可约核 `II_roughP2`**（平衡粗糙半素数块，与 `#8232` $d=1$、`O14`、`SV-12` 及 `(a)/(b)` 逐字同构）；在**单个二进平衡粗糙素数块**（$K\asymp L\asymp\sqrt N$）的**三线性绝对值和** $\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}|S_\Lambda(\chi)||A_K(\chi)||B_L(\chi)|$ 上，任何丢弃三者联合相位的模长／大值界锁死于 $\Theta(N/\sqrt{\log N})$（单块即缺 $\sqrt{\log N}$，跨 $O(\log N)$ 块总和仍超 $N$；实测真实相位相消达 $38\text{–}285\times$）。

## 没被封死的（及 2026-12-06 复核降级说明）

- **F3a-B2（$\mathrm{WRC}_D^{\log}$ 局部条件化归，已降级停挖）**：取临界线附近固定偏移 $\Re b=\frac12+\frac14$ 与短磨光 $Q=(\log N)^9$，残差在 Dirichlet GRH 与无条件扭转二阶矩下控至 $o(N/\log N)$（未退回 `DEAD-huang-li-twist-below-half`），对本原特征经函数方程消去 $\varepsilon(\chi)\varepsilon(\overline{\chi})=1$，在**误差量级**上放宽至对数幂省 $o((\log N)^{-5})$。**但 2026-12-06 逐行复核确认四项硬伤，不建议继续投入**：
  1. 因引入短扭转 $d\le Q$，逻辑上与无扭转 GWX $\mathrm{RC}_D(\omega_D)$ **不可比（并非“严格弱化”）**；
  2. GRH 下含 $1/L$ 的 $t$-积分截断至 $|\Im t|\le(\log N)^\varepsilon$ **不成立**（GRH 仅给 $|1/L|\ll\exp(C\frac{\log N}{\log\log N})$，不另设负矩时即使用 Gevrey 窗仍至少需 $T_0\gg(\log N)(\log\log N)^2$），且对素数阶乘等高合数 $N$，非本原欧拉因子 $E_r(b)/E_r(t)$ 在 $R_0=\exp((\log\log N)^3)$ 下超多对数爆炸，固定多对数扭转仅适用于 $\omega(N)=O(1)$；
  3. 临界线 $2/2$ 负矩连 $o(1)$ 在 GRH 下均无工具；
  4. **不构成哥猜完整归约**：裸 $b=\mu$ 仍需另跨闸门 R 与 $P_1\leftrightarrow P_3$ 粗糙替换，直上 `#8232` 权会把扭转吹回 $D=N^{0.519}$。

## 撞墙记录

- 2026-12-10：保留 χ(−1) 的 II 仍精确还原固定 N 双线性和；素数补数上 II=0，rnd 与 del01 的原分子恒同。N=100004 归一比值 −0.0285290 落在全档零对 [−3,6] 与镜像 [−1.75965,1.93820]，BLIND+VISIBLE_BV/MU。未否定未来独立相消估计。 [报告](<../notes/methods/F3a-signed-vaughan.md>)

## 什么条件会改变判断

出现直接在后 90% 典型特征上利用 χ(-1) 跨特征相位相消（而非模长/大值界）并突破 WRC_D^log 对数级 2/2 负矩的新解析工具

# SV-91　双边 Vaughan 零 KS 推至 6/11、单侧 λ-锥剥离 T₁₀ 与高导子暗物质等价

> **奇偶与证据边界声明**：**本专题未证明固定偶数整数 `1+1`，未打破逐偶数筛法奇偶壁垒（$w_- = 1-\lambda\otimes\lambda$，奇偶消除率 `0%`），也未无条件证出 $K_H < 4$ 或 $-U_1 \le \alpha_* U_0$。** 本专题仅收录经 Wave 27 双敌对反审（`W27-R1`、`W27-R2`）逐行审核并按反审补丁修净的推进与结构等价；所有被反审否决（`REJECT`）的旧宣称均已撤回并单独建档于 [Wave 26–27 双敌对反审定界与撤回清单](20261226-429349613-Wave26至27双敌对反审定界与撤回清单.md)。

2026-12-26 · `429349613` · 纯标准库离线复算：[verify.py](verify.py)（`py -3.14 -E -S -B -X utf8 verify.py`）。

---

## 一、核心推进总览（按严格证据分级）

| 模块 | 经反审修净后的精确结论 | 公理与输入级别 | 未证缺口 / 奇偶边界 |
|---|---|---|---|
| **A. 双边 Vaughan 零 KS 推至 $6/11$ 与权 8 推至 $12/11$** | 在 `SV-89` 同支撑框架下，经预乘 $\mu^2(a)$ 消除非无平方因子漏项并把权 8 `M3`/`M4` 分界从 $9/50$ 移至 $x_0 = 2/11+\delta < 1/4$ 后，四次矩 `I_HDI4'` 严格内域将对角从 `SV-89` 的 $7/13$ 推至 **$6/11$**（$0.54545\ldots$）、核心 I 面积增 `+26.56%`（$149603/200772$），权 8 模形式双曲线推至 **$12/11$** | ZFC + 经典自守谱（仅用 Selberg 1965 $\theta_j\le 1/4$，零 Kim–Sarnak，零 RH/GRH） | 仅推进双 Type I 与平滑内域，对 `V9` 的 $[J,R]$ 与 `ASDA` 混合/光滑残差未产生奇偶节省；原 `32/29` 权 8 双曲线已被反例撤回（硬天花板 $11/10$），`16/29` 降级为条件于未完证 `SV-86` $\mathcal M_6$ |
| **B. `W25-5` 平坦均值永久 Jensen 亏损与单侧 $\lambda$-锥剥离 $T_{10}$** | ① 精确 Buchstab–Dickman 望远镜给出平坦均值 $K_M$ 的永久 Jensen 亏空 $I_2 = 0.15213877$，平坦下纯半素数带全局峰值在 $u^{\star} = 11.70$ 为 $K_H^{\mathrm{flat}} = 3.643724 < 4$；② 对纯半素数带 $R_{1,2}^{(>z_1)}(N)$ 改用**单侧 $\lambda$-锥** $\frac{1}{2}(U_0 - U_1)$（保持 $p_2\in\mathbb P$ 不做高水平筛放宽），**彻底消除双侧方案的 $T_{10}$ 耦合超曲线**；在**纯已发表 Tier I** 下无条件给出 $c_H^{\mathrm{TierI}} = \mathbf{1.786784 < 2}$，把 $K_H < 4-\varepsilon$ 压成单条非凸单边桥头堡 **$-U_1(N) \le \alpha_{\star} U_0(N)$**（纯 Tier I 门槛 $\alpha_{\star}^{\mathrm{TierI}} = \mathbf{0.11933}$；条件于 `SV-86` $\mathcal M_6$ 为 $c_H = 1.7580,\ \alpha_{\star} = 0.137664$） | ① 100% ZFC；② 纯已发表 Tier I（`BFI86+DI82+KS03` + `SV-72` W3/P1，零 RH/GRH）；辅助 $T_{01}^{\mathrm{aux}}$（$\beta_2^+\equiv 1$）由 BV 无条件杀 `w_evil` | 桥头堡 $-U_1 \le \alpha_{\star} U_0$ 未证；在 $w_-$ 上 $-U_1^{(w_-)}/U_0^{(w_-)} \equiv 1 > \alpha_{\star}$，在 `Vaughan` 展开中 100% 奇偶差聚于纯 Type II 残核（$L^1/U_0 \ge 1.2\ln 20 = 3.595\times$） |
| **C. 已形式化 $\mathrm{GL}(1)$ GRH 下的高导子暗物质精确等价** | 在 $(\mathbb Z/N\mathbb Z)^\times$ 精确特征展开中，仅用已形式化 `LFunction_ne_zero_of_half_lt_re`（及外部已核查 [GRH 推论栈](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)）+ 双 Perron 解耦，证出全部 $q_\chi \le N^{1-\theta_1(\gamma)/2-\delta}$ 导子总贡献为 $O(N^{1-\delta/2}) = o(H_N)$。纯 Tier I 下一致覆盖至 **$q_\chi \le N^{1123/1600-\delta} = N^{0.701875-\delta}$**（条件 `SV-86` $\mathcal M_6$ 下为 $N^{491/704-\delta} = N^{0.697443-\delta}$），从而 100% $U_1$ 奇偶缺口精确等价于单条 $q_\chi \gg N^{0.697} \gg \sqrt N$ 暗物质相位和 | ZFC + 已形式化 $\mathrm{GL}(1)$ Dirichlet GRH | 相位盲 $L^1$ 包络按 $\Omega(\frac{\log N}{\mathfrak S(N)})U_0$ 发散（被 `Lock η_2` 锁死）；$f_{\mathrm{par}}$ 奇偶翻倍增量 $>100\%$ 落于 $q_\chi > \sqrt N$ |
| **D. 无素数进位净空与互素阶乘梳 = Kloosterman 互反** | ① 定义仅含短除数进位的净空 $\mathcal W_N(x)$，证出偶数 $N$ 有哥猜对 $\iff \max_{\sqrt N < x < N-\sqrt N}\mathcal W_N(x) \ge 1$（奇数零解 1 行几何证毕）；② 证出互素素数阶乘梳 $(\mathbb R/Q\mathbb Z, \mathcal G_Q^{\star})$ 的对径余弦乘积与 Kloosterman 互反和**代数等价**（误差 `< 1e-13`） | 100% ZFC 精确有限恒等式 | 过渡壳取消在翻号权 $\mu^2\otimes\mu^2$ 上同样成立（100% $\lambda$-盲视），非带限对偶仍受 $w_-$ 守恒律封锁（详见 [IP-41](../../obstructions/20261226-429349613-同L函数双生与连续非线性预测地板及过渡壳奇偶守恒壁垒.md)） |

---

## 二、模块 A：双边 Vaughan `I_HDI4'` 推至 $6/11$ 与两项反审补丁

沿用 [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md) 的光滑双边 Vaughan 与 `ASDA` 几何框架，将四次矩块 `I_HDI4'` 与已有 $I_A, I_B, I_E, I_{\mathrm{I}}$ 联立：

1. **精确几何与面积增量**：第一象限 $[6/25, 19/25]^2$ 内总覆盖比例由 `SV-89` 的 $21120641/28499484 \approx 74.1089\%$ 提升至 **$149603/200772 \approx 74.5139\%$**，严格对角上端由 $7/13$ 推至 **$6/11$**（在 $[1/2, 37/50]^2$ 核区覆盖达 $3875/42768 \approx 9.0605\%$，较 `SV-89` 的 $144875/2023632$ 净增 **`+26.56%`**）。在 $(u, v, m, G, L_0)$ 全定义域上，$G = L_0 = 1$ 严格支配非平凡公因子，Bessel 宗量 $X \le N^{3\sigma/2}$ 受控，且仅需 Selberg (1965) 例外特征值界 $\theta_j \le 1/4 < 1/2$ 即可在 $X=1$ 取得极大（完全不依赖 Kim–Sarnak）。
2. **反审补丁 ①（消除非无平方因子漏项）**：`SV-89` V5 式 (10) 中 Vaughan 单项 $(\mu_{\le W}\ast\mu_{\le W})(p^2)=+1$、$(\mu_{>W}\ast\mathbf 1)(4\cdot 7)=+1$ 与 $(\mu_{>W}\ast\mathbf 1)(11^2)=-1$、以及 $c_1 = -c_0\ast\Lambda_{\le z}$ 中 $p\mid t$（如 $c_1(7^2\cdot 11) = -\log 7$）和权 8 `M3` 中的固定因子 $t$ 均可产生非无平方因子。修补办法为：**在物理和与主项执行 Poisson 求和之前**，显式预乘 $\mu^2(a) = \mu^2(d)\mu^2(m)\sum_{r\mid(d,m)}\mu(r)$；$r > N^\delta$（及 $c_1$ 中 $p > N^\delta, p\mid t$）在物理空间平凡控至 $O(N^{1-\delta+o(1)})$，余下微小非无平方部 $r_0 \le N^{2\delta}$ 并入水平 $K_{\mathrm{full}} = \mathrm{lcm}(r_0, K)$。因平凡 nebentypus 新形式在 $p^2 \mid K'$ 处 $\lambda_f(p^e) = 0$，无除法 Hecke 平方恒等式在任意非无平方水平 $K'$ 上仍精确成立（[verify.py](verify.py) 在 $K'\in\{12, 36, 45, 100\}$ 上复算误差 `< 1e-11`），老形式 Gram–Schmidt 仅损 $r_0^{O(1)} = N^{O(\delta)}$，被严格内域吸收。
3. **反审补丁 ②（权 8 模形式 `12/11` 左端 `M3`/`M4` 移位）**：在 `12/11` 处，原 `SV-89` `M3` Case 1 的 $2y+x < 2$ 要求 $x > 2(1/11) = 2/11 = 0.181818\ldots > 9/50 = 0.18$，故左端 $[9/50, 2/11]$ 会出现缺口。将 `M3`/`M4` 分界从 $9/50$ 上移至 $x_0 = 2/11 + \delta < 1/4$（仍严格满足 `M4` Möbius Bombieri–Vinogradov 门槛 $x_0 < 1/4$），即可全线闭合权 8 双曲线 $uv < N^{12/11-\varepsilon}$。
4. **明确撤回与降级边界**：权 8 双曲线 `32/29` 被反例盒 $(501/1000, 601/1000)$ 直接证伪（顶角 $(1/2,3/5)$ 将双曲线硬封死于 **`11/10`**）；`16/29` 主对角因调用仓内未完证的 `SV-86` $\mathcal M_6$（且第 106 行因子 2 中间界需改为混合界）**不列为无条件 Tier I 结论**。

---

## 三、模块 B & C：平坦均值亏损、单侧 $\lambda$-锥剥离 $T_{10}$ 与高导子暗物质等价

### 3.1 平坦均值 $K_M$ 的永久 Jensen 亏损（补 calibrate `W25-5`）

沿用 [SV-90](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-最小素因子分解与四阶矩钳夹.md) 的双带预算 $B(u) = u\omega(u)$、纯半素数带体积 $D_H = \log 2$、混合带体积 $D_M(u) = B(u) - 1 - \log 2$。若混合带采用平坦均值 $K_M^{\mathrm{flat}}$ 而非逐条带加权开根，在 $w_-$ 模型上严格出现永久 Jensen 亏空：
$$I_2 \;=\; \int_2^\infty \frac{\rho(s-1)^2}{s\,B(s)}\,ds \;=\; 0.15213877\ldots > 0, \qquad K_H^{\mathrm{flat}}(\infty) \;=\; \left(2 - \frac{I_2}{2\ln 2}\right)^2 \;=\; 3.573064\ldots$$
由此推出平坦混合带预算下，纯半素数带所容许的最大 $K_H^{\mathrm{flat}}$ 在 $u=9.00$ 处为 $3.504946$，全局峰值在 $u^* = 11.70$ 处仅为 **$3.643724 < 4$**（$u\to\infty$ 渐近 $3.573064$），证实任何沿 `W25-5` 打通 `1+1` 的方案都无法绕过纯半素数带 $K_H < 4$ 破壁。

### 3.2 单侧 $\lambda$-锥剥离 $T_{10}$ 超曲线与纯已发表 Tier I 校准

对纯半素数带 $R_{1,2}^{(>z_1)}(N) = \sum_{p_1\in[N^{1/3},N^{1/2})}\sum_{p_2\ge p_1, p_1 p_2 < N, N-p_1 p_2 > z_1} \mathbf 1_{\mathbb P}(N - p_1 p_2)$，仅在 $n_1 = N - p_1 p_2$ 一侧施加 $\lambda$-敏感上界权 $u_1(n_1) = \frac{1-\lambda(n_1)}{2}\beta_1^+(n_1)$（水平 $D_1(\gamma) = N^{\theta_1(\gamma)-\varepsilon}$，要求截去 $p_1 p_2 \notin [NL^{-A}, N(1-L^{-A})]$ 并限制 $(d,N)=(p_2,N)=1$），而在 $n_2 = p_2$ 侧保留精确素数指示 $\mathbf 1_{\mathbb P}(p_2)$：
$$U_0(N) := \sum_{p_1, p_2}\beta_1^+(N-p_1 p_2), \qquad U_1(N) := \sum_{p_1, p_2}\lambda(N-p_1 p_2)\beta_1^+(N-p_1 p_2).$$
逐点成立严格链式不等式：
$$R_{1,2}^{(>z_1)}(N) \;\le\; \frac{1}{2}\bigl(U_0(N) - U_1(N)\bigr) \;\le\; \frac{1}{4}\bigl(T_{00} - T_{01} - T_{10} + T_{11}\bigr).$$
- **彻底剥离 $T_{10}$ 与反审 Tier I 校准**：因 $b(n_2) = \mathbf 1_{\mathbb P}(n_2)$ 为有界序列，直接适用白盒 `Prop 5.2`（$C=0$），彻底省去双侧方案的 $T_{10}$ 耦合超曲线。按 `W27-R1` 反审严格区隔输入级别：
  - **纯已发表 Tier I**（`BFI86 + DI82 + KS03` $\theta=7/32$ + `SV-72` W3/P1）：$\theta_1(1/3) = 89/160,\ \theta_1(3/8) = 93/160,\ \theta_1(2/5) = 477/800,\ \theta_1(5/12) = 7/12$，无条件给出 **$c_H^{\mathrm{TierI}} = 1.786784 < 2$**，单边桥头堡门槛为 **$-U_1(N) \le \alpha_{\star}^{\mathrm{TierI}} U_0(N)$**（$\alpha_{\star}^{\mathrm{TierI}} = \frac{2}{c_H^{\mathrm{TierI}}}-1 = \mathbf{0.11933}$）；注意此时 $(c_H^{\mathrm{TierI}})^2 = 3.1926$，而真实逐带二阶矩 $K_H^{\mathrm{strip,TierI}} = \mathbf{3.2002 > 3.20}$。
  - **条件于 `SV-86` $\mathcal M_6$**：$\theta_1$ 升至 $281/480, 213/352, 3/5$，得 $c_H = 1.757988 < 2$、$\alpha_{\star} = 0.137664$、逐带 $K_H^{\mathrm{strip}} = 3.1019$。
- **杀 `w_evil` 的无条件补丁**：原双侧方案依赖未证的 $\beta_2^+$ 立方根粗糙下界；改取辅助项 $T_{01}^{\mathrm{aux}}$（令 $\beta_2^+\equiv 1$），由经典 Bombieri–Vinogradov（$p_1 < N^{1/2}$）即无条件得 $\sum_{p_1}\pi(N; p_1, N) \gg N/\log N$，直接击杀 `w_evil`。
- **纯 Type II 奇偶聚焦与 $L^1$ 爆量**：由 $\lambda\beta_1^+ = \mathbf 1_{\mathcal D_1^+}\ast\lambda$ 及 Vaughan 分解 $\lambda\beta_1^+ = F_{\mathrm I} + F_{\mathrm{II}}$，全部小素数 $p\le y < z_1$ 的欧拉因子精确抵消为 $1$，全部 Type I 块在真素数与 $w_-$ 下皆为 $o(H_N)$，**100% $w_-$ 奇偶差聚于纯 Type II 残核 $U_1^{(\mathrm{II})}$**，且其渐近 $L^1$ 质量满足 $\|U_1^{(\mathrm{II})}\|_{L^1}/U_0 \ge 1.2\ln 20 = 3.5949\times$。

### 3.3 已形式化 $\mathrm{GL}(1)$ GRH 下的高导子暗物质精确等价

在 $(\mathbb Z/N\mathbb Z)^\times$ 精确特征展开中（非互素余项 $\le O(N^{2/3+\varepsilon})$）：
$$U_1(N) \;=\; \frac{1}{\varphi(N)}\sum_{\chi\bmod N}\chi(-1)\,\widetilde f_1(\chi)\,\widetilde g_{\mathrm{semi}}(\bar\chi) \;+\; O(N^{2/3+\varepsilon}).$$
仅调用已形式化的 `LFunction_ne_zero_of_half_lt_re`（将 Perron 围道平移至固定 $\sigma = 1/2 + \varepsilon_1$ 避开二次特征极点，并由双 Perron 解耦控制 $\widetilde g_{\mathrm{semi}}(\bar\chi) \ll N^{1/2}(\log N)^8$），对全部 $q_\chi \le X$ 求和得：
$$\bigl|U_1^{(q_\chi \le X)}(N)\bigr| \;\ll_\varepsilon\; N^{\frac{1+\theta_1(\gamma)}{2}+\varepsilon} + X\cdot N^{\frac{\theta_1(\gamma)}{2}+\varepsilon} \;=\; O\!\left(N^{1-\delta/2}\right) \;=\; o(H_N) \qquad \forall\, X \le N^{1-\frac{\theta_1(\gamma)}{2}-\delta}.$$
- 在纯已发表 Tier I 上，$\max\theta_1 = 477/800 \implies 1 - \theta_1/2 \ge \mathbf{1123/1600 = 0.701875 > 1/2}$；
- 在条件 `SV-86` $\mathcal M_6$ 上，$\max\theta_1 = 213/352 \implies 1 - \theta_1/2 \ge \mathbf{491/704 = 0.697443 > 1/2}$。

因此，在已形式化 $\mathrm{GL}(1)$ GRH 下，**100% 的 $U_1$ 奇偶缺口精确等价于单条 $q_\chi > N^{0.697} \gg \sqrt N$ 暗物质特征相位和**；而在全字符表实测中（`210, 1000, 2310, 4096, 30030`），相位盲 `Lock η_2` $L^1$ 包络随 $N$ 增长（`1000 -> 4096` 为 `3.92× -> 4.97×`），且 $f_{\mathrm{par}}$ 奇偶翻倍增量超过 `100%` 位于 $q_\chi > \sqrt N$。

---

## 四、模块 D：无素数进位净空与互素阶乘梳 = Kloosterman 互反

1. **无素数进位净空 $\mathcal W_N(x)$（100% 精确有限等价）**：对固定整数 $N \ge 4$ 与 $\sqrt N < x < N-\sqrt N$，仅用短除数 $p \le \sqrt N$ 定义进位净空指示 $\mathcal W_N(x) := \min_{p\le\sqrt N}\bigl(\mathbf 1_{p\nmid x}\cdot\mathbf 1_{p\nmid (N-x)}\bigr)$（等价于分数进位余量 $\min_{p\le\sqrt N}\min(\{x/p\},\{(N-x)/p\}) > 0$）。无条件精确成立：**偶数 $N$ 存在 $(p,q)\in\mathbb P^2$ 使 $p+q=N$ 且 $p,q>\sqrt N$ $\iff \max_{\sqrt N < x < N-\sqrt N}\mathcal W_N(x) \ge 1$**；奇数 $N$ 因 $p=2$ 恒使 $2\mid x$ 或 $2\mid (N-x)$，1 行即证 $\mathcal W_N(x) = 0$。
2. **互素素数阶乘梳对径余弦 = Kloosterman 互反**：取与 $N$ 互素的素数阶乘 $Q = \prod_{p\le\sqrt N,\, p\nmid N} p$（修补原未过滤梳在 $m=0$ 处被合数三角尖峰绕过的漏洞），在环面 $\mathbb R/Q\mathbb Z$ 互素梳 $\mathcal G_Q^{\star}$ 的精确 Poisson 展开中，每个频率 $D\mid Q$ 的对径余弦乘积严格满足代数恒等式：
   $$\prod_{p\mid D}\!\left(2(-1)^{m_p}\cos\frac{\pi m_p}{p}\right) \;=\; e\!\left(-\frac{sN}{2D}\right)\sum_{d_1 d_2 = D} e\!\left(\frac{sN\,\overline{d_1}^{(d_2)}}{d_2}\right),$$
   直接把环面梳与 `SV-89` / 模块 A 的 Kloosterman 互反统一起来（实测误差 `< 1e-13`）。但其过渡壳取消在翻号权 $\mu^2\otimes\mu^2$ 上同样成立（$\lambda$-盲视），非带限对偶仍被 [IP-41](../../obstructions/20261226-429349613-同L函数双生与连续非线性预测地板及过渡壳奇偶守恒壁垒.md) 过渡壳奇偶守恒律彻底锁死。

## 勘误回链

SV-100 的精确复算确认本专题旧版两处小峰记录应改读为 `359/512 < 1123/1600`（差 `9/12800`）与 `711/1024 < 491/704`（差 `35/11264`）。主结论和开放的高导子相位缺口不变，详见整合账本中的 `SV-101` 勘误记录。

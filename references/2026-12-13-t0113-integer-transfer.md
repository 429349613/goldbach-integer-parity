# Z0001：可用输入、量词、障碍和原文索引

日期 2026-12-13。以下是论文/仓库的陈述核对，不是重新构建外部 Lean 工程，也不是独立证明所有前提。研究对象固定为每个充分大偶数 N，m=N−p 在中间三分之一。L=log N，𝔖(N)=2∏_{ℓ>2}(1−(ℓ−1)⁻²)∏_{ℓ>2,ℓ|N}(ℓ−1)/(ℓ−2)。比较尺度为无权 𝔖(N)N/L² 或带 log p 的 𝔖(N)N/L。下文固定移位 h 不能代替反射 N−p；在全支撑的符号节省不能逐项带上幂次粗糙权。

## 查核范围和版本

分别查 arXiv 和 Hexagon Math（含 11P32、11N05、11N37 专题和站点限定检索），按 Chowla/Elliott 与 shifted prime、Goldbach/parity/prime complements、Type II 与 well-factorable 新进展、errata/withdrawal/correction 等组交叉检索；查 GitHub 的具体文件和公开核验报告。优先查带版本原文。不是穷尽清单。无查得的勘误不作正确性保证；未计入 [arXiv:2611.09007v2](https://arxiv.org/abs/2611.09007)（11 月 21 日撤回）。

### 有符号相关与反射

|来源及深度|实际输入/输出|与本轮的距离|
|---|---|---|
|[Lü–Wang–Wu 2610.20242v2](https://arxiv.org/abs/2610.20242v2)，摘要和版本|p+2 的 μ 和为 o(π(x))；不是在此核验整个行列式论证。|移位、精度、粗糙范围均不同。|
|[Lichtman 2611.28392v1](https://arxiv.org/pdf/2611.28392v1#page=2)，Th 1.1–1.2|μ(n)μ(n+1) 的和 ≪ε x log^{-1+ε}x；作者说明 λ 及固定非零移位相同。伴随 p+2 陈述 ≪ε π(x) log^{-1/2+ε}x，本次不以其为独立详证。|固定移位，不是 N−p。|
|[Hughes 2612.15815v1](https://arxiv.org/pdf/2612.15815v1)，Th 1–3、Prop 4、Cor 10 及 pp.6–7|两固定正斜率非比例仿射式，μ 对任意 1-有界乘性函数的和 ≪ x log^{-1/2+η}x，双 μ/λ 为 ≪ x log^{-1+η}x。Th 3：a≥1、ν≠0 固定、0<η<1/2，log^{B₀}x≤w≤exp(√log x)，素数 log p 对 f(ap+ν) 与 Cramér 预筛的差 ≪_{η,a,ν} x log^{-1/2+η}x。Prop 4：a=1 时有依赖 x,w 的乘性符号使差 ≫_ν x log log x/log x。|不适用负斜率且截距随 N 增长；即便迁移，无法对全体 f 统一给 o(x/log x)。不排除指定 f 的单侧估计。作者报告 Lean 4.35.0 双内核：Prop 4 无额外假设，Th 1–3 仍显式传入文献 [1] Th 1 两不等式、[13] Th 1.1、[11] (5.80)，非完全零输入形式化。|
|[Goldbach-Proofs/binary-goldbach-chowla，README 与 Results.lean](https://github.com/Goldbach-Proofs/binary-goldbach-chowla)；[Visio-Vanitas](https://github.com/Visio-Vanitas/goldbach-chowla)|前者调用 New.grh，报告对 f=μ、λ 的 Σ_{0<m<N}f(m)f(N−m)=o(N)，充分大偶数上 ≪ε N/L^{1−ε}。后者报告以 DirichletGRH 为显式参数的全支撑 Lean 反射结果，质数侧推论 Theorem C 为纸面。|真实反射方向对，但既无两侧幂次粗糙条件，也无任意双侧除数权；裸和误差相较 N/L² 仍大。|
|[W. Aquila，Hexagon:2612.00985v1](https://hexagonmath.org/pdf/2612.00985v1)，pp.1–4 Th A/B、Cor 1|对每个固定 0<δ<1、任意平方自由 k≤N^δ 且 (k,N)=1 的子集，q_k≤L^C、(a_k,q_k)=1，T_k(y)=Σ_{p≤y, k∣N−p, p≡a_k(q_k)} f(N−p) log p。Σ_k max_{y<N}∣T_k(y)∣ ≪ N L^{−c} Σ_k 1_{a_k≡N mod (k,q_k)}/φ([k,q_k])+N L^{−A}。QRH(7/8) 外，(I) 依赖 H2′ 中的 LWW 证明步骤 c<1/10；(II) 另用 Guo affine，c<1/2。后者导出无平方补数粗糙限 exp(L^t)、0≤t<1/2 时奇数重数占比 1/2+O(L^{−c})，c<1/2−t。|不能取 t=1 或 y=N^θ。Th B(ii) 给定其基线 (16)，1/2≤s<1 有无素数非负假权、上限两倍、普通除数数据到任意固定 N^δ、裸符号任意对数精度且每个完整幂次 dyad 的绝对和与中心化绝对误差均 ≍N L^{−2s}，仍满足 Th A 上界。**没有**证明它保留本题所需的真实联合粗糙符号；B(iii) 另需假设。|
|[Hexagon:2612.01454v1](https://hexagonmath.org/2612.01454v1)，摘要及作者注|Dirichlet GRH 下报告冯·曼戈尔特卷积误差均方 ≪ε X^{19/8+ε}、例外数 ≪ε X^{3/8+ε}，作者称有条件 Lean 证明。|例外上界不是零例外，未核源码。|
|[Hexagon:2612.01049v1](https://hexagonmath.org/2612.01049v1)，摘要|单模奇特征零点 form factor 已得 ∣α∣≤1 主项；延伸 1≤∣α∣<2 的精细展开为猜想。|GRH 不是所缺 pair correlation。|

### 素数分布、反模型与筛层

|原始出处|输入、结论、代价|
|---|---|
|[Ford–Maynard 2407.14368v1](https://arxiv.org/pdf/2407.14368v1)，(I),(II),(w)、Th 2.1–2.2、2.7、4.16|w=a−b 支撑 (x/2,x]；(I) Σ_{d≤x^γ} τ(d)^B max_{I 区间}∣Σ_{dn∈支撑,n∈I} w_{dn}∣ ≤x/log^B x；(II) (x/2)^θ<m≤x^{θ+ν}，任意两边 τ^B 有界系数的该 w 双线性和同精度；(w) Σ∣w∣τ≤x log^ϖx，逐点 w≥−x^{ν/10}。Th 2.2(a) 在规定区域 Q 满足 A1、A2 且 B 足够大才得任意对数精度素数差。Th 2.1 对 γ<1、足够窄的 ν 存在无素数模型；4.16 在 γ<1/2 且 γ 不属于 II 区间有此模型。2.7 的 0.1663 是 [0,ν] 特定比较框架，非任意标记带。|
|[BFI 1986](https://doi.org/10.1007/BF02399204)，[原文](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf) Th 10；[Maynard 2006.07088v1](https://arxiv.org/pdf/2006.07088v1#page=2) Th A、1.1–1.2|非零固定 a 的素数余项，分别为良分权 4/7−ε，三重良分权 3/5−ε、指定良分上界线性筛权 7/12−ε，误差 ≪_{a,A,ε} x/log^A x。不是全模绝对值或移动 a。|
|[Lichtman 2309.08522v1](https://arxiv.org/pdf/2309.08522v1) Th 1.7、(1.6)–(1.7)|三重良分有符号模权，(q,a)=1。取谱参数 7/32，小余类 0<∣a∣<x^ε 为 66/107−ε，反射可用 0<∣a∣<x^{1+ε} 为 153/256−ε，两者误差 ≪_{A,ε} x/log^A x。不能把有符号平均换成模逐项绝对值；也未验证本轮权的三重良分。|
|[Pascadi 2505.00653v2](https://arxiv.org/pdf/2505.00653v2)，Th 1.3；[R. Li 2611.29075v2](https://arxiv.org/pdf/2611.29075v2) Th 1.1|前者对**固定**非零 a 三重良分 5/8−ε 和指定上筛 3/5−ε。后者亦固定非零 a；如 (II) 对独立双线性除数有界权，2θ₁+θ₂≤1−ε、16θ₁+107θ₂≤41/2−ε、θ₁+θ₂≤8/15−ε，θᵢ=log Qᵢ/log x。均非 a=N 的可直接用输入。|
|[Li–Liu 2606.05224v2](https://arxiv.org/pdf/2606.05224v2)，(1.3),(1.6)、Th 1.1、1.3|每个充分大偶数、全区间 N=p+rq，p,q 为素数，r=1 或素数且 r≤q^{0.9}，计数 >0.0004 C(N)N/L²，2C(N)=𝔖(N)。并未分离 r=1。Th 1.3 的 r≤q^{0.4} 需按原文 **WEH(0.999)**（三类带权移动截断余项），不是直接代入普通 BV。|
|[2607.09110v2](https://arxiv.org/abs/2607.09110v2)，摘要及版本页|12 月 9 日更新；扭曲 EH 误差的非主特征分量按加性参数带权平均，GRH 外需 ζ 非平凡零点单纯性及弱 Gonek–Hejhal。非逐偶数 EH。|
|[Hexagon:2612.00670v1](https://hexagonmath.org/2612.00670v1)、[2612.01170v1](https://hexagonmath.org/2612.01170v1)，摘要|前者 b=0.69979759 的正积分余量仍要求固定余类比较；后者 p<N^{0.915}，补数平方自由且至多二因子，各≥N^{0.093}，下界 ≫N^{0.915}/L²；Y^{0.513} 是其素数段带符号筛余项水平，不是全部反射权的水平。|

### 可检验的独立推论：代价究竟在哪个区间

取 x=2N/3，m∈(x/2,x]，a_m=1_{N−m 为素数} log(N−m)，b_m=∏_{ℓ≤W}(1−1/ℓ)^{-1}·1_{(N−m,∏_{ℓ≤W}ℓ)=1}，ℓ 遍历素数，W=log^C x。差列 w=a−b。对固定 B，C 取足够大的常数，任意固定 ε>0：

1. (I) 在 d≤x^{1/2−ε} 由普通 BV 逐模极大和比较模型给出。a 的每个整区间主密度按乘子 n 为 1_{(d,N)=1}d/φ(d)；非互素时若有素数则 p∣N，中央仅可能 p=N/2，d∣m=p 在此范围不可能。对 τ(d)^B 用 Cauchy 结合平凡误差 O(x log²x/d) 和固定除数矩付 log 幂。b 的密度为 1_{(d,N,P(W))=1}∏_{ℓ≤W,ℓ|d}ℓ/(ℓ−1)；Bonferroni 用相邻奇偶层 K≈log log x，尾由 (Σ_{ℓ≤W}1/ℓ)^K/K! 超过任何对数精度，取整代价 W^{O(K)}=x^{o(1)} 每 d。若 (d,N)=1，漏乘的大素因子相对误差 O(log x/W)；否则漏掉的公因子支付 Σ_{ℓ∣N,ℓ>W}1/ℓ≤log N/W，乘 τ^B 的对数代价可吸收。
2. 计 b 的素数和也用同样截断，因 q∈(x/2,x] 素数，若 ℓ|N 则 q≠0 mod ℓ。其余局部密度 1−1/(ℓ−1)，乘 b 的预筛因子后正是 𝔖(N) 的 ≤W 部分；丢弃的尾相对 O(log N/W)。截断模均 ≤x^{o(1)}，BV 可用，故 Σ_{q prime} b_q∼𝔖(N)x/(2 log x)。闭区间只多一个端点。
3. **未证明的输入**：若对 w 能以足够对数精度给出 FM 的完整 (II)，θ∈(0,1/3]、θ+ν=1/2，近半 (I) 可由 (II) 截取 d 并分离区间补足。具体把 1_{n∈I_d} 对 n 在模 ⌈2x⌉ 上有限 Fourier 展开，频率 k 的每行系数 ≤O(1/(1+∣k∣))，将极大区间与最优符号并入 d 权，损失 O(log x)；要求输入多一层对数。w 有 (w) 的多对数代价。此时 γ=1/2，M=2，A1 对 j≥3 取 ⌊j/2⌋/j，A2 取 h=1，Th 2.2(a) 即给素数和渐近，除 log(N−m) 后得到中央有序计数 ∼𝔖(N)N/(3L²)。这不是无条件进展，而是固定模型下需付的完整输入。仅有 θ≈1/4 到 2/5，而 γ=1/2−ε>2/5，在一般抽象序列上已经落入 Th 4.16 反例域；不能据此否定真实反射序列。**从 1/3 向下移动下端点本身不会弥补缺失的上端。**

## 形式化状态和研究台（2026-12-13 在线）

- [MIT 核验文件](https://math.mit.edu/~drew/grh/)：175,187 模块；riemannHypothesis、riemannZeta_eq_zero_re、LFunction_ne_zero_of_half_lt_re、LFunction_eq_zero_re、LFunction_eq_zero_re_of_isPrimitive。公开记录含三公理、独立内核重放和命题比较。RH 与任意正模数 Dirichlet L（含非本原）的开带零点实部 1/2；右半无零结论须按签名处理主特征 s=1。
- **补充 12 月 12 日新发布**：[OpenAI family 384](https://github.com/openai/math/blob/main/lean/docs/384.md)（核验记录指向 0a7d702ba75d），[MIT ERH](https://math.mit.edu/~drew/erh/) 与 [独立核验](https://mrubinst.github.io/openai-erh-lean-check/)。Lean 4.34.1，1,083 模块，五个命题均报告标准三公理、核回放和两组 Comparator 通过。任意数域 K、任意在 1 外全纯且 Re s>1 与 Dedekind ζ 级数一致的延拓，开带中的零点实部皆 1/2；另有 RH、本原 Dirichlet GRH、有限阶 Hecke 及有限伽罗瓦群 Artin 结果。Hecke 在开带全纯、零点在中线；Artin 在开带零点和**极点**均在中线，非一般自守 GRH。Challenge 文件的占位与 Solution 证明不同。签名核对不等于验证所有数学解读；此处未编译或导入。零点位置本身不提供相关统计或反射双线性界。
- [OurGoldbachProofs/anon-manuscript](https://github.com/OurGoldbachProofs/anon-manuscript/tree/aeb26a6674b2d262d095a3f4cb25ee00309d50a7)，查询 main 期间页面标明的提交如链接；核对各 README 和 00、11 下述 Lean 声明，不据自评给证据升级。
  - [00](https://github.com/OurGoldbachProofs/anon-manuscript/tree/main/00-all-scales-eps-elliott) UnconditionalMain.lean 21 条 theorem，含 unconditional_binary_elliott_joint、unconditional_superpolynomial_rough_liouville_mobius；仓库报告纯 Mathlib Lean 4.36.0。1-有界乘性、拟似距离尺度 M*，D=min(log^{1/A}X,exp(M*/40))，正移位 h≤D^{1/100} 时按 X 归一的误差 ≪D^{−λ₀}；双粗数 μ/λ 的 z≤exp((log X)^{c_z})、h 及模数至指定对数幂，按 ℓ(log z)²/X 归一有对数节省。不是反射 N−m 或固定幂次筛限。
  - [11](https://github.com/OurGoldbachProofs/anon-manuscript/tree/main/11-rci-hardness-implies-goldbach-and-hl) ConservationBridge.lean 的 rci_implies_goldbach_pair 等为条件 Lean 归约：P 与 C₁ 不交，已知命中上下界 L₀、U₀，分母非零，须再有命中率优势 ∣p(C₁)−p(D₀)∣<L₀/∣C₁∣−U₀/∣D₀∣。没有无条件筛界及 RCI 输入。
  - [12](https://github.com/OurGoldbachProofs/anon-manuscript/tree/main/12-fouvry-iwaniec-bombieri-vinogradov-and-artin) 仅论文稿与有限检验。正定对角二元型素数且首坐标素，任意固定除数幂权、端点和余类极大 <1/8；Fouvry–Iwaniec 专类统一公共余类、特定可分模 <3/22（4θ−1/2<σ<1/4−3θ/2）。移位与 Goldbach P₆，不是此处素数对。

**官方题面**：当前工具无 ai4s-local 的 read_task，改为直接只读核对 [主站](https://www.goldbach.tech/) 十个公开 JSON 的 statement、module、depends_on、imports、status、closed_reason；均 imports=[]，未接入证明工程或重放主站证明。完整题号在下表，模块分别为 Conjectures.Goldbach 或 Conjectures.SieveParity 下同名 PascalCase，完整依赖应循链接查看。十项与 references/desk.md 状态相符。

|题号|状态|直接依赖及边界|
|---|---|---|
|[L-goldbach-binary-pointwise-positivity](https://www.goldbach.tech/api/v1/tasks/L-goldbach-binary-pointwise-positivity)|closed|seed_claims_closed；依赖包括 binary-chowla-moebius、binary-chowla-liouville 等，非已证逐点正性。|
|[L-goldbach-central-rough-chen-mass](https://www.goldbach.tech/api/v1/tasks/L-goldbach-central-rough-chen-mass)|open|无；[N/4,3N/4] 的素数 +（素数或最小因子>N^{1/6}的半素数），目标 0.99𝔖(N)N/L²。|
|[L-goldbach-li-liu-hypothesis-c](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-liu-hypothesis-c)|open|blue-spectral-dyadic-gram、blue-spectral-c-short-perron-cutoff，须同一个单位向量承受完整谱尾。|
|[L-goldbach-rough-fifth-two-positive-weights-semiprime-null](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-two-positive-weights-semiprime-null)|open|无；N^{1/5} 严格粗糙层 4F(1/4)−F(1/2)≥∣C∣/10 是额外下界。|
|[L-goldbach-rough-fifth-three-prime-first-band-20002](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-three-prime-first-band-20002)|proved|kc-omega-two-linear-sieve、mertens-tail-js32；仅最小素因子 (N^.2,N^.20002]，上界 0.0012𝔖(N)N/L²。|
|[L-goldbach-red-a-rough-fifth-three-factor-after-first-band](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-a-rough-fifth-three-factor-after-first-band)|open|上行；首带以后最小因子≤N^{1/4} 且双因子乘积在 (N^{5/12},N^{1/2}] 的特殊盒。|
|[L-sieve-parity-u4-beurling-capacity-obstruction](https://www.goldbach.tech/api/v1/tasks/L-sieve-parity-u4-beurling-capacity-obstruction)|open|无；置换合数并要求全部平方根内特征约束。|
|[L-sieve-parity-u4-pure-prime-cap-split](https://www.goldbach.tech/api/v1/tasks/L-sieve-parity-u4-pure-prime-cap-split)|proved|无；重权限于素数支撑。|
|[L-goldbach-wheel-local-parity-countermodel](https://www.goldbach.tech/api/v1/tasks/L-goldbach-wheel-local-parity-countermodel)|proved|grh-progression-error、farey-cube-sqrt-density-ratio、farey-initial-sieve-lower；取值 [0,2]、在素数上零、保任意 θ<1 短整除和对数小模余类内的裸 μ/λ 小和，不含同一幂次粗糙支撑 μU。|
|[L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction](https://www.goldbach.tech/api/v1/tasks/L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction)|proved|iwaniec-1980-well-factorable-goldbach-sieve-bounds；合数处 w≤0 即 Σw≤−Σwλ，未给所需符号下界。|

**归纳**：可复用的是局部预筛比较、逐点反射的展开框架和可证伪边界。未找到直接可用的、在每个充分大偶数上、保留幂次粗糙权和真实素数支撑的所需单侧输入；检索范围不足以宣称不存在此类结果。

# `NapIntegerParity` 独立 Lean 4.36.0 形式化包

2026-12-25 · 作者：`nap` · 工具链：`leanprover/lean4:v4.36.0`（Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）

本目录包含 **11 个独立模块**共 **422 条公开定理**（全量 `lake --wfail build` 与 `CheckAxioms.lean` 逐条复核通过）。**本形式化包不含对整数 $1+1$ 哥德巴赫猜想的证明**；外部已发表解析输入（如 BHKM 2020、Deshouillers–Iwaniec 1982、Maynard 2025、Lichtman 2023、Pascadi 2026 与 WZS 平滑转移）不在本包内公理化，仅核验各定理陈述中的有限计算和条件推论。

## 编译与复核前置条件

本归档包**不包含** `.lake` 缓存目录、软链接或联接点。请在具备 `leanprover/lean4:v4.36.0` 与匹配 Mathlib 缓存（`lake-manifest.json` 已锁定修订号）的环境下运行：

```sh
lake exe cache get
lake --wfail build NapIntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

> 提示：请勿执行 `lake update`，以保持与 `lake-manifest.json` 锁定的 Mathlib 修订号一致。

## 六标记陈氏计算的适用范围

本包保留原声明和证明。下列旧常数只用于定理中写明的算术比较。应用修正后的端点时，改用主包 [SV70Rounding](../IntegerParity/Sieve/SV70Rounding.lean) 的条件定理，详细参数见[主包说明](../README.md)。

- `chen_2H_ip5_certified_bridge` 要求 $2K\le6.7573404$，并用 $J=0.473468914617$。SV-70 的新上界分别为 6.75734042 和 0.473468914618。应用 `SV70.chen_2H_outward`，平衡盒上界取 0.811857。
- `chen_knockon_certified_bounds` 只比较历史值，$2K\le6.6999738$ 的来源仍须另证。主包 `SV70.historical_price_comparison` 明列此假设。
- `chen_8_13_*` 中的历史端点应与现行 SV-83 输入区分。现在取 $2K\le6.5653412$、$L\ge5.33903290$，可由 `SV70.eight_thirteenths_outward` 得 $D>2.2305479$。中央项的六位输入给出下界 1.020505，达到 1.020508 要用 `SV70.central_prices_outward` 的八位输入。
- `twin_chen_*` 的 SV-82 输入取 $2K\le6.4974841$、$L\ge5.49149505$，对应 `SV70.twin_outward`。旧 40 箱比较中的 1.024821 和 1.053420 只能作历史比值的分母，不能据此断言现行网格或连续核的最优值。

## 模块概览

| 模块文件 | 公开定理数 | 覆盖主题 |
| --- | ---: | --- |
| [`NapIntegerParity/ZZExhaustionAndParityLoc.lean`](NapIntegerParity/ZZExhaustionAndParityLoc.lean) | 45 | 半程除数奇偶局域、多边形面积、`thm:DI12` 单调性、五/四支覆盖与双/三素硬墙 |
| [`NapIntegerParity/U4BeurlingAndDeskObstructions.lean`](NapIntegerParity/U4BeurlingAndDeskObstructions.lean) | 18 | `U4BeurlingCapacityObstruction` 10 行归约、`B22` `U=5` 四环见证、研究台奇偶锁与乘积平方奇偶锁 |
| [`NapIntegerParity/SV68GL2AndAngularBounds.lean`](NapIntegerParity/SV68GL2AndAngularBounds.lean) | 28 | 偶-`Ω` 半程和归零、`SV-66/67/68` 与 `IP-25` 奇偶锁、悬崖权反例、角向 LP 上界与 `GL_2` 不确定性指数 |
| [`NapIntegerParity/NonHarmonicObstructionsAndChenMilestone.lean`](NapIntegerParity/NonHarmonicObstructionsAndChenMilestone.lean) | 26 | 内素数伸缩相消、Gowers `U^2/U^3/U^4` 盲性、`p`-进进位矩阵、WZS Lemma 5.1、六标记望远镜及给定有理输入时的 `2 H_N` 与 `b_cert` 阈值 |
| [`NapIntegerParity/Sprint2Sp33AndSieveBounds.lean`](NapIntegerParity/Sprint2Sp33AndSieveBounds.lean) | 54 | `SP-33` 零 Kim–Sarnak 全对角 `3/7` 与面积 `179/13440`、中央六次根四标记切换筛变分、Maynard–Tao 截断与 `B22` 封堵 |
| [`NapIntegerParity/Sprint2RigidityAndObstructions.lean`](NapIntegerParity/Sprint2RigidityAndObstructions.lean) | 36 | 乘性 Sidon `W2.1` 零 GRH 排合、素性三难、Beurling `L^2` 边界、主攻线四零边界与 22 项 A 层奇偶壁垒 |
| [`NapIntegerParity/Sprint3FrontierAndSharpWalls.lean`](NapIntegerParity/Sprint3FrontierAndSharpWalls.lean) | 35 | `SP-33` `37/49280` 组合紧性与 `GL_3/GL_4` Voronoi 壁垒、后 GRH 零点 Nyquist `Δ=1/4` 墙与全阶重标度同构 |
| [`NapIntegerParity/Sprint3DistributionAndRegime2.lean`](NapIntegerParity/Sprint3DistributionAndRegime2.lean) | 44 | 任意移位 `8527/14080` 与光滑盒 `5/8` 饱和定理、`B22` 光滑二区 `C1–C4` 天花板、CFZ 二交换套叠与 `A_quarter` 零缺口 |
| [`NapIntegerParity/Sprint3QuadrilinearAndBuchstabSelberg.lean`](NapIntegerParity/Sprint3QuadrilinearAndBuchstabSelberg.lean) | 40 | `B22` 光滑二区初等 `1/12` 固定 `$h$` 与 `1/6` `C1` 饱和、`C5` 穷举、单点穿孔盲性迹律与变号 Buchstab–Selberg 破 `4/3` |
| [`NapIntegerParity/Sprint3BHKMAndGRHSqueeze.lean`](NapIntegerParity/Sprint3BHKMAndGRHSqueeze.lean) | 45 | 纯 Selberg 零 KS 零 Watt `8/13` 突破、六标记陈氏的历史有理输入与对数阈值、`8/5` 与 `4/(4-3θ)` 双向夹逼及无条件 Volterra |
| [`NapIntegerParity/Sprint3MultiBetaSP33AndMaster14Adv.lean`](NapIntegerParity/Sprint3MultiBetaSP33AndMaster14Adv.lean) | 51 | 偶整数多 `β` 五项 Hölder `18595/29984` & `19301/31111`、Tier 4 的 `5/8` 指数条件（`\|a\|≤x^{8/21}`）、孪生陈氏 `5/8` 有理比较、`SP-33` 零 KS `431/31668`、普适非模型删点下界与内核 `decide` 14 敌手极小杀灭集 |
| **合计（`CheckAxioms.lean` 全量审计）** | **422** | 仅使用标准基础公理，条件命题保留各自前提 |

## 全部 422 条公开定理清单

### 模块 1：`ZZExhaustionAndParityLoc.lean`（45 条）

半程除数奇偶局域、多边形面积、`thm:DI12` 单调性、五/四支覆盖与双/三素硬墙。

1. `NapIntegerParity.moebius_sq_real`
2. `NapIntegerParity.advWeight_nonneg`
3. `NapIntegerParity.advWeight_moebius_prime_prime`
4. `NapIntegerParity.zz_adv_eq_zz_sub_uu`
5. `NapIntegerParity.uu_adv_eq_uu_sub_zz`
6. `NapIntegerParity.pu_adv_eq_two_pu_sub_pp`
7. `NapIntegerParity.pp_adv_eq_zero`
8. `NapIntegerParity.global_parity_budget_moebius`
9. `NapIntegerParity.localG_nonneg`
10. `NapIntegerParity.localG_two_exact_dvd`
11. `NapIntegerParity.localG_two_four_dvd`
12. `NapIntegerParity.localL00_div_sq_not_dvd`
13. `NapIntegerParity.localL00_div_sq_exact_dvd`
14. `NapIntegerParity.localL00_div_sq_sq_dvd`
15. `NapIntegerParity.localL00_div_sq_dvd`
16. `NapIntegerParity.omega_full_half_iff_omega_cov_half`
17. `NapIntegerParity.omega_full_iff_omega_cov`
18. `NapIntegerParity.omega_wing_iff_sym`
19. `NapIntegerParity.omega_old_subset_omega_full`
20. `NapIntegerParity.omega_old_ssubset_omega_full`
21. `NapIntegerParity.omega_full_diag_iff`
22. `NapIntegerParity.omega_wing_half_gt_third`
23. `NapIntegerParity.area_old`
24. `NapIntegerParity.area_wing`
25. `NapIntegerParity.area_sym`
26. `NapIntegerParity.area_elem`
27. `NapIntegerParity.area_full`
28. `NapIntegerParity.mem_old_half_closure_iff`
29. `NapIntegerParity.elem_half_triangulation_iff`
30. `NapIntegerParity.full_half_triangulation_iff`
31. `NapIntegerParity.elem_and_full_tri_areas`
32. `NapIntegerParity.di12_margin_mono`
33. `NapIntegerParity.di12_top_corner_formula`
34. `NapIntegerParity.di12_holds_on_omega_sym_half`
35. `NapIntegerParity.di12_vertex_margins`
36. `NapIntegerParity.di12_exact_wall`
37. `NapIntegerParity.wing_exponent_inequalities`
38. `NapIntegerParity.sym_exponent_inequalities`
39. `NapIntegerParity.coprime_of_rough_smooth_sep`
40. `NapIntegerParity.wing_five_branch_coverage`
41. `NapIntegerParity.sym_four_branch_coverage`
42. `NapIntegerParity.brick_wall_three_prime`
43. `NapIntegerParity.brick_wall_two_prime`
44. `NapIntegerParity.brick_wall_three_prime_concrete`
45. `NapIntegerParity.brick_wall_two_prime_concrete`

### 模块 2：`U4BeurlingAndDeskObstructions.lean`（18 条）

`U4BeurlingCapacityObstruction` 10 行归约、`B22` `U=5` 四环见证、研究台奇偶锁与乘积平方奇偶锁。

46. `NapIntegerParity.fullGoldbachPairs_card_le_add_tail`
47. `NapIntegerParity.goldbach_hitting_selberg_lower`
48. `NapIntegerParity.card_smallPrimePart_add_roughPart`
49. `NapIntegerParity.small_prime_part_card_bound`
50. `NapIntegerParity.a2_mem_semiprime_of_gt_cbrt`
51. `NapIntegerParity.selberg_char_orthogonality_transfer`
52. `NapIntegerParity.u4_beurling_master_obstruction`
53. `NapIntegerParity.u4_beurling_contradiction_of_rich_goldbach`
54. `NapIntegerParity.b22_p1_prime`
55. `NapIntegerParity.b22_p2_prime`
56. `NapIntegerParity.b22_q1_prime`
57. `NapIntegerParity.b22_q2_prime`
58. `NapIntegerParity.cU5_eq_moebius_sum`
59. `NapIntegerParity.b22_u5_four_cycle_witness`
60. `NapIntegerParity.dyadic_cell_reflected_identity`
61. `NapIntegerParity.dyadic_cell_reflected_identity_multi`
62. `NapIntegerParity.two_positive_weights_omega_layer_identity`
63. `NapIntegerParity.product_square_parity_lock`

### 模块 3：`SV68GL2AndAngularBounds.lean`（28 条）

偶-`Ω` 半程和归零、`SV-66/67/68` 与 `IP-25` 奇偶锁、悬崖权反例、角向 LP 上界与 `GL_2` 不确定性指数。

64. `NapIntegerParity.moebius_half_sum_mul_one_add`
65. `NapIntegerParity.moebius_half_sum_eq_zero_of_squarefree_even_omega`
66. `NapIntegerParity.moebius_half_sum_prime`
67. `NapIntegerParity.moebius_half_sum_210`
68. `NapIntegerParity.sv68_cc_wminus_raw`
69. `NapIntegerParity.sv68_cc_wminus`
70. `NapIntegerParity.sv68_cc_wplus`
71. `NapIntegerParity.sv68_pc_wminus_and_wplus`
72. `NapIntegerParity.sv68_jj_wminus_split`
73. `NapIntegerParity.sv68_d_nonneg_floor`
74. `NapIntegerParity.sv68_d_nonneg_floor_of_abs`
75. `NapIntegerParity.sv68_jj_wminus_lock`
76. `NapIntegerParity.sv68_ff_wminus_lock`
77. `NapIntegerParity.ip25_coeff_sum_ge_two`
78. `NapIntegerParity.ip25_cov_sq_le_var_mul_var`
79. `NapIntegerParity.ip25_numeric_floor_sv65_and_sv66`
80. `NapIntegerParity.cliff_plateau_omega5_fails`
81. `NapIntegerParity.lp_u_cancellation_peak`
82. `NapIntegerParity.lp_u_cancellation_tight`
83. `NapIntegerParity.lp_u_cancellation_instances`
84. `NapIntegerParity.rs_ceiling_blocks_target_k1`
85. `NapIntegerParity.wzs_v_eq_two_branch`
86. `NapIntegerParity.wzs_v_max_eq`
87. `NapIntegerParity.p2_pk_parity_signatures`
88. `NapIntegerParity.bal_fallback_threshold`
89. `NapIntegerParity.gl2_vs_gl1_voronoi_penalty`
90. `NapIntegerParity.gl2_blomer_harcos_wall`
91. `NapIntegerParity.gl2_uncertainty_min_half`

### 模块 4：`NonHarmonicObstructionsAndChenMilestone.lean`（26 条）

内素数伸缩相消、Gowers `U^2/U^3/U^4` 盲性、`p`-进进位矩阵、WZS Lemma 5.1、六标记望远镜及给定有理输入时的 `2 H_N` 与 `b_cert` 阈值。

92. `NapIntegerParity.moebius_inner_dilation_pair_zero`
93. `NapIntegerParity.inner_dilation_unweighted_collapse`
94. `NapIntegerParity.inner_dilation_log_weighted_collapse`
95. `NapIntegerParity.w_minus_dilation_invariant`
96. `NapIntegerParity.centered_invariant_const_shift`
97. `NapIntegerParity.u2Sum_eq_multDeriv`
98. `NapIntegerParity.u2Sum_eq_addEnergy4`
99. `NapIntegerParity.gowers_u2_u3_u4_invariant_const_shift`
100. `NapIntegerParity.gowers_u2_u3_u4_neg_invariant`
101. `NapIntegerParity.quad_phase_shift_identity`
102. `NapIntegerParity.carryMat_col_stochastic`
103. `NapIntegerParity.carryMat_nonneg`
104. `NapIntegerParity.carryMat_det`
105. `NapIntegerParity.carryMat_eigenvector`
106. `NapIntegerParity.carryMat_list_decay`
107. `NapIntegerParity.carryMat_pow_decay`
108. `NapIntegerParity.carryMat_eq_digit_transition`
109. `NapIntegerParity.binary_const_carry_vs_gf2_xor`
110. `NapIntegerParity.wzs_lemma_5_1_pointwise`
111. `NapIntegerParity.wzs_lemma_5_1_sharp`
112. `NapIntegerParity.wzs_lemma_5_1_of_primeFactors`
113. `NapIntegerParity.buchstab_six_mark_telescoping_algebra`
114. `NapIntegerParity.log_inv_b_cert_lt`
115. `NapIntegerParity.chen_milestone_rational_bridge`
116. `NapIntegerParity.log_inv_b_ip5_lt`
117. `NapIntegerParity.chen_2H_ip5_certified_bridge`

### 模块 5：`Sprint2Sp33AndSieveBounds.lean`（54 条）

`SP-33` 零 Kim–Sarnak 全对角 `3/7` 与面积 `179/13440`、中央六次根四标记切换筛变分、Maynard–Tao 截断与 `B22` 封堵。

118. `NapIntegerParity.super_universal_reciprocity_j1_eq`
119. `NapIntegerParity.super_universal_reciprocity_mod_q1q2`
120. `NapIntegerParity.super_universal_reciprocity_j2_eq`
121. `NapIntegerParity.super_universal_reciprocity_mod_q1q2'`
122. `NapIntegerParity.super_universal_reciprocity_rat_mod_one`
123. `NapIntegerParity.exp_hdi4_uv_cancellation`
124. `NapIntegerParity.exp_hdi4_nonneg_of_ge_quarter`
125. `NapIntegerParity.exp_hyb_a2b4_branches`
126. `NapIntegerParity.oldform_L0_invariance_and_decay`
127. `NapIntegerParity.sp33_diagonal_record_hierarchy`
128. `NapIntegerParity.sp33_area_record_hierarchy`
129. `NapIntegerParity.area_ip7_hdi`
130. `NapIntegerParity.area_pure_hdi4`
131. `NapIntegerParity.area_full_uncond`
132. `NapIntegerParity.area_ram_ceil`
133. `NapIntegerParity.verts_ip7_hdi_boundaries`
134. `NapIntegerParity.verts_pure_hdi4_and_ram_boundaries`
135. `NapIntegerParity.verts_full_uncond_boundaries`
136. `NapIntegerParity.omega_sym_subset_hdi_c`
137. `NapIntegerParity.omega_two_prime_ceil_satisfies_ram_comp`
138. `NapIntegerParity.comp_greedy_two_prime_gap`
139. `NapIntegerParity.comp_greedy_three_plus_prime_gap`
140. `NapIntegerParity.comp_greedy_general_rough_gap`
141. `NapIntegerParity.comp_greedy_prefix_overflow_gt_L1`
142. `NapIntegerParity.comp_greedy_trichotomy_coverage`
143. `NapIntegerParity.comp_greedy_double_wall_at_three_sevenths`
144. `NapIntegerParity.sv69_subsumption_exact`
145. `NapIntegerParity.b22_complementary_arc_deficits`
146. `NapIntegerParity.b22_complementary_arc_deficit_pos`
147. `NapIntegerParity.b22_explicit_pair_negative_exponents`
148. `NapIntegerParity.fS3_factorization_and_values`
149. `NapIntegerParity.s3_single_prime_chebotarev_moments`
150. `NapIntegerParity.s3_chebotarev_layer_expectation`
151. `NapIntegerParity.s3_chebotarev_expectation_values`
152. `NapIntegerParity.s3_mod3_collapse_iff`
153. `NapIntegerParity.exp_hdi4_afe_uv_cancellation`
154. `NapIntegerParity.hdi4_afe_oldform_dominance_and_g_decay`
155. `NapIntegerParity.selberg1965_afe_margins`
156. `NapIntegerParity.area_hdi4_afe`
157. `NapIntegerParity.verts_hdi4_afe_boundaries`
158. `NapIntegerParity.omega_full_subset_hdi4_afe`
159. `NapIntegerParity.hdi4_afe_record_supremacy_chain`
160. `NapIntegerParity.bilateral_hdi4_afe_ybes_and_deficit`
161. `NapIntegerParity.bilateral_2p_deficits_at_three_sevenths`
162. `NapIntegerParity.wing_vaughan_type2_embedding_and_tau4_wall`
163. `NapIntegerParity.beurling_thm13_power_saving_exponent`
164. `NapIntegerParity.beurling_semiprime_shadow_m2_card`
165. `NapIntegerParity.maynard_tao_reflected_parity_ceiling`
166. `NapIntegerParity.sv66_seven_prime_sign_flip`
167. `NapIntegerParity.b22_mellin_repaired_exponents`
168. `NapIntegerParity.b22_supersession_ratios_and_gpy_energy`
169. `NapIntegerParity.ip23_g6_exact_integral_and_c6`
170. `NapIntegerParity.sv68_step1_ratio_ceiling`
171. `NapIntegerParity.ip19_semiprime_gap_and_three_prime_zero`

### 模块 6：`Sprint2RigidityAndObstructions.lean`（36 条）

乘性 Sidon `W2.1` 零 GRH 排合、素性三难、Beurling `L^2` 边界、主攻线四零边界与 22 项 A 层奇偶壁垒。

172. `NapIntegerParity.ip25_plus_quadratic_collapse_general`
173. `NapIntegerParity.ip25_plus_quadratic_to_linear_boolean`
174. `NapIntegerParity.ip25_plus_vector_collapse_boolean`
175. `NapIntegerParity.ip25_plus_zero_goldbach_lock`
176. `NapIntegerParity.ip25_plus_pigeonhole_domination`
177. `NapIntegerParity.ip25_plus_pigeonhole_domination_strict`
178. `NapIntegerParity.ip25_plus_weighted_fiber_zero_lock`
179. `NapIntegerParity.rigidity_threshold_unified`
180. `NapIntegerParity.rigidity_threshold_alpha_one`
181. `NapIntegerParity.rigidity_threshold_ip28_rational_values`
182. `NapIntegerParity.rigidity_boolean_threshold_iff`
183. `NapIntegerParity.rigidity_boolean_forbids_zero_goldbach`
184. `NapIntegerParity.rigidity_boolean_grh_half_iff`
185. `NapIntegerParity.circularity_metatheorem_c4`
186. `NapIntegerParity.bipartite_c4_nondegenerate`
187. `NapIntegerParity.quad_prod_intersection_prime_iff`
188. `NapIntegerParity.quad_prod_intersection_implies_goldbach`
189. `NapIntegerParity.goldbachCount_le_add_two_sdiff`
190. `NapIntegerParity.goldbachCount_abs_sub_le_two_symmDiff`
191. `NapIntegerParity.offDiagMultEnergy_mono`
192. `NapIntegerParity.offDiagMultEnergy_primes_eq_zero`
193. `NapIntegerParity.adelSet_properties`
194. `NapIntegerParity.dual_torus_exponent_minus`
195. `NapIntegerParity.dual_torus_exponent_plus`
196. `NapIntegerParity.coprime_totient_eq_mul_pred_iff`
197. `NapIntegerParity.coprime_totient_le_mul_pred`
198. `NapIntegerParity.sv59_w_evil_sub_w_minus_eq_sq`
199. `NapIntegerParity.sv59_w_minus_le_w_evil`
200. `NapIntegerParity.sv59_parity_sum_and_gap`
201. `NapIntegerParity.sv59_universal_ratio_le_one`
202. `NapIntegerParity.asym_pminus_dominance_numerator`
203. `NapIntegerParity.asym_pminus_strictly_beats_2d_selberg`
204. `NapIntegerParity.asym_pminus_lichtman_plateau`
205. `NapIntegerParity.sv62_limit_realizations`
206. `NapIntegerParity.sv62_finite_sum_parity_realization`
207. `NapIntegerParity.sv62_finite_sum_wminus_and_wplus`

### 模块 7：`Sprint3FrontierAndSharpWalls.lean`（35 条）

`SP-33` `37/49280` 组合紧性与 `GL_3/GL_4` Voronoi 壁垒、后 GRH 零点 Nyquist `Δ=1/4` 墙与全阶重标度同构。

208. `NapIntegerParity.hdi4_afe_dual_window_threshold`
209. `NapIntegerParity.hdi4_afe_dual_upper_triangle_in_record`
210. `NapIntegerParity.sliver_delta_upper_bounds_and_dual_miss`
211. `NapIntegerParity.sliver_area_and_vertices_exact`
212. `NapIntegerParity.cond_L5_L6_polygons_and_sliver_fractions`
213. `NapIntegerParity.subconvexity_and_moment_thresholds_on_sliver`
214. `NapIntegerParity.sliver_vaughan_and_gl3_w4_collision`
215. `NapIntegerParity.gl3_voronoi_fkm15_and_balanced_tau3_ceilings`
216. `NapIntegerParity.gl3_voronoi_fixed_shift_tau3_deficits_at_three_sevenths`
217. `NapIntegerParity.shifted_tau3_star_tau3_dfi_delta_wall`
218. `NapIntegerParity.wing_tau4_k0_k1_deficits`
219. `NapIntegerParity.wing_tau4_k2_kms_2r_moment_wall`
220. `NapIntegerParity.wing_tau4_k3_k4_gl3_gl4_voronoi_deficits`
221. `NapIntegerParity.kms_sum_product_zero_collision_multiplicity`
222. `NapIntegerParity.hermitian_modN_parseval_odd_excess`
223. `NapIntegerParity.finset_signed_energy_even_odd_split`
224. `NapIntegerParity.hermitian_conspiracy_fraction_and_hadamard_split`
225. `NapIntegerParity.gue_form_factor_vanishing_ge_one`
226. `NapIntegerParity.nyquist_quarter_alternating_sum_split`
227. `NapIntegerParity.nyquist_quarter_point_minorant_collapse`
228. `NapIntegerParity.nyquist_quarter_nonneg_kernel_half_leakage`
229. `NapIntegerParity.nyquist_quarter_abstract_even_odd_collapse_and_leakage`
230. `NapIntegerParity.relative_l2_perturbation_and_conspiracy_identities`
231. `NapIntegerParity.circle_six_term_cancellation_budget`
232. `NapIntegerParity.adel_fourier_pythagorean_orthogonality`
233. `NapIntegerParity.neg_tilt_prime_fourier_identity`
234. `NapIntegerParity.shifted_composite_mem_adel_iff`
235. `NapIntegerParity.shifted_composite_bilinear_zero_error`
236. `NapIntegerParity.neg_tilt_upper_shifted_composite_scaling`
237. `NapIntegerParity.adel_mirror_character_pigeonhole_lower_bound`
238. `NapIntegerParity.selberg_holder_upper_half_phase_transition`
239. `NapIntegerParity.selberg_holder_linfty_lower_bound`
240. `NapIntegerParity.boolean_subprime_density_cliff`
241. `NapIntegerParity.reflection_graph_edge_noise_and_dirichlet_tautology`
242. `NapIntegerParity.minimal_hdperp_anticoherence_threshold`

### 模块 8：`Sprint3DistributionAndRegime2.lean`（44 条）

任意移位 `8527/14080` 与光滑盒 `5/8` 饱和定理、`B22` 光滑二区 `C1–C4` 天花板、CFZ 二交换套叠与 `A_quarter` 零缺口。

243. `NapIntegerParity.peak_new_eq`
244. `NapIntegerParity.mu_new_eq`
245. `NapIntegerParity.v_new_crossover_and_anchors`
246. `NapIntegerParity.v_new_and_w_new_slope_identities`
247. `NapIntegerParity.u_new_branch_dominance_and_admissibility`
248. `NapIntegerParity.lichtman_c2_lt_c1`
249. `NapIntegerParity.engine_saturation_five_eighths`
250. `NapIntegerParity.fixed_level_zero_watt_peaks`
251. `NapIntegerParity.sparse_voronoi_naive_refutation_and_oldform_break`
252. `NapIntegerParity.repaired_voronoi_fourth_moment_threshold`
253. `NapIntegerParity.ils_gram_schmidt_and_level_rp_weight_identities`
254. `NapIntegerParity.hecke_squaring_l2_cauchy_schwarz`
255. `NapIntegerParity.chen_knockon_certified_bounds`
256. `NapIntegerParity.b22_qvdc_beats_bc18_and_dfi97_corners`
257. `NapIntegerParity.b22_qvdc_closed_triangle_dominance`
258. `NapIntegerParity.b22_crt_and_reciprocity_mod_one`
259. `NapIntegerParity.b22_ceiling_c1_single_sided`
260. `NapIntegerParity.b22_ceiling_c2_one_step_holder`
261. `NapIntegerParity.b22_ceiling_c2_iterated_cs_dual_lp`
262. `NapIntegerParity.b22_ceiling_c3_bipartite_schatten_trilinear`
263. `NapIntegerParity.b22_ceiling_c4_four_tensor_window`
264. `NapIntegerParity.b22_two_step_qvdc_saturation`
265. `NapIntegerParity.b22_regime1_vs_regime2_parity_contrast`
266. `NapIntegerParity.b22_divisor_collapse_q0_one_identity`
267. `NapIntegerParity.cfz_local_euler_factor_identity`
268. `NapIntegerParity.cfz_swap_euler_algebra`
269. `NapIntegerParity.cfz_swap_local_factor_p2`
270. `NapIntegerParity.cfz_prime_power_b0_plus_b1`
271. `NapIntegerParity.cfz_prime_power_higher_term`
272. `NapIntegerParity.cfz_prime_power_telescoping_odd_p`
273. `NapIntegerParity.cfz_prime_power_telescoping_p2`
274. `NapIntegerParity.cfz_residue_local_factors_at_zero`
275. `NapIntegerParity.cfz_parity_impostor_collapse_and_wminus_kill`
276. `NapIntegerParity.hdperp_rescaling_isomorphism`
277. `NapIntegerParity.hdperp_selberg_lower_bounds`
278. `NapIntegerParity.hdperp_selberg_finite_sum_two_sided_bound`
279. `NapIntegerParity.hdperp_zero_gap_at_full_eh`
280. `NapIntegerParity.hdperp_shared_critical_buchstab_switch`
281. `NapIntegerParity.hdperp_rough_witness_rescaling_exact`
282. `NapIntegerParity.hdperp_a_quarter_probability_bounds`
283. `NapIntegerParity.hdperp_a_u_sel_deterministic_witness`
284. `NapIntegerParity.hdperp_signed_le_nonnegative_dual`
285. `NapIntegerParity.hdperp_dual_ratio_strict_separation`
286. `NapIntegerParity.hdperp_bounded_density_affine_bijection`

### 模块 9：`Sprint3QuadrilinearAndBuchstabSelberg.lean`（40 条）

`B22` 光滑二区初等 `1/12` 固定 `$h$` 与 `1/6` `C1` 饱和、`C5` 穷举、单点穿孔盲性迹律与变号 Buchstab–Selberg 破 `4/3`。

287. `NapIntegerParity.b22_hyperbola_reciprocal_energy_identity`
288. `NapIntegerParity.b22_fixed_h_record_closed_triangle`
289. `NapIntegerParity.b22_fixed_h_record_corners_and_minkowski`
290. `NapIntegerParity.b22_hsum_record_saturates_c1_triangle`
291. `NapIntegerParity.b22_hsum_and_j4_gcd_decay_algebra`
292. `NapIntegerParity.b22_general_qvdc_p_adic_exponents`
293. `NapIntegerParity.b22_q1_outer_cs_diagonal_wall`
294. `NapIntegerParity.b22_q1_double_kloosterman_ceilings`
295. `NapIntegerParity.b22_q2_determinant_tn_and_bh_deficits`
296. `NapIntegerParity.b22_q2_x14_spectral_dispersion_deficits`
297. `NapIntegerParity.b22_ceiling_c5a_five_var_fractional`
298. `NapIntegerParity.b22_ceiling_c5a_five_var_integer_subsets`
299. `NapIntegerParity.b22_ceiling_c5b_smooth_h_bernoulli_window`
300. `NapIntegerParity.b22_sparse_physical_matrix_and_master_hierarchy`
301. `NapIntegerParity.involution_pythagorean_mirror_decomposition`
302. `NapIntegerParity.orthogonal_projection_mirror_split`
303. `NapIntegerParity.delta_p_reflection_mirror_decomposition`
304. `NapIntegerParity.odd_n_parity_closure_cancellation`
305. `NapIntegerParity.hurwitz_kronecker_gamma02_divisor_split`
306. `NapIntegerParity.hurwitz_kronecker_gamma02_exact_values`
307. `NapIntegerParity.zero_diagonal_trace_puncture_identity`
308. `NapIntegerParity.multi_pair_rademacher_trace_law`
309. `NapIntegerParity.puncture_blindness_cauchy_schwarz_cliff`
310. `NapIntegerParity.gl2_sato_tate_catalan_and_divisor_lock`
311. `NapIntegerParity.adel_bulk_thinning_swamping_and_overshoot`
312. `NapIntegerParity.minor_arc_lp_interpolation_and_exponents`
313. `NapIntegerParity.selberg_peano_finite_difference_and_filter_eq`
314. `NapIntegerParity.selberg_p3_positive_measure_zero_locus`
315. `NapIntegerParity.selberg_universal_additive_decomposition`
316. `NapIntegerParity.selberg_b0_vanishing_r0_and_r2`
317. `NapIntegerParity.selberg_r1_exact_classification`
318. `NapIntegerParity.billingsley_sieve_ratio_identities`
319. `NapIntegerParity.first_order_selberg_breaking_criteria`
320. `NapIntegerParity.first_order_theta_thresholds_and_small_theta_wall`
321. `NapIntegerParity.zero_bonferroni_min_inequality`
322. `NapIntegerParity.certified_grh_selberg_breaking_bounds`
323. `NapIntegerParity.exact_transfer_bound_two_sided`
324. `NapIntegerParity.multiplicative_liouville_sieve_kernel_locks`
325. `NapIntegerParity.degree_one_linear_sieve_odd_parity_vanishing`
326. `NapIntegerParity.degree_one_linear_sieve_p4_nonpos`

### 模块 10：`Sprint3BHKMAndGRHSqueeze.lean`（45 条）

纯 Selberg 零 KS 零 Watt `8/13` 突破、六标记陈氏的历史有理输入与对数阈值、`8/5` 与 `4/(4-3θ)` 双向夹逼及无条件 Volterra。

327. `NapIntegerParity.bhkm_eight_thirteenths_progression_ladder`
328. `NapIntegerParity.bhkm_critical_face_linear_system_and_eight_thirteenths`
329. `NapIntegerParity.bhkm_pure_selberg_exceptional_cancellation`
330. `NapIntegerParity.bhkm_alpha_uniformity_and_midshift_391_632`
331. `NapIntegerParity.bhkm_di82_thm6_pure_selberg_admissibility`
332. `NapIntegerParity.bhkm_m_decay_and_sixfold_hecke_cs_weight`
333. `NapIntegerParity.bhkm_gelbart_jacquet_g10_oldform_cancellation`
334. `NapIntegerParity.bhkm_squarefree_oldform_bijection_and_inverse_hecke`
335. `NapIntegerParity.bhkm_hard_k_and_ps_pure_selberg_bounds`
336. `NapIntegerParity.bhkm_v_new2_main_concavity_and_dominance`
337. `NapIntegerParity.bhkm_v_new2_rev_extension_and_refutation`
338. `NapIntegerParity.bhkm_u_new2_admissibility_and_lichtman_criterion`
339. `NapIntegerParity.bhkm_w_new2_dominates_w_lich`
340. `NapIntegerParity.bhkm_sixth_moment_ceiling_one_twentyfourth`
341. `NapIntegerParity.bhkm_hol_eis_strict_margins`
342. `NapIntegerParity.bhkm_slope_seven_twelfths_antiderivative_kink`
343. `NapIntegerParity.bhkm_level1b_two_thirty_three_over_384_system`
344. `NapIntegerParity.bhkm_repaired_lemma11_pure_selberg_boundary`
345. `NapIntegerParity.chen_8_13_twoK_shatters_flat_three_fifths`
346. `NapIntegerParity.chen_8_13_d12_exceeds_two_point_two_three`
347. `NapIntegerParity.chen_8_13_unbalanced_b_cert_log_bridge`
348. `NapIntegerParity.chen_8_13_central_smashes_one_U`
349. `NapIntegerParity.chen_8_13_rho_one_fifth_and_beta_quarter_admissibility`
350. `NapIntegerParity.chen_balanced_flat_five_eighths_obstruction`
351. `NapIntegerParity.chen_8_13_balanced_semiprime_upper_bound`
352. `NapIntegerParity.pure_smooth_eta_interpolation_kink`
353. `NapIntegerParity.chen_five_eighths_engine_saturation_identities`
354. `NapIntegerParity.chen_central_convex_kkt_barriers_vs_eight_thirteenths`
355. `NapIntegerParity.grh_half_h_tri_bounds_and_orthogonality`
356. `NapIntegerParity.grh_half_v_star_and_v_lin_global_all_k_bounds`
357. `NapIntegerParity.grh_half_five_line_eight_fifths_theorem`
358. `NapIntegerParity.grh_half_power_saving_truncation_and_two_thirds_threshold`
359. `NapIntegerParity.grh_half_truncated_adversary_all_k_bounds`
360. `NapIntegerParity.grh_half_h_square_orthogonality_identities`
361. `NapIntegerParity.grh_half_poly4_h2_profile_and_k36_bounds`
362. `NapIntegerParity.grh_half_poly4_stratum_bounds_and_squeeze`
363. `NapIntegerParity.grh_two_prime_z0_annihilation_r0`
364. `NapIntegerParity.grh_two_prime_z0_annihilation_r1`
365. `NapIntegerParity.grh_two_prime_z0_annihilation_r2`
366. `NapIntegerParity.grh_two_prime_zero_tail_ratio_exceeds_seven`
367. `NapIntegerParity.grh_combined_1p2p_certified_and_small_theta_breaks`
368. `NapIntegerParity.liouville_rough_hybrid_theorem`
369. `NapIntegerParity.liouville_rough_v_theta_all_k_bounds`
370. `NapIntegerParity.grh_pure_omega_l6_exact_primal_and_decay`
371. `NapIntegerParity.grh_phase_diagram_four_regime_transitions`

### 模块 11：`Sprint3MultiBetaSP33AndMaster14Adv.lean`（51 条）

偶整数多 `β` 五项 Hölder `18595/29984` & `19301/31111`、Tier 4 的 `5/8` 指数条件（`\|a\|≤x^{8/21}`）、孪生陈氏 `5/8` 有理比较、`SP-33` 零 KS `431/31668`、普适非模型删点下界与内核 `decide` 14 敌手极小杀灭集。

372. `NapIntegerParity.multibeta_five_term_holder_unity_and_weights`
373. `NapIntegerParity.multibeta_m_decay_repair_and_counterexample`
374. `NapIntegerParity.multibeta_non_even_L10_interpolation_loss`
375. `NapIntegerParity.multibeta_alpha_cancellation_and_non_oscillatory`
376. `NapIntegerParity.multibeta_exact_crossing_roots_and_tier_peaks`
377. `NapIntegerParity.multibeta_strict_rational_hierarchy_and_gap_closures`
378. `NapIntegerParity.multibeta_tier4_upgraded_eight_twentyfirsts_and_e_dominance`
379. `NapIntegerParity.multibeta_fixed_a_v_pasc_and_v_bhkm_ks_dominance`
380. `NapIntegerParity.multibeta_slope_three_halves_antiderivative_crossover`
381. `NapIntegerParity.twin_chen_bfi_four_sevenths_guards_and_beta_star`
382. `NapIntegerParity.twin_chen_twoK_beats_flat_eight_thirteenths`
383. `NapIntegerParity.twin_chen_d12_exceeds_two_point_four_one_five`
384. `NapIntegerParity.twin_chen_unbalanced_b_cert_log_bridge`
385. `NapIntegerParity.twin_chen_central_sixth_root_and_kkt_capture`
386. `NapIntegerParity.multibeta_pure_selberg_tier1_lock_at_alpha_zero`
387. `NapIntegerParity.multibeta_hecke_eigenbasis_product_identity_coprime`
388. `NapIntegerParity.sp33_bhkm6_holder_and_rho_division_free_split`
389. `NapIntegerParity.sp33_bhkm6_linear_form_and_window_threshold`
390. `NapIntegerParity.sp33_bhkm6_dual_window_subsumption`
391. `NapIntegerParity.sp33_bhkm6_pure_selberg_test_function_positivity`
392. `NapIntegerParity.sp33_bhkm6_repaired_oldform_volume_and_ell2_cancellation`
393. `NapIntegerParity.sp33_bhkm6_repaired_small_V_pinch_decay`
394. `NapIntegerParity.sp33_bhkm6_repaired_noncoprime_super_universal_reciprocity`
395. `NapIntegerParity.sp33_bhkm6_polygon_5b_and_comp_greedy_exact`
396. `NapIntegerParity.sp33_bhkm6_union_area_431_31668_and_sliver_40_87087`
397. `NapIntegerParity.sp33_bhkm6_new_sliver_defining_boundaries_and_bounds`
398. `NapIntegerParity.sp33_bhkm6_unconditional_region_subsumes_hdi4_afe`
399. `NapIntegerParity.sp33_bhkm6_unconditional_record_supremacy_chain`
400. `NapIntegerParity.dihedral_noncommuting_mod_involutions`
401. `NapIntegerParity.shifted_modulus_zero_wraparound_plus_and_minus`
402. `NapIntegerParity.odd_n_shifted_modulus_prime_collapse`
403. `NapIntegerParity.principal_shift_mirror_character_identity`
404. `NapIntegerParity.odd_n_plus_one_polynomial_and_energy_identity`
405. `NapIntegerParity.hankel_rank1_antidiagonal_perturbation_ratio`
406. `NapIntegerParity.real_quadratic_local_euler_constants_and_odd_n_reversal`
407. `NapIntegerParity.titchmarsh_local_2adic_threefold_odd_n_reversal`
408. `NapIntegerParity.titchmarsh_f_flip_zero_error_identity`
409. `NapIntegerParity.cubic_twin_goldbach_odd_n_vanishing_and_trivariate_parity`
410. `NapIntegerParity.quadratic_weyl_mirror_and_same_sign_mirror_identity`
411. `NapIntegerParity.universal_non_ansatz_prime_subset_lower_bound`
412. `NapIntegerParity.universal_non_ansatz_two_prime_buchstab_selberg_sharpening`
413. `NapIntegerParity.universal_composite_swapping_immunity_algebra`
414. `NapIntegerParity.master14_truth_matrix_definitions_and_row_survival_counts`
415. `NapIntegerParity.master14_unique_and_bottleneck_killers`
416. `NapIntegerParity.master14_no_killing_set_of_size_le_two`
417. `NapIntegerParity.master14_exact_size_three_classification`
418. `NapIntegerParity.master14_adark_2mir_destroys_a3_a10_a13`
419. `NapIntegerParity.split14x17_four_disjoint_bottleneck_killers`
420. `NapIntegerParity.split14x17_no_killing_set_of_size_le_three`
421. `NapIntegerParity.split14x17_exact_size_four_classification_all_24`
422. `NapIntegerParity.split14x17_nonlinear_probes_are_pure_density_proxies`

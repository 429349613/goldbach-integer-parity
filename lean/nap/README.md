# `NapIntegerParity` 独立 Lean 4.36.0 形式化包

2026-12-25 · 作者：`nap` · 工具链：`leanprover/lean4:v4.36.0`（Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）

本目录包含 4 个独立模块共 **117 条公开定理**（全量 `lake --wfail build NapIntegerParity` 零警告零错误通过；`CheckAxioms.lean` 逐条验证全部 117 条定理仅依赖 Lean 标准公理基础 `[propext, Classical.choice, Quot.sound]` 或其子集 / 空集）。**本形式化包不含对整数 $1+1$ 哥德巴赫猜想的证明**；Lichtman 色散估计与 WZS 平滑解析转移等外部经典解析输入不在本包内公理化，也不作任何未证假设。

## 编译与复核前置条件

本归档包**不包含** `.lake` 缓存目录、软链接或联接点。请在具备 `leanprover/lean4:v4.36.0` 与匹配 Mathlib 缓存（`lake-manifest.json` 已锁定修订号）的环境下运行：

```sh
lake exe cache get
lake --wfail build NapIntegerParity
lake env lean CheckAxioms.lean
```

> 提示：请勿执行 `lake update`，以保持与 `lake-manifest.json` 锁定的 Mathlib 修订号一致。

## 模块概览

| 模块文件 | 公开定理数 | 覆盖主题 |
| --- | ---: | --- |
| [`NapIntegerParity/ZZExhaustionAndParityLoc.lean`](NapIntegerParity/ZZExhaustionAndParityLoc.lean) | 45 | 半程除数奇偶局域、多边形面积、`thm:DI12` 单调性、五/四支覆盖与双/三素硬墙 |
| [`NapIntegerParity/U4BeurlingAndDeskObstructions.lean`](NapIntegerParity/U4BeurlingAndDeskObstructions.lean) | 18 | `U4BeurlingCapacityObstruction` 10 行归约、`B22` `U=5` 四环见证、研究台奇偶锁与乘积平方奇偶锁 |
| [`NapIntegerParity/SV68GL2AndAngularBounds.lean`](NapIntegerParity/SV68GL2AndAngularBounds.lean) | 28 | 偶-`Ω` 半程和归零、`SV-66/67/68` 与 `IP-25` 奇偶锁、悬崖权反例、角向 LP 上界与 `GL_2` 不确定性指数 |
| [`NapIntegerParity/NonHarmonicObstructionsAndChenMilestone.lean`](NapIntegerParity/NonHarmonicObstructionsAndChenMilestone.lean) | 26 | 内素数伸缩相消、Gowers `U^2/U^3/U^4` 盲性、`p`-进进位矩阵、WZS Lemma 5.1、六标记望远镜与超 `2 H_N` / `b_cert` 有理阈值桥 |
| **合计（`CheckAxioms.lean` 全量审计）** | **117** | 标准基础依赖，零未证假设 |

## 全部 117 条公开定理清单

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

内素数伸缩相消、Gowers `U^2/U^3/U^4` 盲性、`p`-进进位矩阵、WZS Lemma 5.1、六标记望远镜与超 `2 H_N` / `b_cert` 有理阈值桥。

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

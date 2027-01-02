import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real
open scoped Topology Asymptotics
namespace TripleEdgeAbsorb

theorem eventually_le {η : ℝ} (hη : 0 < η) (A B : ℝ) (hA : 0≤A) (hB : 0≤B) :
    ∀ᶠ N : ℕ in atTop,
      A / Real.log (N:ℝ)^20 * N * (1+Real.log (N:ℝ))^2 + B*(N:ℝ)^(5/6:ℝ)
        ≤ η*(N:ℝ)/Real.log (N:ℝ) := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (8*A/η))
  have hd : 0<η/(2*(B+1)) := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/6)).bound hd
  filter_upwards [hl,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ho,eventually_ge_atTop (2:ℕ)] with N hL hw hN
  let l := Real.log (N:ℝ)
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hl1 : 1≤l := (le_max_left ..).trans hL
  have hlp : 0<l := lt_of_lt_of_le zero_lt_one hl1
  have hth : 8*A ≤ l*η := (div_le_iff₀ hη).mp ((le_max_right ..).trans hL)
  have hp20 : l^4 ≤ l^20 := pow_le_pow_right₀ hl1 (by decide : 4≤20)
  have hm := mul_le_mul_of_nonneg_right hth (show 0≤l^3 by positivity)
  have hp := mul_le_mul_of_nonneg_left hp20 hη.le
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤1+l by positivity)
    (by linarith only [hl1] : 1+l ≤ 2*l) 2) (mul_nonneg hA hlp.le)
  have hcore : A*l*(1+l)^2 ≤ (η/2)*l^20 := by nlinarith only [hm,hp,hc]
  have first : A/l^20 * N * (1+l)^2 ≤ (η/2)*(N:ℝ)/l := by
    field_simp [hlp.ne']
    apply le_of_mul_le_mul_right (a:=l) _ hlp
    nlinarith only [hcore]
  change ‖l^(1:ℝ)‖ ≤ η/(2*(B+1))*‖(N:ℝ)^(1/6:ℝ)‖ at hw
  rw [Real.rpow_one,Real.norm_of_nonneg hlp.le,Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at hw
  have hsmall : B*l ≤ (η/2)*(N:ℝ)^(1/6:ℝ) := by
    have hden : 0<2*(B+1) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hw
    nlinarith only [hw,hlp.le]
  have hpow : (N:ℝ)^(5/6:ℝ)*(N:ℝ)^(1/6:ℝ) = (N:ℝ) := by
    rw [←Real.rpow_add hN0,show (5/6:ℝ)+1/6=1 by norm_num,Real.rpow_one]
  have second : B*(N:ℝ)^(5/6:ℝ) ≤ (η/2)*(N:ℝ)/l := by
    apply (le_div_iff₀ hlp).mpr
    have h := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hN0.le (5/6:ℝ))
    calc B * (N:ℝ)^(5/6:ℝ)*l = (N:ℝ)^(5/6:ℝ)*(B*l) := by ring
         _ ≤ _ := h
         _ = (η/2)*N := by rw [show (N:ℝ)^(5/6:ℝ)*((η/2)*(N:ℝ)^(1/6:ℝ)) = (η/2)*((N:ℝ)^(5/6:ℝ)*(N:ℝ)^(1/6:ℝ)) by ring,hpow]
  change A/l^20*N*(1+l)^2+B*(N:ℝ)^(5/6:ℝ) ≤ η*(N:ℝ)/l
  exact (add_le_add first second).trans_eq (by ring)

theorem requested {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℕ in atTop,
    10*(3/Real.log (N:ℝ)^20)*N*(1+Real.log (N:ℝ))^2+2*(N:ℝ)^(5/6:ℝ) ≤ η*N/Real.log (N:ℝ) := by
  filter_upwards [eventually_le hη 30 2 (by norm_num) (by norm_num)] with N h
  convert h using 1
  ring

end TripleEdgeAbsorb
#print axioms TripleEdgeAbsorb.requested

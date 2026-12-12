import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TripleOddEndpoint

private def oddHarmonic (d : ℕ) : ℚ :=
  ((List.range ((d+1)/2)).map fun k => (1:ℚ)/(2*k+1)).sum

def partialI (n : ℕ) : ℚ :=
  ((List.range n).map fun k => (2:ℚ) * oddHarmonic (k+1) /
    (2^(k+2)*(k+2))).sum

theorem numerical :
    (40609163349502/10^14 : ℚ) < partialI 52 ∧
    partialI 52 + 1/2^52 < 40609163349503/10^14 := by decide +kernel

private def cone (v : ℚ) : ℚ :=
  let K := 20
  let main := ((List.range K).map fun k => (2:ℚ)*oddHarmonic (k+1)*
    v^(k+2)/(k+2)).sum
  let tail := 2*v^(K+2)/(1-v)
  let log32 := 2*((1/5:ℚ)+(1/5:ℚ)^3/3+(1/5:ℚ)^5/5+(1/5:ℚ)^7/7)
  (main+tail)/log32

theorem cone_budgets :
    cone (7/23) < 0.29372 ∧ cone (15/53) < 0.24864 ∧ cone (2/9) < 0.14476 := by
  decide +kernel

theorem modeled_ratio {I : ℝ}
    (hl : 40609163349502/10^14 < I) (hu : I < 40609163349503/10^14) :
    0.28880879725144 < I/(1+I) ∧ I/(1+I) < 0.28880879725146 := by
  have hd : 0 < 1+I := by linarith
  constructor
  · apply (lt_div_iff₀ hd).mpr; linarith
  · apply (div_lt_iff₀ hd).mpr; linarith

theorem joint_sufficient {I t₁ t₃ e : ℝ} (hi : I < 0.406092) (h₁ : 0 ≤ t₁)
    (h : t₃ - I*t₁ ≤ 0.02247*t₁ + (3/7)*e) :
    10*t₃ ≤ 3*(t₁+t₃+e) := by
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hi.le) h₁, h₁]

theorem two_sided_sufficient {I t₁ t₃ e c : ℝ} (hi : I ≤ 0.406092) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h₁ : (1-0.0269)*c ≤ t₁) (h₃ : t₃ ≤ (1+0.0269)*I*c) :
    10*t₃ ≤ 3*(t₁+t₃+e) := by
  nlinarith only [h₁,h₃,he,mul_nonneg (sub_nonneg.mpr hi) hc,hc]

theorem single_divisor_credit {a : ℝ} (hlo : 1/5 ≤ a) (hhi : a < 1/2) :
    2*(1/2-a)/(1-a)*Real.log (4-5*a) < 0.825 := by
  have hd : 0 < 1-a := by linarith
  have hpre0 : 0 ≤ 2*(1/2-a)/(1-a) := div_nonneg (by linarith) hd.le
  have hpre : 2*(1/2-a)/(1-a) ≤ 3/4 := by
    apply (div_le_iff₀ hd).mpr; linarith
  have hl : Real.log (4-5*a) ≤ Real.log 3 :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (3/4)*Real.log 3 := (mul_le_mul_of_nonneg_left hl hpre0).trans
      (mul_le_mul_of_nonneg_right hpre hlog0)
    _ < _ := by linarith only [Real.log_three_lt_d9]

theorem pair_divisor_credit {s : ℝ} (hlo : 2/5 ≤ s) (hhi : s < 1/2) :
    2*(1/2-s)/(1-s) ≤ 1/3 := by
  apply (div_le_iff₀ (by linarith : 0 < 1-s)).mpr
  linarith

theorem common_level_single {a θ : ℝ} (hlo : 1/5 ≤ a) (ha : a < θ) (hθ : θ ≤ 3/5) :
    (θ-a)/(θ*(1-a))*Real.log (4-5*a) < 0.916 := by
  have hθ0 : 0 < θ := by linarith
  have h1 : 0 < 1-a := by linarith
  have hpre0 : 0 ≤ (θ-a)/(θ*(1-a)) := div_nonneg (by linarith) (mul_nonneg hθ0.le h1.le)
  have hpre : (θ-a)/(θ*(1-a)) ≤ 5/6 := by
    apply (div_le_iff₀ (mul_pos hθ0 h1)).mpr
    nlinarith only [hlo,hθ,mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hθ)]
  have hl : Real.log (4-5*a) ≤ Real.log 3 :=
    Real.log_le_log (by linarith) (by linarith)
  calc
    _ ≤ (5/6)*Real.log 3 := (mul_le_mul_of_nonneg_left hl hpre0).trans
      (mul_le_mul_of_nonneg_right hpre (Real.log_nonneg (by norm_num)))
    _ < _ := by linarith only [Real.log_three_lt_d9]

theorem common_level_pair {s θ : ℝ} (hs : 2/5 ≤ s) (hst : s < θ) (hθ : θ ≤ 3/5) :
    (θ-s)/(θ*(1-s)) < 1 := by
  have hpos : 0 < θ*(1-s) := mul_pos (by linarith) (by linarith)
  apply (div_lt_iff₀ hpos).mpr
  nlinarith only [mul_pos (show 0 < s by linarith) (show 0 < 1-θ by linarith)]

end TripleOddEndpoint
#print axioms TripleOddEndpoint.joint_sufficient
#print axioms TripleOddEndpoint.single_divisor_credit

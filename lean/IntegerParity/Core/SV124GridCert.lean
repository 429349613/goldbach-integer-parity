import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# SV-124 Biaffine 4-Corner Envelope, Tier B PGL₂(7/64) Geometry & Algebraic Ceilings

Formalizes:
1. `biaffine_abs_le_four_corners`: on any rectangle `[u₀, u₁] × [v₀, v₁]`, the absolute value
   of any biaffine kernel `F(u, v) = a*u*v + b*u + c*v + d` is bounded by the maximum of
   its four corner absolute values (justifying the cell-level total-variation certificate).
2. `tierB_diag_threshold_lt_sp33_and_sv58`: exact diagonal cutoffs of Theorem 124.2
   (`151/352 < 4/9 < 5/11`) and `Ω_rev_K4` (`199/448`).
3. `theorem_124_3_ceilings`: exact algebraic ceilings `α < 19/4 < 5` (Atom I cannot reach
   `v < 1/5`), `1 + √(6/5) < 21/10` (unconditional β ceiling), and `1 + 2/√3 < 54/25`
   (GL₂ Ramanujan β ceiling).
-/

namespace IntegerParity.Core.SV124GridCert

/-- General biaffine kernel `F(u, v) = a u v + b u + c v + d`. -/
def biaffine (a b c d u v : ℝ) : ℝ :=
  a * u * v + b * u + c * v + d

/-- Auxiliary 1D affine bound: `|p t + q| ≤ max |p t₀ + q| |p t₁ + q|` on `[t₀, t₁]`. -/
lemma affine_abs_le_endpoints {p q t₀ t₁ t : ℝ} (ht0 : t₀ ≤ t) (ht1 : t ≤ t₁) :
    |p * t + q| ≤ max |p * t₀ + q| |p * t₁ + q| := by
  have h1 : |p * t₀ + q| ≤ max |p * t₀ + q| |p * t₁ + q| := le_max_left _ _
  have h2 : |p * t₁ + q| ≤ max |p * t₀ + q| |p * t₁ + q| := le_max_right _ _
  have ⟨h1l, h1u⟩ := abs_le.mp h1
  have ⟨h2l, h2u⟩ := abs_le.mp h2
  rw [abs_le]
  rcases le_total 0 p with hp | hp
  · constructor
    · have : p * t₀ ≤ p * t := mul_le_mul_of_nonneg_left ht0 hp
      linarith
    · have : p * t ≤ p * t₁ := mul_le_mul_of_nonneg_left ht1 hp
      linarith
  · constructor
    · have : p * t₁ ≤ p * t := mul_le_mul_of_nonpos_left ht1 hp
      linarith
    · have : p * t ≤ p * t₀ := mul_le_mul_of_nonpos_left ht0 hp
      linarith

/-- On any rectangle `[u₀, u₁] × [v₀, v₁]`, a biaffine kernel is bounded in absolute value
by the maximum of its four corners. -/
theorem biaffine_abs_le_four_corners (a b c d : ℝ)
    {u₀ u₁ u v₀ v₁ v : ℝ}
    (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (hv0 : v₀ ≤ v) (hv1 : v ≤ v₁) :
    |biaffine a b c d u v| ≤
      max (max |biaffine a b c d u₀ v₀| |biaffine a b c d u₀ v₁|)
          (max |biaffine a b c d u₁ v₀| |biaffine a b c d u₁ v₁|) := by
  have hstep1 :
      |biaffine a b c d u v| ≤
        max |biaffine a b c d u₀ v| |biaffine a b c d u₁ v| := by
    have hrw : ∀ x : ℝ, biaffine a b c d x v = (a * v + b) * x + (c * v + d) := by
      intro x; unfold biaffine; ring
    simpa [hrw] using affine_abs_le_endpoints (p := a * v + b) (q := c * v + d) hu0 hu1
  have hstep2_left :
      |biaffine a b c d u₀ v| ≤
        max |biaffine a b c d u₀ v₀| |biaffine a b c d u₀ v₁| := by
    have hrw : ∀ y : ℝ, biaffine a b c d u₀ y = (a * u₀ + c) * y + (b * u₀ + d) := by
      intro y; unfold biaffine; ring
    simpa [hrw] using affine_abs_le_endpoints (p := a * u₀ + c) (q := b * u₀ + d) hv0 hv1
  have hstep2_right :
      |biaffine a b c d u₁ v| ≤
        max |biaffine a b c d u₁ v₀| |biaffine a b c d u₁ v₁| := by
    have hrw : ∀ y : ℝ, biaffine a b c d u₁ y = (a * u₁ + c) * y + (b * u₁ + d) := by
      intro y; unfold biaffine; ring
    simpa [hrw] using affine_abs_le_endpoints (p := a * u₁ + c) (q := b * u₁ + d) hv0 hv1
  exact hstep1.trans (max_le_max hstep2_left hstep2_right)

/-- Specialization to the SV-124 residual kernel `F(u,v) = uv - c₁(u+v-2/3) - g₁(v-1/3) - g₂(u-1/3)`. -/
noncomputable def sv124Kernel (c₁ g₁ g₂ u v : ℝ) : ℝ :=
  u * v - c₁ * (u + v - (2 / 3 : ℝ)) - g₁ * (v - (1 / 3 : ℝ)) - g₂ * (u - (1 / 3 : ℝ))

theorem sv124Kernel_abs_le_four_corners (c₁ g₁ g₂ : ℝ)
    {u₀ u₁ u v₀ v₁ v : ℝ}
    (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (hv0 : v₀ ≤ v) (hv1 : v ≤ v₁) :
    |sv124Kernel c₁ g₁ g₂ u v| ≤
      max (max |sv124Kernel c₁ g₁ g₂ u₀ v₀| |sv124Kernel c₁ g₁ g₂ u₀ v₁|)
          (max |sv124Kernel c₁ g₁ g₂ u₁ v₀| |sv124Kernel c₁ g₁ g₂ u₁ v₁|) := by
  have heq : ∀ x y : ℝ,
      sv124Kernel c₁ g₁ g₂ x y =
        biaffine 1 (-c₁ - g₂) (-c₁ - g₁) ((2 / 3 : ℝ) * c₁ + (1 / 3 : ℝ) * g₁ + (1 / 3 : ℝ) * g₂) x y := by
    intro x y; unfold sv124Kernel biaffine; ring
  simpa [heq] using biaffine_abs_le_four_corners
    1 (-c₁ - g₂) (-c₁ - g₁) ((2 / 3 : ℝ) * c₁ + (1 / 3 : ℝ) * g₁ + (1 / 3 : ℝ) * g₂)
    hu0 hu1 hv0 hv1

/-- Tier B single-cusp `PGL₂(7/64)` diagonal cutoffs strictly improve `SV-58` (`4/9`) and `SP-33` (`5/11`). -/
theorem tierB_diag_thresholds :
    (14 * (151 / 352 : ℚ) + 8 * (151 / 352 : ℚ) = 151 / 16) ∧
    (5 * (199 / 448 : ℚ) + 2 * (199 / 448 : ℚ) = 199 / 64) ∧
    ((151 / 352 : ℚ) < 199 / 448) ∧
    ((199 / 448 : ℚ) < 4 / 9) ∧
    ((4 / 9 : ℚ) < 5 / 11) := by
  norm_num

/-- Exact algebraic ceilings of Theorem 124.3 (SV-124 §4). -/
theorem theorem_124_3_ceilings :
    ((4 : ℝ) + 3 / (2 * 2) = 19 / 4) ∧
    ((19 / 4 : ℝ) < 5) ∧
    ((1 : ℝ) + Real.sqrt (6 / 5) < 21 / 10) ∧
    ((1 : ℝ) + 2 / Real.sqrt 3 < 54 / 25) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hsq : Real.sqrt (6 / 5 : ℝ) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have h3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < Real.sqrt 3 := by linarith
    have hdiv : (2 : ℝ) / Real.sqrt 3 < 29 / 25 := by
      rw [div_lt_iff₀ hpos]
      linarith
    linarith

end IntegerParity.Core.SV124GridCert

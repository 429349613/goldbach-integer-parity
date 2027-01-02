import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# SV-124 Error-Propagating 3-Point Vandermonde Elimination

Formalizes equations (2.1)–(2.3) of SV-124: from three evaluations at `c ∈ {1, 2, 3}`
of the quadratic residual
`r(c) = G - A + c * (B - (2/3) * T) - c^2 * (C - T)`
under the same measure and truncation, recovers exact linear inversions for `G - A`,
`B - (2/3) * T`, `C - T`, and `B - (2/3) * C`, together with sharp L1 error-amplification
bounds `(7, 8, 2, 20/3)` and sharpness witnesses showing exact equality fails for `ε > 0`.
-/

namespace IntegerParity.Core.SV124Vandermonde

/-- Quadratic residual at parameter `c` from SV-124 Eq. (2.1). -/
noncomputable def quadResidual (G A B C T c : ℝ) : ℝ :=
  G - A + c * (B - (2 / 3 : ℝ) * T) - c ^ 2 * (C - T)

/-- Exact inversion for `G - A` from evaluations at `c = 1, 2, 3`. -/
theorem elim_G_sub_A (G A B C T : ℝ) :
    G - A =
      3 * quadResidual G A B C T 1
      - 3 * quadResidual G A B C T 2
      + quadResidual G A B C T 3 := by
  unfold quadResidual
  ring

/-- Exact inversion for `B - (2/3) * T` from evaluations at `c = 1, 2, 3`. -/
theorem elim_B_sub_two_thirds_T (G A B C T : ℝ) :
    B - (2 / 3 : ℝ) * T =
      (-5 * quadResidual G A B C T 1
       + 8 * quadResidual G A B C T 2
       - 3 * quadResidual G A B C T 3) / 2 := by
  unfold quadResidual
  ring

/-- Exact inversion for `C - T` from evaluations at `c = 1, 2, 3`. -/
theorem elim_C_sub_T (G A B C T : ℝ) :
    C - T =
      (-quadResidual G A B C T 1
       + 2 * quadResidual G A B C T 2
       - quadResidual G A B C T 3) / 2 := by
  unfold quadResidual
  ring

/-- Exact inversion for the centered linear combination `B - (2/3) * C` (eliminating `T`). -/
theorem elim_B_sub_two_thirds_C (G A B C T : ℝ) :
    B - (2 / 3 : ℝ) * C =
      (-13 * quadResidual G A B C T 1
       + 20 * quadResidual G A B C T 2
       - 7 * quadResidual G A B C T 3) / 6 := by
  unfold quadResidual
  ring

/-- Error-propagating Vandermonde bounds: if `|r(c)| ≤ ε` for `c = 1, 2, 3`,
then `|G - A| ≤ 7 ε`, `|B - (2/3) T| ≤ 8 ε`, `|C - T| ≤ 2 ε`, and `|B - (2/3) C| ≤ (20/3) ε`. -/
theorem vandermonde_error_bounds {G A B C T ε : ℝ}
    (h1 : |quadResidual G A B C T 1| ≤ ε)
    (h2 : |quadResidual G A B C T 2| ≤ ε)
    (h3 : |quadResidual G A B C T 3| ≤ ε) :
    |G - A| ≤ 7 * ε ∧
    |B - (2 / 3 : ℝ) * T| ≤ 8 * ε ∧
    |C - T| ≤ 2 * ε ∧
    |B - (2 / 3 : ℝ) * C| ≤ (20 / 3 : ℝ) * ε := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have eGA := elim_G_sub_A G A B C T
  have eBT := elim_B_sub_two_thirds_T G A B C T
  have eCT := elim_C_sub_T G A B C T
  have eBC := elim_B_sub_two_thirds_C G A B C T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- Exact-equality corollary when `ε = 0`. -/
theorem vandermonde_exact_zero {G A B C T : ℝ}
    (h1 : quadResidual G A B C T 1 = 0)
    (h2 : quadResidual G A B C T 2 = 0)
    (h3 : quadResidual G A B C T 3 = 0) :
    G = A ∧ B = (2 / 3 : ℝ) * T ∧ C = T ∧ B = (2 / 3 : ℝ) * C := by
  have eGA := elim_G_sub_A G A B C T
  have eBT := elim_B_sub_two_thirds_T G A B C T
  have eCT := elim_C_sub_T G A B C T
  have eBC := elim_B_sub_two_thirds_C G A B C T
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Dual centered kernel bound combining `G - A` and `B - (2/3) C` for any `c₁ : ℝ`. -/
theorem vandermonde_centered_kernel_bound {G A B C T ε : ℝ} (c₁ : ℝ)
    (h1 : |quadResidual G A B C T 1| ≤ ε)
    (h2 : |quadResidual G A B C T 2| ≤ ε)
    (h3 : |quadResidual G A B C T 3| ≤ ε) :
    |G - (A - c₁ * (B - (2 / 3 : ℝ) * C))| ≤ (7 + (20 / 3 : ℝ) * |c₁|) * ε := by
  have ⟨hGA, _, _, hBC⟩ := vandermonde_error_bounds h1 h2 h3
  have hrewrite :
      G - (A - c₁ * (B - (2 / 3 : ℝ) * C)) = (G - A) + c₁ * (B - (2 / 3 : ℝ) * C) := by
    ring
  rw [hrewrite]
  calc
    |(G - A) + c₁ * (B - (2 / 3 : ℝ) * C)|
        ≤ |G - A| + |c₁ * (B - (2 / 3 : ℝ) * C)| := abs_add_le _ _
    _ = |G - A| + |c₁| * |B - (2 / 3 : ℝ) * C| := by rw [abs_mul]
    _ ≤ 7 * ε + |c₁| * ((20 / 3 : ℝ) * ε) := by
        gcongr
    _ = (7 + (20 / 3 : ℝ) * |c₁|) * ε := by ring

/-- Sharpness witness 1: alternating signs `(ε, -ε, ε)` saturate all four constants `(7, 8, 2, 20/3)`. -/
theorem vandermonde_constants_sharp (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ G A B C T : ℝ,
      |quadResidual G A B C T 1| ≤ ε ∧
      |quadResidual G A B C T 2| ≤ ε ∧
      |quadResidual G A B C T 3| ≤ ε ∧
      |G - A| = 7 * ε ∧
      |B - (2 / 3 : ℝ) * T| = 8 * ε ∧
      |C - T| = 2 * ε ∧
      |B - (2 / 3 : ℝ) * C| = (20 / 3 : ℝ) * ε := by
  refine ⟨7 * ε, 0, -8 * ε, -2 * ε, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold quadResidual
    have hv : 7 * ε - 0 + 1 * (-8 * ε - (2 / 3 : ℝ) * 0) - 1 ^ 2 * (-2 * ε - 0) = ε := by ring
    rw [hv, abs_of_nonneg hε]
  · unfold quadResidual
    have hv : 7 * ε - 0 + 2 * (-8 * ε - (2 / 3 : ℝ) * 0) - 2 ^ 2 * (-2 * ε - 0) = -ε := by ring
    rw [hv, abs_neg, abs_of_nonneg hε]
  · unfold quadResidual
    have hv : 7 * ε - 0 + 3 * (-8 * ε - (2 / 3 : ℝ) * 0) - 3 ^ 2 * (-2 * ε - 0) = ε := by ring
    rw [hv, abs_of_nonneg hε]
  · simp [abs_of_nonneg (by linarith : 0 ≤ 7 * ε)]
  · have hv : -8 * ε - (2 / 3 : ℝ) * 0 = -(8 * ε) := by ring
    rw [hv, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 8 * ε)]
  · have hv : -2 * ε - 0 = -(2 * ε) := by ring
    rw [hv, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * ε)]
  · have hval : (-8 : ℝ) * ε - (2 / 3 : ℝ) * (-2 * ε) = -((20 / 3 : ℝ) * ε) := by ring
    rw [hval, abs_neg, abs_of_nonneg (by linarith : 0 ≤ (20 / 3 : ℝ) * ε)]

/-- Sharpness witness 2: uniform residual `r₁ = r₂ = r₃ = ε > 0` yields `G - A = ε ≠ 0`,
refuting any zero-tolerance exact claim when `ε > 0`. -/
theorem vandermonde_uniform_residual_counterexample {ε : ℝ} (hε : 0 < ε) :
    ∃ G A B C T : ℝ,
      quadResidual G A B C T 1 = ε ∧
      quadResidual G A B C T 2 = ε ∧
      quadResidual G A B C T 3 = ε ∧
      G - A = ε ∧ G ≠ A := by
  refine ⟨ε, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold quadResidual; ring
  · unfold quadResidual; ring
  · unfold quadResidual; ring
  · ring
  · linarith

end IntegerParity.Core.SV124Vandermonde

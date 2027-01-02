import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# S271: the finite collision statistic and the Gaussian comparison constant

At scale h = √(log m), the statistic is h times the squared mass sum.
The Gaussian integral and any low- or high-frequency estimates are inputs.
The finite identities below make no distributional assumption about primes.
-/

open Finset
open scoped Real

namespace IntegerParity.Core.S271Baseline

noncomputable section

def baseline : ℝ := 1 / (2 * √π)
def threshold : ℝ := 1 / √π

/-- Normalize a supplied value of the integral of exp(-u²) by the squared density factor. -/
theorem gaussian_normalization {I : ℝ} (hI : I = √π) : I / (2 * π) = baseline := by
  rw [hI, baseline, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem threshold_eq_twice : threshold = 2 * baseline := by
  unfold threshold baseline
  field_simp

theorem baseline_bounds : 282094 / 1000000 < baseline ∧ baseline < 282095 / 1000000 := by
  have hu : √π < 500000 / 282094 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact Real.pi_lt_d6.trans (by norm_num)
  have hl : 500000 / 282095 < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) Real.pi_gt_d6
  have hp : 0 < 2 * √π := by positivity
  rw [baseline, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

variable {ι : Type*}

def energy (h : ℝ) (s : Finset ι) (p : ι → ℝ) : ℝ :=
  h * ∑ i ∈ s, (p i) ^ 2

/-- A finite local comparison. The normalization A is positive, so the sign of the
gap is exactly the sign of A² - √π h ∑ aᵢ². -/
theorem normalized_gap (h : ℝ) (s : Finset ι) (a : ι → ℝ) {A : ℝ} (hA : 0 < A) :
    threshold - energy h s (fun i => a i / A) =
      (A ^ 2 - √π * h * ∑ i ∈ s, (a i) ^ 2) / (√π * A ^ 2) := by
  unfold threshold energy
  simp only [div_pow, ← Finset.sum_div]
  field_simp

theorem below_threshold_iff (h : ℝ) (s : Finset ι) (a : ι → ℝ)
    (hA : 0 < ∑ i ∈ s, a i) :
    energy h s (fun i => a i / ∑ j ∈ s, a j) < threshold ↔
      √π * h * (∑ i ∈ s, (a i) ^ 2) < (∑ i ∈ s, a i) ^ 2 := by
  rw [← sub_pos, normalized_gap h s a hA, lt_div_iff₀ (by positivity), zero_mul, sub_pos]

/-- Pair adjacent even and odd bins. The excess over a balanced split is the
energy of the signed differences at half scale. -/
theorem parity_split (h : ℝ) (s : Finset ι) (u v : ι → ℝ) :
    energy h s u + energy h s v =
      energy (h / 2) s (fun i => u i + v i) + energy (h / 2) s (fun i => u i - v i) := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- At fixed bin totals, the shortfall from twice the balanced energy is the overlap. -/
theorem doubling_defect (h : ℝ) (s : Finset ι) (u v : ι → ℝ) :
    2 * energy (h / 2) s (fun i => u i + v i) - (energy h s u + energy h s v) =
      2 * h * ∑ i ∈ s, u i * v i := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem exact_doubling_iff {h : ℝ} (hh : 0 < h) (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    energy h s u + energy h s v = 2 * energy (h / 2) s (fun i => u i + v i) ↔
      ∀ i ∈ s, u i = 0 ∨ v i = 0 := by
  have hn : ∀ i ∈ s, 0 ≤ u i * v i := fun i hi => mul_nonneg (hu i hi) (hv i hi)
  rw [eq_comm, ← sub_eq_zero, doubling_defect, mul_eq_zero,
    or_iff_right (show 2 * h ≠ 0 by positivity), sum_eq_zero_iff_of_nonneg hn]
  simp only [mul_eq_zero]

/-- E = low + high must include the whole complementary frequency range.
A strict high-frequency saving must exceed the allowed low-frequency error. -/
theorem strict_margin {E low high L δ η : ℝ} (hsplit : E = low + high)
    (hlow : low ≤ L + δ) (hhigh : high ≤ threshold - L - η) (hgap : δ < η) :
    E ≤ threshold - (η - δ) ∧ E < threshold := by
  constructor <;> linarith

end

end IntegerParity.Core.S271Baseline

import Mathlib.Tactic

namespace Goldbach.CentralChenLocalLevels

private noncomputable abbrev spectral : ℝ := 7 / 32
private noncomputable abbrev shiftExponent : ℝ := 1001 / 1000

def Single (level t : ℝ) : Prop :=
  2 * level < 1 + t ∧
  (1 + spectral) * level < 1 - (3 / 2 - 2 * spectral) * t ∧
  2 * level < 2 - shiftExponent * spectral - 3 * t

def Triple (level t₁ t₂ t₃ : ℝ) : Prop :=
  t₁ * (4 - 3 * spectral) < 1 - spectral ∧
  4 * t₁ < 1 - shiftExponent * spectral ∧
  ∃ b : ℝ, level < b ∧ (1 + t₁) / 2 ≤ b ∧
    (8 - 6 * spectral) * b ≤ 5 - 4 * spectral - (3 - 4 * spectral) * t₃ ∧
    8 * b ≤ 5 - shiftExponent * spectral - 3 * t₃ ∧ b ≤ 1 - 2 * t₂

theorem fifth_root_boxes {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≤ 201 / 1000)
    (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) :
    Single (551 / 1000) t₁ ∨ Triple (551 / 1000) t₁ t₂ t₃ := by
  by_cases h : 106 / 1000 ≤ t₁
  · left
    unfold Single
    norm_num [spectral, shiftExponent] at *
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    unfold Triple
    refine ⟨?_, ?_, 554/1000, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [spectral, shiftExponent] at * <;> linarith

theorem near_fourth_root_boxes {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≤ 2376 / 10000)
    (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) :
    Single (5336 / 10000) t₁ ∨ Triple (5336 / 10000) t₁ t₂ t₃ := by
  by_cases h : 69 / 1000 ≤ t₁
  · left
    unfold Single
    norm_num [spectral, shiftExponent] at *
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    unfold Triple
    refine ⟨?_, ?_, 535/1000, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [spectral, shiftExponent] at * <;> linarith

#print axioms fifth_root_boxes
#print axioms near_fourth_root_boxes

end Goldbach.CentralChenLocalLevels

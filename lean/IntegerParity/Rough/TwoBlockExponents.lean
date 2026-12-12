import Mathlib.Tactic

namespace RoughTwoBlock

theorem choice (a b c : ℝ) (ha : 1/5 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a+b+c=1) :
    ∃ u ∈ ({c,a+b,b}:Finset ℝ), 247/1000 ≤ u ∧ u ≤ 494/1000 := by
  classical
  by_cases h : c ≤ 494/1000
  · exact ⟨c, by simp, by linarith, h⟩
  · by_cases ht : 506/1000 ≤ c
    · exact ⟨a+b, by simp, by linarith, by linarith⟩
    · exact ⟨b, by simp, by linarith, by linarith⟩

theorem four_conditions {u κ α : ℝ}
    (hl : 2468/10000 ≤ u) (hh : u ≤ 4942/10000)
    (hk : 0≤κ) (hk' : κ ≤ 7/32) (ha : α ≤ 1+1/10000) :
    let θ : ℝ := 63/125
    let δ : ℝ := 15/100000
    let ε : ℝ := 1/1000000
    let v := u-δ
    let w := θ-v
    v < u-ε ∧ 2*u+w < 1-8*ε ∧
    α*κ+u+v+5*w < 2-15*ε ∧ (2*κ)*(u-w)+u+v+5*w < 2-15*ε := by
  dsimp
  obtain h|h := le_total (u-(63/125-(u-15/100000))) 0
  · refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right ha hk]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤2*κ by linarith) h]
  · refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right ha hk]
    · nlinarith [mul_le_mul_of_nonneg_right hk' h]

theorem ratio {T M U : ℝ} (hU : 0 ≤ U)
    (hup : T ≤ (2/(63/125:ℝ))*(2/3)*(4061/10000)*U)
    (hlo : (8/3)*(40546/100000)*U ≤ M) : T ≤ (994/1000)*M := by
  linarith

#print axioms choice
#print axioms four_conditions
#print axioms ratio
end RoughTwoBlock

import Mathlib.Tactic

namespace RoughSieveBudget

theorem pointwise_ratio {M T U : ℝ} (hU : 0 ≤ U)
    (hM : (131019/100000:ℝ)*U ≤ M)
    (hT : T ≤ (8/3)*(4061/10000)*(1-134/1000)*U) :
    T ≤ (716/1000)*M := by
  linarith

theorem limsup_margin :
    (8/3:ℝ)*(4061/10000)*(1-134/1000) < (716/1000)*(131019/100000) := by
  norm_num

theorem two_or_fewer {M T₁ T₂ T₃ T₄ : ℝ} (h : M=T₁+T₂+T₃+T₄)
    (h₃ : T₃ ≤ (716/1000)*M) (h₄ : T₄ ≤ (4/100)*M) :
    (244/1000)*M ≤ T₁+T₂ := by linarith

theorem combined_central_layers {M T₁ T₂ T₃ T₄ U : ℝ} (hU : 0 < U)
    (h : M = T₁+T₂+T₃+T₄) (hM : (13101/10000:ℝ)*U ≤ M)
    (h₃ : T₃ ≤ (9379/10000:ℝ)*U) (h₄ : T₄ ≤ (4048/100000:ℝ)*U) :
    T₃ < (716/1000)*M ∧ (253/1000)*M < T₁+T₂ := by
  constructor <;> linarith

theorem asymptotic_room :
    (8/3:ℝ)*(4061/10000)*(1-134/1000) < (9379/10000:ℝ) ∧
    (8/3:ℝ)*(83/5472) < (4048/100000:ℝ) ∧
    (13101/10000:ℝ) < (131019/100000:ℝ) := by norm_num

theorem positive_excess_budget {M T V E R U : ℝ} (hU : 0 ≤ U)
    (hM : (131019/100000:ℝ)*U ≤ M)
    (hV : V ≤ (27074/100000:ℝ)*U) (hE : E ≤ (122/1000:ℝ)*U)
    (hR : R ≤ (1/10000:ℝ)*U) (h : T ≤ V+E+R) : 10*T ≤ 3*M := by
  linarith

theorem split_lower_sieve_geometry :
    let κ : ℚ := 7/32
    let α : ℚ := 1+1/1000000
    let t : ℚ := 11145/100000
    let top : ℚ := 201/1000
    (5556/10000:ℚ)+2/1000000 < 5557/10000 ∧
    5557/10000 < (1+t)/2 ∧
    5557/10000 < (1-(3/2-2*κ)*top)/(1+κ) ∧
    5557/10000 < 1-(α*κ+3*top)/2 ∧
    (1+t)/2 < ((5-4*κ)-(3-4*κ)*t)/(8-6*κ) ∧
    (1+t)/2 < (5-α*κ-3*t)/8 ∧
    (1+t)/2 < 1-2*t ∧ t < (1-α*κ)/4 ∧ t < (1-κ)/(4-3*κ) := by
  decide +kernel

theorem lower_sieve_log_room :
    let θ : ℚ := 5556/10000
    let x := 5*θ-1
    let z := (x-1)/(x+1)
    1381/1000 < 4/(3*θ) * (2*(z+z^3/3+z^5/5+z^7/7+z^9/9)) := by
  decide +kernel

theorem split_sieve_budget {M T₁ T₂ T₃ T₄ U : ℝ} (hU : 0 < U)
    (h : M=T₁+T₂+T₃+T₄) (hM : (1381/1000:ℝ)*U ≤ M)
    (h₃ : T₃ ≤ (9379/10000:ℝ)*U) (h₄ : T₄ ≤ (4048/100000:ℝ)*U) :
    T₃ < (680/1000)*M ∧ (291/1000)*M < T₁+T₂ := by
  constructor <;> linarith

#print axioms pointwise_ratio
#print axioms two_or_fewer
#print axioms combined_central_layers
#print axioms split_lower_sieve_geometry
#print axioms lower_sieve_log_room
#print axioms split_sieve_budget
#print axioms positive_excess_budget

theorem refined_joint_ratio {M A B T F U : ℝ} (hU : 0 < U)
    (layers : M = A+B+T+F) (lower : (1442/1000:ℝ)*U ≤ M)
    (upper : T ≤ (92781/100000:ℝ)*U) (four : F ≤ (4048/100000:ℝ)*U) :
    T < (644/1000:ℝ)*M ∧ (328/1000:ℝ)*M < A+B := by
  constructor <;> linarith

#print axioms refined_joint_ratio
end RoughSieveBudget

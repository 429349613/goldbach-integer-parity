import IntegerParity.Rough.FiniteLayers

namespace FifthRoughLayers.SignedArcBudget
open Finset
noncomputable section

abbrev T (N j : ℕ) : ℕ := (layer (carrier N) N j).card
abbrev M (N : ℕ) : ℕ := (carrier N).card
def θ : ℝ := 1/10000
def b₁ : ℝ := 1-θ
def b₂ : ℝ := (1386/1000)*(1-θ)
def b₃ : ℝ := (4061/10000)*(1+2*θ)
def ε : ℝ := 1/100000
def κ : ℝ := 1+ε

theorem constants :
    3*(b₁+b₂)-7*b₃=215700783/50000000 ∧
    73*(b₁+b₂)-427*b₃=36060063/50000000 := by norm_num [b₁,b₂,b₃,θ]

theorem strict_constants : (431/100)<3*(b₁+b₂)-7*b₃ ∧
    (7/10)<73*(b₁+b₂)-427*b₃ := by norm_num [b₁,b₂,b₃,θ]

theorem layer_margin (N : ℕ) :
    3*(T N 1:ℤ)+3*(T N 2:ℤ)-7*(T N 3:ℤ) +3*(T N 4:ℤ) = 3*(M N:ℤ)-10*(T N 3:ℤ) := by
  have h := card_four_layers (N:=N) (Finset.Subset.rfl (s:=carrier N))
  have hc : (M N:ℤ)=(T N 1:ℤ)+T N 2+T N 3+T N 4 := by exact_mod_cast h
  linarith only [hc]

theorem three_layer_le (N : ℕ) :
    3*(T N 1:ℤ)+3*(T N 2:ℤ)-7*(T N 3:ℤ) ≤ 3*(M N:ℤ)-10*(T N 3:ℤ) := by
  have h : (0:ℤ)≤T N 4 := by positivity
  linarith only [h,layer_margin N]

theorem major_budget {U A₁ A₂ A₃ : ℝ} (hU : 0<U)
    (h₁ : (b₁-ε)*U ≤ A₁) (h₂ : (b₂-ε)*U ≤ A₂) (h₃ : A₃ ≤ (b₃+ε)*U) :
    (431/100)*U < 3*(A₁+A₂)-7*κ*A₃ ∧
      (7/10)*U < 73*(A₁+A₂)-427*κ*A₃ := by
  norm_num [b₁,b₂,b₃,ε,κ,θ] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [hU,h₁,h₂,h₃]

def adverse (c d e₁ e₂ e₃ : ℝ) : ℝ := d*κ*e₃ - c*(e₁+e₂)

theorem violation_forces_minor {N : ℕ} {U W A₁ A₂ A₃ e₁ e₂ e₃ : ℝ}
    (hU : 0<U) (hW : 0<W)
    (h₁ : (b₁-ε)*U ≤ A₁) (h₂ : (b₂-ε)*U ≤ A₂) (h₃ : A₃ ≤ (b₃+ε)*U)
    (hw₁ : A₁+e₁ ≤ κ*W*T N 1) (hw₂ : A₂+e₂ ≤ κ*W*T N 2)
    (hw₃ : W*T N 3 ≤ A₃+e₃) (bad : 3*M N < 10*T N 3) :
    (431/100)*U < adverse 3 7 e₁ e₂ e₃ := by
  have h := card_four_layers (N:=N) (Finset.Subset.rfl (s:=carrier N))
  change M N = T N 1+T N 2+T N 3+T N 4 at h
  have hn : 3*(T N 1 + T N 2) < 7*T N 3 := by omega
  have hr : (3:ℝ)*((T N 1:ℝ)+T N 2) < 7*(T N 3:ℝ) := by exact_mod_cast hn
  have hκ : 0 < κ := by norm_num [κ,ε]
  have hweighted := mul_lt_mul_of_pos_left hr (mul_pos hκ hW)
  have h3' := mul_le_mul_of_nonneg_left hw₃ hκ.le
  have hm := (major_budget hU h₁ h₂ h₃).1
  unfold adverse
  nlinarith only [hweighted,h3',hw₁,hw₂,hm]

theorem minor_after_loss {U m l : ℝ} (hm : (431/100)*U < m+l)
    (hl : l ≤ U/100) : (43/10)*U < m := by linarith

theorem violation_after_loss {N : ℕ} {U W A₁ A₂ A₃ e₁ e₂ e₃ minor residual : ℝ}
    (hU : 0<U) (hW : 0<W)
    (h₁ : (b₁-ε)*U ≤ A₁) (h₂ : (b₂-ε)*U ≤ A₂) (h₃ : A₃ ≤ (b₃+ε)*U)
    (hw₁ : A₁+e₁ ≤ κ*W*T N 1) (hw₂ : A₂+e₂ ≤ κ*W*T N 2)
    (hw₃ : W*T N 3 ≤ A₃+e₃) (bad : 3*M N < 10*T N 3)
    (hsplit : adverse 3 7 e₁ e₂ e₃ = minor+residual) (hl : residual≤U/100) :
    (43/10)*U < minor := by
  apply minor_after_loss (l:=residual) _ hl
  rw [← hsplit]
  exact violation_forces_minor hU hW h₁ h₂ h₃ hw₁ hw₂ hw₃ bad

theorem proportion_146_of_minor {N : ℕ} {U W A₁ A₂ A₃ e₁ e₂ e₃ : ℝ}
    (hU : 0<U) (hW : 0<W)
    (h₁ : (b₁-ε)*U ≤ A₁) (h₂ : (b₂-ε)*U ≤ A₂) (h₃ : A₃ ≤ (b₃+ε)*U)
    (hw₁ : A₁+e₁ ≤ κ*W*T N 1) (hw₂ : A₂+e₂ ≤ κ*W*T N 2)
    (hw₃ : W*T N 3 ≤ A₃+e₃)
    (hm : adverse 73 427 e₁ e₂ e₃ ≤ (7/10)*U) : 500*T N 3 ≤ 73*M N := by
  by_contra! hbad
  have h := card_four_layers (N:=N) (Finset.Subset.rfl (s:=carrier N))
  change M N = T N 1+T N 2+T N 3+T N 4 at h
  have hn : 73*(T N 1 + T N 2) < 427*T N 3 := by omega
  have hr : (73:ℝ)*((T N 1:ℝ)+T N 2) < 427*(T N 3:ℝ) := by exact_mod_cast hn
  have hκ : 0 < κ := by norm_num [κ,ε]
  have hweighted := mul_lt_mul_of_pos_left hr (mul_pos hκ hW)
  have h3' := mul_le_mul_of_nonneg_left hw₃ hκ.le
  have hbudget := (major_budget hU h₁ h₂ h₃).2
  unfold adverse at hm
  nlinarith only [hweighted,h3',hw₁,hw₂,hbudget,hm]

end
end FifthRoughLayers.SignedArcBudget
#print axioms FifthRoughLayers.SignedArcBudget.violation_forces_minor
#print axioms FifthRoughLayers.SignedArcBudget.proportion_146_of_minor

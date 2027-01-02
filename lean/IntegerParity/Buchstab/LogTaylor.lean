import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
namespace WuKernel
noncomputable section

private def p7 (x : ℝ) := x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7

private theorem d7 (x : ℝ) :
    HasDerivAt p7 (1-x+x^2-x^3+x^4-x^5+x^6) x := by
  have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
  have h := h.add ((hasDerivAt_pow 3 x).div_const 3)
  have h := h.sub ((hasDerivAt_pow 4 x).div_const 4)
  have h := h.add ((hasDerivAt_pow 5 x).div_const 5)
  have h := h.sub ((hasDerivAt_pow 6 x).div_const 6)
  have h := h.add ((hasDerivAt_pow 7 x).div_const 7)
  convert h using 1
  · rfl
  · norm_num

private theorem log_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => Real.log (1+t)) (1/(1+x)) x := by
  simpa using ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log
    (by simp; linarith : (fun t : ℝ => 1+t) x ≠ 0)

private theorem nonneg_gap {f : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      obtain ⟨d,_,h⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d,_,h⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,h₀,h⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  simpa only [hz] using hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx

theorem log_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x) ≤ x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7 := by
  apply sub_nonneg.mp
  apply nonneg_gap (f:=fun t => p7 t-Real.log (1+t)) (by norm_num [p7]) _ hx
  intro t ht
  refine ⟨t^7/(1+t),by positivity,?_⟩
  convert (d7 t).sub (log_deriv ht) using 1
  field_simp [show 1+t ≠ 0 by linarith]
  ring

theorem log_lower {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7-x^8/8 ≤ Real.log (1+x) := by
  apply sub_nonneg.mp
  apply nonneg_gap (f:=fun t => Real.log (1+t)-(p7 t-t^8/8)) (by norm_num [p7]) _ hx
  intro t ht
  refine ⟨t^8/(1+t),by positivity,?_⟩
  convert (log_deriv ht).sub ((d7 t).sub ((hasDerivAt_pow 8 t).div_const 8)) using 1
  norm_num
  field_simp [show 1+t ≠ 0 by linarith]
  ring

end
end WuKernel

#print axioms WuKernel.log_upper
#print axioms WuKernel.log_lower

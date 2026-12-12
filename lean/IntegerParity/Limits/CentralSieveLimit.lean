import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace CentralSieveLimit

private theorem perturb {f : ℝ → ℝ} {c z : ℝ} (hf : ContinuousAt f 0)
    (hc : c < f 0) (hz : 0 < z) : ∃ t : ℝ, 0 < t ∧ t < z ∧ c < f t := by
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hf (f 0-c) (sub_pos.mpr hc)
  let t := min z ε / 2
  have hm := lt_min hz hε
  have ht : 0 < t := by dsimp [t]; positivity
  have htz : t < z := by dsimp [t]; linarith [min_le_left z ε]
  have htε : t < ε := by dsimp [t]; linarith [min_le_right z ε]
  have hd : dist t 0 < ε := by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htε
  have hv := he hd
  rw [Real.dist_eq,abs_lt] at hv
  exact ⟨t,ht,htz,by linarith [hv.1]⟩

theorem parameters {c : ℝ} (hc : c < (8/3:ℝ) * Real.log (3/2)) :
    ∃ s σ δ : ℝ, 2 < s ∧ s < 5/2 ∧ s/5 < σ ∧ σ < 1/2 ∧
      0 < δ ∧ δ < 1/3 ∧ δ < 10 ∧ δ < 2*Real.log (s-1)/s ∧
      c < (1/3-δ)*(10-δ)*(2*Real.log (s-1)/s-δ) := by
  let a := fun t : ℝ => (2*Real.log ((5/2-t)-1))/(5/2-t)
  let f := fun t : ℝ => (1/3:ℝ)*10*a t
  have hf : ContinuousAt f 0 := by dsimp [f,a]; fun_prop (disch := norm_num)
  have hf0 : c < f 0 := by
    change c < (1/3:ℝ)*10*(2*Real.log ((5/2-0)-1)/(5/2-0))
    convert hc using 1
    norm_num
    ring
  obtain ⟨t,ht,htsmall,hval⟩ := perturb (z:=1/2) hf hf0 (by norm_num)
  let s : ℝ := 5/2-t
  have hs : 2 < s := by dsimp [s]; linarith
  have hs' : s < 5/2 := by dsimp [s]; linarith
  let b := 2*Real.log (s-1)/s
  have hb : 0 < b := div_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))) (by linarith)
  let g := fun u : ℝ => (1/3-u)*(10-u)*(b-u)
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hg0 : c < g 0 := by simpa [g,f,a,b,s] using hval
  obtain ⟨δ,hδ,hδsmall,hresult⟩ := perturb (z:=min (min (1/3) 10) b) hg hg0 (by positivity)
  obtain ⟨hδ0,hδb⟩ := lt_min_iff.mp hδsmall
  obtain ⟨hδ3,hδ10⟩ := lt_min_iff.mp hδ0
  exact ⟨s,(s/5+1/2)/2,δ,hs,hs',by linarith,by linarith,hδ,hδ3,hδ10,hδb,hresult⟩

end CentralSieveLimit

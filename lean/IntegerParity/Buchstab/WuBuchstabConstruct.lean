import IntegerParity.Buchstab.WuBuchstabData
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
namespace WuKernel
noncomputable section

private def stage : ℕ → ℝ → ℝ
  | 0, x => (1+Real.log (max 2 x-1))/max 1 x
  | n+1, x =>
    let k : ℝ := n+3
    (k*stage n (min x k) + ∫ t in k..max k x, stage n (t-1))/max k x

private theorem stage_stable (n : ℕ) {x : ℝ} (hx : x≤n+3) : stage (n+1) x=stage n x := by
  simp only [stage,min_eq_left hx,max_eq_left hx,intervalIntegral.integral_same,add_zero]
  field_simp

private theorem stages_agree {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ≤ (m:ℝ)+3) :
    stage n x=stage m x := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hh : (m:ℝ)≤n := by exact_mod_cast h
    exact (stage_stable n (by linarith)).trans ih

private theorem stage_continuous (n : ℕ) : Continuous (stage n) := by
  induction n with
  | zero =>
    have h₁ : Continuous (fun x : ℝ => max 2 x-1) := by fun_prop
    have hlog := h₁.log (fun x => (show 0 < max 2 x-1 by linarith [le_max_left (2:ℝ) x]).ne')
    exact (continuous_const.add hlog).div (continuous_const.max continuous_id)
      (fun x => (show 0 < max (1:ℝ) x by linarith [le_max_left (1:ℝ) x]).ne')
  | succ n ih =>
    let k : ℝ := n+3
    have hk : 0<k := by dsimp [k]; positivity
    have harg : Continuous (fun x : ℝ => max k x) := continuous_const.max continuous_id
    have hshift : Continuous (fun t : ℝ => stage n (t-1)) := ih.comp (show Continuous (fun t : ℝ => t-1) by fun_prop)
    have hprimitive := intervalIntegral.continuous_primitive (μ:=volume) hshift.intervalIntegrable k
    exact ((continuous_const.mul (ih.comp (continuous_id.min continuous_const))).add
      (hprimitive.comp harg)).div harg (fun x => (hk.trans_le (le_max_left _ _)).ne')

def buchstab (x : ℝ) : ℝ := stage ⌈x⌉₊ x

private theorem buchstab_agree (n : ℕ) {x : ℝ} (hx : x≤n+3) : buchstab x=stage n x := by
  unfold buchstab
  rcases le_total n ⌈x⌉₊ with h|h
  · exact stages_agree h hx
  · exact (stages_agree h (by linarith [Nat.le_ceil x])).symm

theorem continuous_buchstab : Continuous buchstab := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  apply (stage_continuous n).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show x<(n:ℝ)+3 by linarith)] with y hy
  exact buchstab_agree n hy.le

theorem buchstab_initial {x : ℝ} (h₁ : 1≤x) (h₂ : x≤2) : buchstab x=1/x := by
  rw [buchstab_agree 0 (by norm_num; linarith)]
  norm_num [stage,max_eq_left h₂,max_eq_right h₁]

theorem buchstab_data : BuchstabData buchstab := by
  refine ⟨continuous_buchstab.continuousOn,?_,?_⟩
  · intro x hl hu
    rw [buchstab_agree 0 (by simpa using hu)]
    simp [stage,max_eq_right hl,max_eq_right (show 1≤x by linarith)]
  · intro n hn x hx hx'
    let k := n-3
    have hkn : k+3=n := by dsimp [k]; omega
    have hk : (k:ℝ)+3=n := by exact_mod_cast hkn
    have hcont : x≤((k+1:ℕ):ℝ)+3 := by push_cast; linarith
    have hkx : (k:ℝ)+3≤x := hk ▸ hx
    have hni : (n:ℝ)≤k+3 := hk.ge
    have hpos : 0<x := lt_of_lt_of_le (by exact_mod_cast (show 0<n by omega)) hx
    rw [buchstab_agree (k+1) hcont,stage,min_eq_right hkx,max_eq_right hkx,hk,
      buchstab_agree k hni]
    have heq : (∫ t in (n:ℝ)..x,stage k (t-1))=(∫ t in (n:ℝ)..x,buchstab (t-1)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact (buchstab_agree k (by linarith [ht.2])).symm
    rw [heq]
    field_simp

end
end WuKernel
#print axioms WuKernel.buchstab_data

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set
namespace WuKernel
noncomputable section

structure BuchstabData (W : ℝ → ℝ) : Prop where
  cont : ContinuousOn W (Ici 2)
  start : ∀ t : ℝ, 2≤t → t≤3 → W t=(1+Real.log (t-1))/t
  step : ∀ n : ℕ, 3≤n → ∀ x : ℝ, (n:ℝ)≤x → x≤n+1 →
    x*W x = n*W n + ∫ u in (n:ℝ)..x, W (u-1)

theorem buchstab_upper_of_start {W : ℝ → ℝ} (h : BuchstabData W) {C : ℝ}
    (hstart : ∀ x : ℝ, 2≤x → x≤3 → W x≤C) {t : ℝ} (ht : 2≤t) : W t ≤ C := by
  have bySegment (n : ℕ) : ∀ x : ℝ, 2≤x → x≤n+3 → W x ≤ C := by
    induction n with
    | zero =>
      intro x hl hu
      exact hstart x hl (by simpa using hu)
    | succ n ih =>
      intro x hl hu
      by_cases hprev : x ≤ n+3
      · exact ih x hl hprev
      let k := n+3
      have hk : (k:ℝ)=(n:ℝ)+3 := by simp [k]
      have hkn : 3≤k := by dsimp [k];omega
      have hx : (k:ℝ)≤x := by rw [hk]; linarith
      have hx' : x≤(k:ℝ)+1 := by rw [hk];push_cast at hu;linarith
      have hc : ContinuousOn (fun u : ℝ => W (u-1)) (uIcc (k:ℝ) x) := by
        apply h.cont.comp (continuousOn_id.sub continuousOn_const)
        intro u hu'
        rw [uIcc_of_le hx] at hu'
        change 2 ≤ u-1
        have hku := hu'.1
        have hkn' : (3:ℝ)≤k := by exact_mod_cast hkn
        linarith
      have hb : (∫ u in (k:ℝ)..x, W (u-1)) ≤ (x-k)*C := by
        calc
          _ ≤ ∫ _u in (k:ℝ)..x, C := by
            apply intervalIntegral.integral_mono_on hx hc.intervalIntegrable intervalIntegrable_const
            intro u hu'
            apply ih
            · have hk' := hu'.1
              have hkn' : (3:ℝ) ≤ k := by exact_mod_cast hkn
              linarith
            · have hh := hu'.2
              linarith [hk]
          _ = _ := by simp
      have hWk : W k ≤ C := ih _ (by rw [hk]; linarith [Nat.cast_nonneg (α:=ℝ) n]) (by rw [hk])
      have hkW := mul_le_mul_of_nonneg_left hWk (Nat.cast_nonneg (α:=ℝ) k)
      have hstep := h.step k hkn x hx hx'
      apply (le_of_mul_le_mul_left _ (by linarith : 0<x))
      linarith only [hstep,hkW,hb]
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact bySegment n t ht (by linarith)

theorem buchstab_two_thirds {W : ℝ → ℝ} (h : BuchstabData W) {t : ℝ} (ht : 2≤t) :
    W t ≤ 2/3 := by
  apply buchstab_upper_of_start h _ ht
  intro x hl hu
  rw [h.start x hl hu]
  apply (div_le_iff₀ (by linarith : 0<x)).2
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0<x-1)]

end
end WuKernel
#print axioms WuKernel.buchstab_two_thirds

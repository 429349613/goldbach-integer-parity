import IntegerParity.Buchstab.WuSimplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
namespace WuKernel
noncomputable section

def buchstabTriple (a b φ : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, ∫ y in x..b, ∫ z in y..b, W ((φ-x-y-z)/y)/(x*y^2*z)

private theorem dominated {f g : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ x∈Icc a b,0≤g x)
    (h : ∀ x∈Icc a b,f x≤g x) : (∫ x in a..b,f x) ≤ ∫ x in a..b,g x := by
  by_cases hfi : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hfi (hg.intervalIntegrable_of_Icc hab) h
  · rw [intervalIntegral.integral_undef hfi]
    exact intervalIntegral.integral_nonneg hab hpos

theorem buchstab_domain {a b φ x y z : ℝ} (ha : 0<a) (hax : a≤x) (hxy : x≤y)
    (hyz : y≤z) (hzb : z≤b) (hφ : (12/5+3)*b≤φ) :
    12/5 ≤ (φ-x-y-z)/y := by
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem buchstab_envelope {a b v φ : ℝ} (W : ℝ → ℝ) (ha : 0<a) (hab : a≤b)
    (hv : 1/a≤v) (hφ : (12/5+3)*b≤φ) (hW : ∀ u,12/5≤u → W u≤2/3) :
    buchstabTriple a b φ W ≤ v/9*(Real.log (b/a))^3 := by
  let c : ℝ := (2/3)*v
  have hb := ha.trans_le hab
  have vpos : 0<v := lt_of_lt_of_le (by positivity) hv
  have hc : 0≤c := by dsimp [c]; positivity
  have htail (x : ℝ) (hx : a≤x) (hxb : x≤b) :
      (∫ y in x..b,(1/y)*(∫ z in y..b,1/z)) = (Real.log b-Real.log x)^2/2 :=
    WuSimplex.two (ha.trans_le hx) hxb
  have hinner (x y : ℝ) (hx : a≤x) (hxy : x≤y) (hyb : y≤b) :
      (∫ z in y..b,W ((φ-x-y-z)/y)/(x*y^2*z)) ≤
        (c*(1/x)*(1/y))*(∫ z in y..b,1/z) := by
    have xp := ha.trans_le hx
    have yp := xp.trans_le hxy
    rw [←intervalIntegral.integral_const_mul]
    apply dominated hyb
    · exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun z hz => (yp.trans_le hz.1).ne'))
    · intro z hz
      have := yp.trans_le hz.1
      positivity
    · intro z hz
      have zp := yp.trans_le hz.1
      have hw := hW _ (buchstab_domain ha hx hxy hz.1 hz.2 hφ)
      have hv' : 1 ≤ v*y := by
        have hvv := (div_le_iff₀ ha).mp hv
        exact hvv.trans (mul_le_mul_of_nonneg_left (hx.trans hxy) vpos.le)
      dsimp [c]
      apply (div_le_iff₀ (mul_pos (mul_pos xp (sq_pos_of_pos yp)) zp)).mpr
      calc
        _ ≤ (2/3:ℝ) := hw
        _ ≤ (2/3)*v*y := by linarith only [hv']
        _ = _ := by field_simp
  have hmiddle (x : ℝ) (hx : a≤x) (hxb : x≤b) :
      (∫ y in x..b, ∫ z in y..b,W ((φ-x-y-z)/y)/(x*y^2*z)) ≤
      c*(1/x)*(∫ y in x..b,(1/y)*(∫ z in y..b,1/z)) := by
    have xp := ha.trans_le hx
    rw [←intervalIntegral.integral_const_mul]
    have hlog (y : ℝ) (hy : y∈Icc x b) : (∫ z in y..b,1/z) = Real.log (b/y) :=
      integral_one_div_of_pos (xp.trans_le hy.1) hb
    have hinv : ContinuousOn (fun y : ℝ => 1/y) (Icc x b) :=
      continuousOn_const.div continuousOn_id (fun y hy => (xp.trans_le hy.1).ne')
    apply dominated hxb
    · have hquot : ContinuousOn (fun y : ℝ => b/y) (Icc x b) :=
        continuousOn_const.div continuousOn_id (fun y hy => (xp.trans_le hy.1).ne')
      have hcont : ContinuousOn (fun y : ℝ => c*(1/x)*((1/y)*Real.log (b/y))) (Icc x b) :=
        continuousOn_const.mul (hinv.mul (hquot.log (fun y hy => (div_pos hb (xp.trans_le hy.1)).ne')))
      apply hcont.congr
      intro y hy
      simp only [hlog y hy]
    · intro y hy
      have yp := xp.trans_le hy.1
      have hzpos := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun z : ℝ => 1/z) hy.2
        (fun z hz => (one_div_pos.mpr (yp.trans_le hz.1)).le)
      positivity
    · intro y hy
      simpa only [mul_assoc] using hinner x y hx hy.1 hy.2
  rw [←WuSimplex.scaled (v:=v) ha hab,←intervalIntegral.integral_const_mul]
  apply dominated hab
  · have hlog : ContinuousOn (fun x : ℝ => Real.log b-Real.log x) (Icc a b) :=
      continuousOn_const.sub (fun x hx => (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt)
    have hi : ContinuousOn (fun x : ℝ => 1/x) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
    have hcont : ContinuousOn (fun x : ℝ => c*((1/x)*((Real.log b-Real.log x)^2/2))) (Icc a b) :=
      continuousOn_const.mul (hi.mul ((hlog.pow 2).div_const 2))
    apply hcont.congr
    intro x hx
    simp only [c,htail x hx.1 hx.2]
  · intro x hx
    rw [htail x hx.1 hx.2]
    have xp := ha.trans_le hx.1
    positivity
  · intro x hx
    simpa only [c,mul_assoc] using hmiddle x hx.1 hx.2

theorem wu_buchstab_triple_bound {φ : ℝ} (W : ℝ → ℝ) (hφ : 2≤φ)
    (hW : ∀ u,12/5≤u → W u≤2/3) :
    buchstabTriple (1/(347/100:ℝ)) (1/(27/10:ℝ)) φ W ≤
      (347/100:ℝ)/9*(Real.log ((347/100:ℝ)/(27/10)))^3 := by
  have h := buchstab_envelope (a:=1/(347/100:ℝ)) (b:=1/(27/10:ℝ)) (v:=347/100)
    W (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith) hW
  convert h using 1
  norm_num

end
end WuKernel
#print axioms WuKernel.wu_buchstab_triple_bound

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace RoughComplementaryProbe

noncomputable def weight (t : ℝ) := (5*t-1)/2
noncomputable def single (t : ℝ) := if t ≤ 9/20 then weight t else 0
noncomputable def paired (s : ℝ) := if s < 11/20 then weight (1-s) else 0

theorem complementary (x y : ℝ) (h : x+y=1) :
    single x + paired y = weight x := by
  unfold single paired
  by_cases hx : x ≤ 9/20
  · have hy : ¬ y < 11/20 := by linarith
    simp [hx, hy]
  · have hy : y < 11/20 := by linarith
    simp [hx, hy, show 1-y=x by linarith]

theorem triple_probe (a b c : ℝ) (h : a+b+c=1) :
    single a + single b + single c + paired (b+c) +
      paired (a+c) + paired (a+b) = 1 := by
  have ha := complementary a (b+c) (by linarith)
  have hb := complementary b (a+c) (by linarith)
  have hc := complementary c (a+b) (by linarith)
  unfold weight at ha hb hc
  linarith

theorem four_factor_long_lcm (x y z A B C : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : y ≤ C) (ha : x ≤ A) (hb : z ≤ B) :
    2*(x*y+x*z+y*z - A*z-B*y-C*x) ≤ 0 := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hc),
    mul_nonneg hz (sub_nonneg.mpr ha), mul_nonneg hy (sub_nonneg.mpr hb)]

theorem four_probe_cap (a b c d : ℝ) (h : a+b+c+d=1) :
    weight a + weight b + weight c + weight d +
      weight (1-a-b) + weight (1-a-c) + weight (1-a-d) +
      weight (1-b-c) + weight (1-b-d) + weight (1-c-d) = 5 := by
  unfold weight
  linarith

#print axioms triple_probe
#print axioms four_factor_long_lcm
#print axioms four_probe_cap

end RoughComplementaryProbe

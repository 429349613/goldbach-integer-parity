import IntegerParity.Buchstab.WuKernelComparison
import IntegerParity.Buchstab.WuPolyIntegralB
import IntegerParity.Buchstab.WuIntegralA

open MeasureTheory
namespace WuKernel
noncomputable section

def integralA : ℝ := ∫ t in (2:ℝ)..(wuV-1), Real.log (t-1)/t

def integralB : ℝ := (1/2:ℝ) * ∫ t in wuL..wuR,
  Real.log (wuV*t-1)/(t*(1-t))

theorem b_bound : (52951/1000000:ℝ) ≤ integralB :=
  polyB_bound.trans minorantB_integral_le

theorem psi_bound {I : ℝ} (hI : I ≤ wuV/9*(Real.log (wuV/wuS))^3) :
    (5009/1000000:ℝ) ≤ -integralA+integralB-I := by
  have ha : integralA ≤ (41851/1000000:ℝ) := a_bound
  linarith only [ha,b_bound,hI,remainder_bound]

theorem psi_lower {I : ℝ} (hI : I ≤ wuV/9*(Real.log (wuV/wuS))^3) :
    (1/200:ℝ) < -integralA+integralB-I :=
  lt_of_lt_of_le (by norm_num) (psi_bound hI)

theorem psi_envelope :
    (1/200:ℝ) < -integralA+integralB-wuV/9*(Real.log (wuV/wuS))^3 :=
  psi_lower le_rfl

end
end WuKernel
#print axioms WuKernel.psi_bound
#print axioms WuKernel.psi_envelope

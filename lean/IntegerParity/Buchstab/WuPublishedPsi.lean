import IntegerParity.Buchstab.WuBuchstabConstruct
import IntegerParity.Buchstab.WuBuchstabEnvelope
import IntegerParity.Buchstab.WuPsiIntegral

open Set
namespace WuKernel
noncomputable section

def publishedRemainder (W : ℝ → ℝ) : ℝ :=
  sSup ((fun φ => buchstabTriple (1/wuV) (1/wuS) φ W) '' Ici 2)

theorem publishedRemainder_le {W : ℝ → ℝ} (h : BuchstabData W) :
    publishedRemainder W ≤ wuV/9*(Real.log (wuV/wuS))^3 := by
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨φ,hφ,rfl⟩
  apply wu_buchstab_triple_bound W hφ
  intro u hu
  exact buchstab_two_thirds h (by linarith)

theorem published_psi_bound {W : ℝ → ℝ} (h : BuchstabData W) :
    (5009/1000000:ℝ) ≤ -integralA+integralB-publishedRemainder W :=
  psi_bound (publishedRemainder_le h)

theorem buchstab_psi_bound :
    (5009/1000000:ℝ) ≤ -integralA+integralB-publishedRemainder buchstab :=
  published_psi_bound buchstab_data

end
end WuKernel
#print axioms WuKernel.published_psi_bound
#print axioms WuKernel.buchstab_psi_bound

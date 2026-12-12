import Std

namespace LowerSieveLevelBudget

private def th : Rat := 7/32
private def level : Rat := 27/50
private def delta : Rat := 1/1000000
private def e : Rat := delta/1000
private def z : Rat := 7/27
private def logLower : Rat := 2*(z+z^3/3+z^5/5+z^7/7)

theorem final_constants :
    (131019/100000 : Rat) < 4*logLower/(3*level) ∧
    2*level*(4061/10000)/logLower < 827/1000 := by decide +kernel

theorem dispersion_slacks :
    e < 3*delta/4-e ∧ 8*e < 3*delta-3*delta/2-3*e ∧
    15*e < 3*delta-3*delta/4-8*e ∧
    15*e < 2*delta-(3*delta/4)*(1+2*th)-8*e := by decide +kernel

theorem support_slacks :
    (109/200 : Rat) < (1+1/10)/2 ∧
    109/200 < (1-(3/2-2*th)*(1/5))/(1+th) ∧
    109/200 < 1-((1+e/2)*th+3*(1/5))/2 ∧
    (1+1/10)/2 < ((5-4*th)-(3-4*th)/10)/(8-6*th) ∧
    (1+1/10)/2 < (5-(1+e/2)*th-3/10)/8 ∧
    (1+1/10)/2 < 1-2/10 := by decide +kernel

end LowerSieveLevelBudget

#print axioms LowerSieveLevelBudget.final_constants
#print axioms LowerSieveLevelBudget.dispersion_slacks
#print axioms LowerSieveLevelBudget.support_slacks

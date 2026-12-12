import Std

namespace RoughFifthSwitchedBudget

private def lowWidth : Rat := 87/200 - 2/5
private def highWidth : Rat := 2/3 - 13/20
private def lowUpper (w : Rat) : Rat :=
  (25/6) * ((5/2)*w^2 - (25/6)*w^3 + (125/12)*w^4)
private def highUpper (w : Rat) : Rat :=
  (9/2) * ((9/2)*w^2 + (9/2)*w^3 + (89/4)*w^4)

theorem integrated_budget :
    lowUpper lowWidth + highUpper highWidth <
      (11/250) * (2*((1/5 : Rat) + 1/375)) := by decide +kernel

theorem frozen_of_middle {M triple edge middle : Nat}
    (hpartition : triple ≤ edge + middle)
    (hedge : 250 * edge ≤ 11 * M)
    (hmiddle : 125 * middle ≤ 32 * M) : 10*triple ≤ 3*M := by omega

end RoughFifthSwitchedBudget

#print axioms RoughFifthSwitchedBudget.integrated_budget
#print axioms RoughFifthSwitchedBudget.frozen_of_middle

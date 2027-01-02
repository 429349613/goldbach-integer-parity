import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators

namespace CentralBoxPrimeMass

def gridRows (H : ℕ) := Icc (H/5) ((H-1)/3)
def gridCols (H i : ℕ) := Icc i ((H-1-i)/2)
def edge (H i : ℕ) : ℚ := (i:ℚ)/H
def gap (H : ℕ) : ℚ := 1/(H:ℚ)^3

def boxBudget (H i j : ℕ) : ℚ :=
  (1+gap H)/(1-edge H (i+1)-edge H (j+1)-gap H) *
    (((edge H (i+1)-edge H i)/(edge H i)+gap H) *
      ((edge H (j+1)-edge H j)/(edge H j)+gap H))

def roundedBudget (H i j : ℕ) : ℤ := ⌈(10^12:ℚ)*boxBudget H i j⌉

theorem budget_le_rounded (H i j : ℕ) :
    boxBudget H i j ≤ (roundedBudget H i j : ℚ)/10^12 := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact Int.le_ceil _

def roundedTotal (H : ℕ) : ℤ :=
  ∑ i ∈ gridRows H, ∑ j ∈ gridCols H i, roundedBudget H i j

theorem budgetTotal_le (H : ℕ) :
    (∑ i ∈ gridRows H, ∑ j ∈ gridCols H i, boxBudget H i j) ≤ (roundedTotal H : ℚ)/10^12 := by
  calc
    _ ≤ ∑ i ∈ gridRows H, ∑ j ∈ gridCols H i, (roundedBudget H i j : ℚ)/10^12 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => budget_le_rounded H i j
    _ = _ := by simp [roundedTotal,Finset.sum_div]

end CentralBoxPrimeMass

import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TripleSwitchingBudget

private def left (s : ℚ) := max (1/5) (2*s-1)
private def ratio (s : ℚ) := (s-left s)/left s

private def upperLog (t : ℚ) : ℚ :=
  let v := (t-1)/(t+1)
  2*(v + v^3/(3*(1-v^2)))

private def cell (i : ℕ) : ℕ :=
  let s : ℚ := i/600
  let t : ℚ := (i+1)/600
  let a := max (ratio s) (ratio t)
  let m := min (s*(1-s)) (t*(1-t))
  ⌈10000000 * upperLog a / (600*m*(2*(1/5+1/375)))⌉₊

def units (i n : ℕ) : ℕ := ((List.range n).map fun j => cell (i+j)).sum

theorem low_043 : units 240 18 = 229296 := by decide +kernel
theorem high_065 : units 390 10 = 153331 := by decide +kernel
theorem extension_low : units 251 9 = 189211 := by decide +kernel
theorem extension_high : units 390 6 = 125496 := by decide +kernel
theorem whole_high : units 360 40 = 2359541 := by decide +kernel
theorem center_half : units 300 30 = 2413736 := by decide +kernel
theorem whole_upper : units 240 160 = 10149755 := by decide +kernel
theorem core_upper : units 258 132 = 9767128 := by decide +kernel

private def lowerCell (i : ℕ) : ℕ :=
  let s : ℚ := i/600
  let t : ℚ := (i+1)/600
  let a := min (ratio s) (ratio t)
  let v := (a-1)/(a+1)
  let m := if s ≤ 1/2 ∧ 1/2 ≤ t then 1/4 else max (s*(1-s)) (t*(1-t))
  ⌊10000000 * (2*(v+v^3/3)) / (600*m*upperLog (3/2))⌋₊

def lowerUnits (i n : ℕ) : ℕ := ((List.range n).map fun j => lowerCell (i+j)).sum

theorem core_lower : lowerUnits 258 132 = 9550288 := by decide +kernel

theorem relative_budgets :
    (117/100 : ℚ) * (10149755 / 10000000) / 4 < 3/10 ∧
    (106/100 : ℚ) * (9767128 / 10000000) / 4 < 261/1000 ∧
    (9550288 / 10000000 : ℚ) / 2 > 261/1000 := by norm_num

theorem full_of_core {M L H C E : ℝ}
    (hl : L ≤ 23/1000*M) (hh : H ≤ 154/10000*M)
    (hc : C ≤ 261/1000*M) (he : E ≤ 6/10000*M) :
    L+H+C+E ≤ 3/10*M := by linarith

end TripleSwitchingBudget
#print axioms TripleSwitchingBudget.whole_high
#print axioms TripleSwitchingBudget.full_of_core

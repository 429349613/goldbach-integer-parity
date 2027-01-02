import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators
namespace HighProduct

def grid (g : ℕ) := Ico (2*g-6001) 2000

def a (i : ℕ) : ℚ := i/6000
def b (i : ℕ) : ℚ := ((i:ℚ)+1)/6000
def l (g i : ℕ) : ℚ := max (a i) (((g:ℚ)-i-1-1/1000)/6000)
def u (i : ℕ) : ℚ := (6000-(i:ℚ))/12000
def gap : ℚ := 1/100000000
def budget (g i : ℕ) : ℚ := ((b i-a i)/(a i)+gap)*((u i-l g i)/(l g i)+gap)

def upper (g i : ℕ) : ℤ := ⌈(10^10:ℚ)*budget g i⌉

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem fixed65 : (∑ i ∈ grid 3900, upper 3900 i) < 20200000 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem fixed66 : (∑ i ∈ grid 3960, upper 3960 i) < 3500000 := by decide +kernel

theorem budget_le_upper (g i : ℕ) : budget g i ≤ (upper g i:ℚ)/10^10 := by
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact Int.le_ceil _

end HighProduct

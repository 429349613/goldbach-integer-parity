import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators Classical
namespace MarkedBuchstab

theorem min_factor_split (S : Finset ℕ) (f : ℕ → ℕ) (u v : ℕ) (huv : u ≤ v) :
    (S.filter (fun n => v ≤ f n)).card +
      (∑ r ∈ Ico u v, (S.filter (fun n => f n = r)).card) =
      (S.filter (fun n => u ≤ f n)).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  let T := S.filter fun n => v ≤ f n
  let E := S.filter fun n => f n ∈ Ico u v
  have hdis : Disjoint T E := by
    refine disjoint_left.mpr ?_
    intro n hn he
    have h1 := (mem_filter.mp hn).2
    have h2 := (mem_Ico.mp (mem_filter.mp he).2).2
    omega
  have heq : T ∪ E = S.filter (fun n => u ≤ f n) := by
    ext n
    simp only [T,E,mem_union,mem_filter,mem_Ico]
    by_cases h : n ∈ S
    · simp only [h,true_and]
      omega
    · simp [h]
  change T.card + E.card = _
  rw [←card_union_of_disjoint hdis,heq]

theorem total_cap (ν a b c : ℝ) (ha : a ≤ ν)
    (h2 : 2*ν+b+2*c ≤ 1)
    (h3 : (7/32:ℝ)+ν+a+5*b+2*c ≤ 2) :
    a+b+c ≤ 153/256 := by linarith

theorem positive_row_threshold_impossible (ν a b c β : ℝ) (ha : a ≤ ν)
    (h2 : 2*ν+b+2*c ≤ 1) (h3 : (7/32:ℝ)+ν+a+5*b+2*c ≤ 2)
    (hβ : 1/5 ≤ β) : a+b+c < 3*β := by
  have := total_cap ν a b c ha h2 h3
  linarith

end MarkedBuchstab
#print axioms MarkedBuchstab.min_factor_split
#print axioms MarkedBuchstab.positive_row_threshold_impossible

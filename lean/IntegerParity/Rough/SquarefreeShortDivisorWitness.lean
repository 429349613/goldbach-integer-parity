-- Re-instantiation of lean/IntegerParity/Rough/ShortDivisorWitness.lean (ef34544) with new data; new data in the same proof pattern.
import IntegerParity.Rough.FiniteLayers

open Finset ArithmeticFunction

namespace FifthRoughLayers.SquarefreeShortDivisorWitness

def left : Finset ℕ := {385,389,397}
def right : Finset ℕ := {407,413,415}

theorem supports_are_distinct : Disjoint left right ∧ left.card=3 ∧ right.card=3 := by
  decide +kernel

theorem genuine_candidates : ∀ m ∈ left ∪ right,
    45*846 < 100*m ∧ 2*m<846 ∧ 846-m ∈ carrier 846 := by
  intro m hm
  simp only [left,right,mem_union,mem_insert,mem_singleton] at hm
  rcases hm with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
    simp only [carrier, mem_filter, mem_range] <;> decide +kernel

theorem all_short_counts : ∀ d : Fin 30,
    (left.filter (fun m => d.val ∣ m)).card = (right.filter (fun m => d.val ∣ m)).card := by
  decide +kernel

theorem same_short_counts {d : ℕ} (hd : d^2≤846) :
    (left.filter (fun m => d ∣ m)).card = (right.filter (fun m => d ∣ m)).card := by
  have hu : d < 30 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  exact all_short_counts ⟨d,hu⟩

theorem weighted_counts {R : Type*} [AddCommMonoid R] (w : ℕ → R) :
    (∑ d ∈ range 30, (left.filter (fun m => d ∣ m)).card • w d) =
      ∑ d ∈ range 30, (right.filter (fun m => d ∣ m)).card • w d := by
  apply sum_congr rfl
  intro d hd
  rw [all_short_counts ⟨d, mem_range.mp hd⟩]

def band (m : ℕ) := m.primeFactors.filter (fun r => m^9 < r^20 ∧ r^2 < m)

theorem band_empty : ∀ m ∈ left ∪ right, band m=∅ := by
  intro m hm
  simp only [left,right,mem_union,mem_insert,mem_singleton] at hm
  rcases hm with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel

theorem triple_counts :
    (left.filter (fun m => cardFactors m=3)).card=1 ∧
    (right.filter (fun m => cardFactors m=3)).card=0 := by decide +kernel

theorem opposite_sides :
    3*left.card < 10*(left.filter (fun m => cardFactors m=3)).card ∧
    10*(right.filter (fun m => cardFactors m=3)).card ≤ 3*right.card := by
  rw [triple_counts.1, triple_counts.2, supports_are_distinct.2.1, supports_are_distinct.2.2]
  decide

theorem squarefree_and_primes :
    (∀ m ∈ left ∪ right, m.primeFactorsList.Nodup) ∧
    (left.filter Nat.Prime).card = 2 ∧ (right.filter Nat.Prime).card = 0 := by
  decide +kernel


end FifthRoughLayers.SquarefreeShortDivisorWitness

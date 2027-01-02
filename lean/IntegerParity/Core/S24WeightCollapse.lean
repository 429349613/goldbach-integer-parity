import IntegerParity.Obstructions.LocalCertificates

/-!
# S24: weights on a fixed prime row

The first coordinate runs over genuine primes p ≤ N. The window W may include
an arbitrary prime weight. No restriction is put on the complementary
coordinate x = N - p when forming the row. All identities are finite.
-/

open Finset GoldbachG6

namespace IntegerParity.Core.S24WeightCollapse

noncomputable section

def source (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

def wMinus (p x : ℕ) : ℝ := 1 - lamR p * lamR x
def wPlus (_p x : ℕ) : ℝ := 1 + lamR x
def wEvil (p x : ℕ) : ℝ := (1 + primeInd p * lamR x) * (1 + lamR p * primeInd x)
def wDel (p x : ℕ) : ℝ := 1 - primeInd p * primeInd x

/-- F is a test on the complement. The unweighted edge function is 1. -/
def observe (N : ℕ) (W F : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ source N, W p * F (N - p) * w p (N - p)

/-- Ordered representation mass, including a prime midpoint once when present. -/
def repMass (N : ℕ) (W : ℕ → ℝ) : ℝ := observe N W primeInd 1

theorem prime_row {p : ℕ} (hp : p.Prime) (x : ℕ) :
    wMinus p x = wPlus p x ∧ wPlus p x = wEvil p x := by
  by_cases hx : x.Prime
  · simp [wMinus, wPlus, wEvil, primeInd, hp, hx, lamR_prime hp, lamR_prime hx]
  · simp [wMinus, wPlus, wEvil, primeInd, hp, hx, lamR_prime hp]

/-- The reverse unary sign is a separate control on genuine prime pairs. -/
theorem prime_pair {p x : ℕ} (hp : p.Prime) (hx : x.Prime) :
    wMinus p x = 0 ∧ wPlus p x = 0 ∧ wEvil p x = 0 ∧ wDel p x = 0 ∧
      1 - lamR x = 2 := by
  norm_num [wMinus, wPlus, wEvil, wDel, primeInd, hp, hx, lamR_prime hp, lamR_prime hx]

theorem weighted_collapse (N : ℕ) (W F : ℕ → ℝ) :
    observe N W F wMinus = observe N W F wPlus ∧
    observe N W F wPlus = observe N W F wEvil := by
  constructor
  · exact sum_congr rfl fun p hp =>
      congrArg (_ * ·) (prime_row (mem_filter.mp hp).2 (N - p)).1
  · exact sum_congr rfl fun p hp =>
      congrArg (_ * ·) (prime_row (mem_filter.mp hp).2 (N - p)).2

/-- All three tests suppress genuine representations. The reverse unary sign
instead records twice the original mass, including in the zero-mass case. -/
theorem representation_tests (N : ℕ) (W : ℕ → ℝ) :
    observe N W primeInd wMinus = 0 ∧ observe N W primeInd wPlus = 0 ∧
    observe N W primeInd wEvil = 0 ∧
    observe N W primeInd (fun _ x => 1 - lamR x) = 2 * repMass N W := by
  obtain ⟨hm, he⟩ := weighted_collapse N W primeInd
  have hz : observe N W primeInd wPlus = 0 := by
    refine sum_eq_zero fun p _ => ?_
    by_cases hx : (N - p).Prime
    · simp [wPlus, lamR_prime hx]
    · simp [primeInd, hx]
  refine ⟨hm.trans hz, hz, he.symm.trans hz, ?_⟩
  unfold repMass observe
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hx : (N - p).Prime
  · simp only [lamR_prime hx, Pi.one_apply]
    ring
  · simp [primeInd, hx]

/-- The entire loss of a linear test is its contribution on successful pairs. -/
theorem deletion_defect (N : ℕ) (W F : ℕ → ℝ) :
    observe N W F 1 - observe N W F wDel = observe N W (fun x => F x * primeInd x) 1 := by
  unfold observe
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases hx : (N - p).Prime <;> simp [wDel, primeInd, (mem_filter.mp hp).2, hx]

theorem deleted_representation_mass (N : ℕ) (W : ℕ → ℝ) :
    observe N W primeInd wDel = 0 := by
  refine sum_eq_zero fun p hp => ?_
  by_cases hx : (N - p).Prime <;> simp [wDel, primeInd, (mem_filter.mp hp).2, hx]

/-- Nonnegativity rules out cancellation of contributions from different prime pairs. -/
theorem zero_mass_iff {N : ℕ} {W : ℕ → ℝ} (hW : ∀ p ∈ source N, 0 ≤ W p) :
    repMass N W = 0 ↔ ∀ p ∈ source N, (N - p).Prime → W p = 0 := by
  have hn (p : ℕ) (hp : p ∈ source N) : 0 ≤ W p * primeInd (N - p) * (1 : ℕ → ℕ → ℝ) p (N - p) := by
    by_cases hx : (N - p).Prime <;> simp [primeInd, hx, hW p hp]
  unfold repMass observe
  rw [sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h p hp hx
    simpa [primeInd, hx] using h p hp
  · intro h p hp
    by_cases hx : (N - p).Prime
    · simp [h p hp hx]
    · simp [primeInd, hx]

theorem deletion_invisible_iff {N : ℕ} {W : ℕ → ℝ} (hW : ∀ p ∈ source N, 0 ≤ W p) :
    (∀ F, observe N W F wDel = observe N W F 1) ↔ repMass N W = 0 := by
  constructor
  · exact fun h => (h primeInd).symm.trans (deleted_representation_mass N W)
  · intro h F
    refine sum_congr rfl fun p hp => ?_
    by_cases hx : (N - p).Prime
    · simp [(zero_mass_iff hW).mp h p hp hx]
    · simp [wDel, primeInd, hx]

/-- This includes each rough composite rank bin, even when prime powers occur. -/
theorem composite_numerator_unchanged {F : ℕ → ℝ}
    (hF : ∀ x, x.Prime → F x = 0) (N : ℕ) (W : ℕ → ℝ) :
    observe N W F wDel = observe N W F 1 := by
  refine sum_congr rfl fun p _ => ?_
  by_cases hx : (N - p).Prime
  · simp [hF _ hx]
  · simp [wDel, primeInd, hx]

/-- The S24 even-rank numerator is supported on at least two distinct prime factors. -/
theorem rank_numerator_unchanged {F : ℕ → ℝ}
    (hsupp : ∀ x, F x ≠ 0 → 2 ≤ x.primeFactors.card) (N : ℕ) (W : ℕ → ℝ) :
    observe N W F wDel = observe N W F 1 := by
  apply composite_numerator_unchanged
  intro x hx
  by_contra h
  simpa [hx.primeFactors] using hsupp x h

theorem deleted_denominator (N : ℕ) (W : ℕ → ℝ) :
    observe N W 1 wDel = observe N W 1 1 - repMass N W := by
  have h : observe N W 1 1 - observe N W 1 wDel = repMass N W := by
    simpa [repMass] using deletion_defect N W 1
  linarith

/-- If one changes the normalizer too, the sign is determined by numerator times lost mass.
Both denominators must be strictly positive. -/
theorem renormalization_iff {N : ℕ} {W F : ℕ → ℝ}
    (hF : observe N W F wDel = observe N W F 1)
    (hD : 0 < observe N W 1 1) (hD' : 0 < observe N W 1 wDel) :
    observe N W F 1 / observe N W 1 1 < observe N W F wDel / observe N W 1 wDel ↔
      0 < observe N W F 1 * repMass N W := by
  rw [div_lt_div_iff₀ hD hD', hF, deleted_denominator, mul_sub]
  constructor <;> intro h <;> linarith

end

end IntegerParity.Core.S24WeightCollapse

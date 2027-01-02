import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace HeavyCoinLowerBound

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

section AbstractBounds
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem dominating_coin_lower_bound
    (b x : ι → ℝ) (j₀ : ι)
    (hx0 : |x j₀| = 1)
    (hx : ∀ j, j ≠ j₀ → |x j| ≤ 1) :
    |b j₀| - ∑ j ∈ Finset.univ.erase j₀, |b j| ≤ |∑ j, x j * b j| := by
  have hsplit : ∑ j, x j * b j = x j₀ * b j₀ + ∑ j ∈ Finset.univ.erase j₀, x j * b j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rw [hsplit]
  have htri : |x j₀ * b j₀| - |∑ j ∈ Finset.univ.erase j₀, x j * b j|
      ≤ |x j₀ * b j₀ + ∑ j ∈ Finset.univ.erase j₀, x j * b j| := by
    have h := abs_add_le (x j₀ * b j₀ + ∑ j ∈ Finset.univ.erase j₀, x j * b j)
      (-(∑ j ∈ Finset.univ.erase j₀, x j * b j))
    rw [add_neg_cancel_right, abs_neg] at h
    linarith
  have hlead : |x j₀ * b j₀| = |b j₀| := by
    rw [abs_mul, hx0, one_mul]
  have htail : |∑ j ∈ Finset.univ.erase j₀, x j * b j|
      ≤ ∑ j ∈ Finset.univ.erase j₀, |b j| := by
    calc |∑ j ∈ Finset.univ.erase j₀, x j * b j|
        ≤ ∑ j ∈ Finset.univ.erase j₀, |x j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, |b j| := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          rw [abs_mul]
          calc |x j| * |b j| ≤ 1 * |b j| :=
                mul_le_mul_of_nonneg_right (hx j hne) (abs_nonneg _)
            _ = |b j| := one_mul _
  linarith

theorem dominating_coin_sgn_lower_bound
    (b : ι → ℝ) (j₀ : ι) (ε : ι → Bool) :
    |b j₀| - ∑ j ∈ Finset.univ.erase j₀, |b j| ≤ |∑ j, sgn (ε j) * b j| :=
  dominating_coin_lower_bound b (fun j => sgn (ε j)) j₀ (abs_sgn (ε j₀))
    (fun j _ => le_of_eq (abs_sgn (ε j)))

theorem dual_cert_sup_lower_bound
    (B : κ → ι → ℝ) (y : κ → ℝ) (x : ι → ℝ) (j₀ : ι) (M : ℝ)
    (hM : 0 ≤ M)
    (hy : ∑ r, |y r| ≤ 1)
    (hbound : ∀ r, |∑ j, B r j * x j| ≤ M)
    (hx0 : |x j₀| = 1)
    (hx : ∀ j, j ≠ j₀ → |x j| ≤ 1) :
    |∑ r, y r * B r j₀| - ∑ j ∈ Finset.univ.erase j₀, |∑ r, y r * B r j| ≤ M := by
  let b : ι → ℝ := fun j => ∑ r, y r * B r j
  have h1 : |b j₀| - ∑ j ∈ Finset.univ.erase j₀, |b j| ≤ |∑ j, x j * b j| :=
    dominating_coin_lower_bound b x j₀ hx0 hx
  have hswap : ∑ j, x j * b j = ∑ r, y r * (∑ j, B r j * x j) := by
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h2 : |∑ j, x j * b j| ≤ M := by
    rw [hswap]
    calc |∑ r, y r * (∑ j, B r j * x j)|
        ≤ ∑ r, |y r * (∑ j, B r j * x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, |y r| * M := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound r) (abs_nonneg _)
      _ = (∑ r, |y r|) * M := by rw [← Finset.sum_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hy hM
      _ = M := one_mul M
  exact le_trans h1 h2

theorem quadratic_dominating_coin_lower_bound
    (b : ι → ℝ) (Q : ι → ι → ℝ) (j₀ : ι) (ε : ι → Bool) :
    |b j₀| - ∑ j ∈ Finset.univ.erase j₀, |b j| - ∑ j, ∑ k, |Q j k|
      ≤ |(∑ j, sgn (ε j) * b j) + ∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k| := by
  have hlin := dominating_coin_sgn_lower_bound b j₀ ε
  have hquad : |∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k| ≤ ∑ j, ∑ k, |Q j k| := by
    calc |∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k|
        ≤ ∑ j, |∑ k, sgn (ε j) * sgn (ε k) * Q j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ∑ k, |sgn (ε j) * sgn (ε k) * Q j k| :=
          Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ j, ∑ k, |Q j k| := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
  have htri : |∑ j, sgn (ε j) * b j| - |∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k|
      ≤ |(∑ j, sgn (ε j) * b j) + ∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k| := by
    have h := abs_sub_abs_le_abs_sub
      (∑ j, sgn (ε j) * b j) (-(∑ j, ∑ k, sgn (ε j) * sgn (ε k) * Q j k))
    simpa [abs_neg, sub_neg_eq_add] using h
  linarith

end AbstractBounds

lemma chen_q_not_goldbach {N p₁ p₂ q : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (heq : p₁ * p₂ + q = N) :
    ¬ Nat.Prime (N - q) := by
  have hsub : N - q = p₁ * p₂ := by omega
  rw [hsub]
  exact Nat.not_prime_mul (Nat.Prime.ne_one hp₁) (Nat.Prime.ne_one hp₂)

def primePool (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => Nat.Prime p ∧ Nat.Coprime p N)

def goldbachLeft (N : ℕ) : Finset ℕ :=
  (primePool N).filter (fun p => 2 * p < N ∧ N - p ∈ primePool N)

def goldbachSet (N : ℕ) : Finset ℕ :=
  (primePool N).filter (fun p => N - p ∈ primePool N)

def chenPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((primePool N) ×ˢ (primePool N)).filter (fun x => x.1 * x.2 < N ∧ N - x.1 * x.2 ∈ primePool N)

def chenSelf (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ x ∈ chenPairs N, u x.1 * u x.2 * u (N - x.1 * x.2)

def chenDeg (N p : ℕ) : ℕ :=
  ((chenPairs N).filter (fun x => x.1 = p)).card +
  ((chenPairs N).filter (fun x => x.2 = p)).card

def chenQuadCard (N : ℕ) : ℕ :=
  ((chenPairs N).filter (fun x => x.1 ∈ goldbachSet N ∧ x.2 ∈ goldbachSet N)).card

theorem chen_self_dev_eq (N : ℕ) (hmid : ¬ Nat.Prime (N / 2))
    (s : ℕ → ℝ)
    (hs0 : ∀ n, n ∉ goldbachSet N → s n = 0)
    (hsym : ∀ p ∈ goldbachLeft N, s (N - p) = - s p) :
    chenSelf N (fun n => 1 + s n) - chenSelf N (fun _ => 1)
      = (∑ p ∈ goldbachLeft N, s p * ((chenDeg N p : ℝ) - (chenDeg N (N - p) : ℝ)))
        + ∑ x ∈ (chenPairs N).filter (fun x => x.1 ∈ goldbachSet N ∧ x.2 ∈ goldbachSet N),
            s x.1 * s x.2 := by
  have hq0 : ∀ x ∈ chenPairs N, s (N - x.1 * x.2) = 0 := by
    intro x hx
    apply hs0
    intro hmem
    have hxf := (Finset.mem_filter.mp hx)
    have hp1 : Nat.Prime x.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).2.1
    have hp2 : Nat.Prime x.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).2).2.1
    have hlt : x.1 * x.2 < N := hxf.2.1
    have hqG := (Finset.mem_filter.mp hmem).2
    have hqp : Nat.Prime (N - (N - x.1 * x.2)) := (Finset.mem_filter.mp hqG).2.1
    have hnot := chen_q_not_goldbach hp1 hp2 (by omega : x.1 * x.2 + (N - x.1 * x.2) = N)
    exact hnot hqp

  have hexp : chenSelf N (fun n => 1 + s n) - chenSelf N (fun _ => 1)
      = (∑ x ∈ chenPairs N, s x.1) + (∑ x ∈ chenPairs N, s x.2)
        + ∑ x ∈ chenPairs N, s x.1 * s x.2 := by
    unfold chenSelf
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    dsimp only
    rw [hq0 x hx]; ring
  rw [hexp]

  have hgrp1 : ∑ x ∈ chenPairs N, s x.1
      = ∑ p ∈ primePool N, s p * (((chenPairs N).filter (fun x => x.1 = p)).card : ℝ) := by
    have hmaps : ∀ x ∈ chenPairs N, x.1 ∈ primePool N := fun x hx =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun x => s x.1)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    simp [mul_comm]
  have hgrp2 : ∑ x ∈ chenPairs N, s x.2
      = ∑ p ∈ primePool N, s p * (((chenPairs N).filter (fun x => x.2 = p)).card : ℝ) := by
    have hmaps : ∀ x ∈ chenPairs N, x.2 ∈ primePool N := fun x hx =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun x => s x.2)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    simp [mul_comm]
  have hlin_pool : (∑ x ∈ chenPairs N, s x.1) + (∑ x ∈ chenPairs N, s x.2)
      = ∑ p ∈ goldbachSet N, s p * (chenDeg N p : ℝ) := by
    rw [hgrp1, hgrp2, ← Finset.sum_add_distrib]
    have hcomb : ∑ p ∈ primePool N,
          (s p * (((chenPairs N).filter (fun x => x.1 = p)).card : ℝ)
          + s p * (((chenPairs N).filter (fun x => x.2 = p)).card : ℝ))
        = ∑ p ∈ primePool N, s p * (chenDeg N p : ℝ) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      unfold chenDeg; push_cast; ring
    rw [hcomb]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
    rw [hs0 p hp, zero_mul]

  have hGsplit : goldbachSet N = goldbachLeft N ∪ (goldbachLeft N).image (fun p => N - p) := by
    ext p
    simp only [goldbachSet, goldbachLeft, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hpP, hqP⟩
      have hp_lt : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
      have hne_half : 2 * p ≠ N := by
        intro heq
        have hpr : Nat.Prime p := (Finset.mem_filter.mp hpP).2.1
        have hpeq : p = N / 2 := by omega
        rw [hpeq] at hpr
        exact hmid hpr
      by_cases hlt : 2 * p < N
      · exact Or.inl ⟨hpP, hlt, hqP⟩
      · right
        refine ⟨N - p, ⟨hqP, by omega, by rwa [Nat.sub_sub_self (le_of_lt hp_lt)]⟩,
          Nat.sub_sub_self (le_of_lt hp_lt)⟩
    · rintro (⟨hpP, _, hqP⟩ | ⟨y, ⟨hyP, hylt, hyqP⟩, rfl⟩)
      · exact ⟨hpP, hqP⟩
      · have hyltN : y < N := Finset.mem_range.mp (Finset.mem_filter.mp hyP).1
        exact ⟨hyqP, by rwa [Nat.sub_sub_self (le_of_lt hyltN)]⟩
  have hdisj : Disjoint (goldbachLeft N) ((goldbachLeft N).image (fun p => N - p)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
    have h1 := (Finset.mem_filter.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hy).2.1
    omega
  have hinj : Set.InjOn (fun p => N - p) (goldbachLeft N : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    simp only at hxy; omega
  have hlin_merged : ∑ p ∈ goldbachSet N, s p * (chenDeg N p : ℝ)
      = ∑ p ∈ goldbachLeft N, s p * ((chenDeg N p : ℝ) - (chenDeg N (N - p) : ℝ)) := by
    rw [hGsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [hsym p hp]; ring

  have hquad_filt : ∑ x ∈ chenPairs N, s x.1 * s x.2
      = ∑ x ∈ (chenPairs N).filter (fun x => x.1 ∈ goldbachSet N ∧ x.2 ∈ goldbachSet N),
          s x.1 * s x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hnot => ?_)
    have hneg : ¬ (x.1 ∈ goldbachSet N ∧ x.2 ∈ goldbachSet N) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
    by_cases h1 : x.1 ∈ goldbachSet N
    · have h2 : x.2 ∉ goldbachSet N := fun h2 => hneg ⟨h1, h2⟩
      rw [hs0 x.2 h2, mul_zero]
    · rw [hs0 x.1 h1, zero_mul]
  rw [hlin_pool, hlin_merged, hquad_filt]

theorem chen_self_dominating_lower_bound (N : ℕ) (hmid : ¬ Nat.Prime (N / 2))
    (p₀ : ℕ) (hp₀ : p₀ ∈ goldbachLeft N)
    (s : ℕ → ℝ)
    (hs0 : ∀ n, n ∉ goldbachSet N → s n = 0)
    (hsym : ∀ p ∈ goldbachLeft N, s (N - p) = - s p)
    (hsabs : ∀ p ∈ goldbachSet N, |s p| = 1) :
    |((chenDeg N p₀ : ℝ) - (chenDeg N (N - p₀) : ℝ))|
      - (∑ p ∈ (goldbachLeft N).erase p₀, |((chenDeg N p : ℝ) - (chenDeg N (N - p) : ℝ))|)
      - (chenQuadCard N : ℝ)
      ≤ |chenSelf N (fun n => 1 + s n) - chenSelf N (fun _ => 1)| := by
  rw [chen_self_dev_eq N hmid s hs0 hsym]
  set L := goldbachLeft N
  set b : ℕ → ℝ := fun p => (chenDeg N p : ℝ) - (chenDeg N (N - p) : ℝ)
  set Qset := (chenPairs N).filter (fun x => x.1 ∈ goldbachSet N ∧ x.2 ∈ goldbachSet N)
  have hp₀G : p₀ ∈ goldbachSet N := by
    have h := Finset.mem_filter.mp hp₀
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  have hlin : |b p₀| - ∑ p ∈ L.erase p₀, |b p| ≤ |∑ p ∈ L, s p * b p| := by
    rw [← Finset.add_sum_erase _ _ hp₀]
    have htri : |s p₀ * b p₀| - |∑ p ∈ L.erase p₀, s p * b p|
        ≤ |s p₀ * b p₀ + ∑ p ∈ L.erase p₀, s p * b p| := by
      have h := abs_sub_abs_le_abs_sub (s p₀ * b p₀) (-(∑ p ∈ L.erase p₀, s p * b p))
      simpa [abs_neg, sub_neg_eq_add] using h
    have hlead : |s p₀ * b p₀| = |b p₀| := by
      rw [abs_mul, hsabs p₀ hp₀G, one_mul]
    have htail : |∑ p ∈ L.erase p₀, s p * b p| ≤ ∑ p ∈ L.erase p₀, |b p| := by
      calc |∑ p ∈ L.erase p₀, s p * b p|
          ≤ ∑ p ∈ L.erase p₀, |s p * b p| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ L.erase p₀, |b p| := by
            refine Finset.sum_congr rfl (fun p hp => ?_)
            have hpL : p ∈ L := (Finset.mem_erase.mp hp).2
            have hpG : p ∈ goldbachSet N := by
              have h := Finset.mem_filter.mp hpL
              exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
            rw [abs_mul, hsabs p hpG, one_mul]
    linarith
  have hquad : |∑ x ∈ Qset, s x.1 * s x.2| ≤ (chenQuadCard N : ℝ) := by
    unfold chenQuadCard
    calc |∑ x ∈ Qset, s x.1 * s x.2|
        ≤ ∑ x ∈ Qset, |s x.1 * s x.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ Qset, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hmem := (Finset.mem_filter.mp hx).2
          rw [abs_mul, hsabs x.1 hmem.1, hsabs x.2 hmem.2, one_mul]
      _ = (Qset.card : ℝ) := by simp
  have htri2 : |∑ p ∈ L, s p * b p| - |∑ x ∈ Qset, s x.1 * s x.2|
      ≤ |(∑ p ∈ L, s p * b p) + ∑ x ∈ Qset, s x.1 * s x.2| := by
    have h := abs_sub_abs_le_abs_sub (∑ p ∈ L, s p * b p) (-(∑ x ∈ Qset, s x.1 * s x.2))
    simpa [abs_neg, sub_neg_eq_add] using h
  linarith

def intMargin (N p₀ : ℕ) : ℤ :=
  |(chenDeg N p₀ : ℤ) - (chenDeg N (N - p₀) : ℤ)|
    - (∑ p ∈ (goldbachLeft N).erase p₀, |(chenDeg N p : ℤ) - (chenDeg N (N - p) : ℤ)|)
    - (chenQuadCard N : ℤ)

lemma intMargin_cast (N p₀ : ℕ) :
    (intMargin N p₀ : ℝ)
      = |((chenDeg N p₀ : ℝ) - (chenDeg N (N - p₀) : ℝ))|
        - (∑ p ∈ (goldbachLeft N).erase p₀, |((chenDeg N p : ℝ) - (chenDeg N (N - p) : ℝ))|)
        - (chenQuadCard N : ℝ) := by
  unfold intMargin
  push_cast
  rfl

theorem chen_self_16_no_balancing
    (s : ℕ → ℝ)
    (hs0 : ∀ n, n ∉ goldbachSet 16 → s n = 0)
    (hsym : ∀ p ∈ goldbachLeft 16, s (16 - p) = - s p)
    (hsabs : ∀ p ∈ goldbachSet 16, |s p| = 1) :
    (1 : ℝ) ≤ |chenSelf 16 (fun n => 1 + s n) - chenSelf 16 (fun _ => 1)| := by
  have hmid : ¬ Nat.Prime (16 / 2) := by decide
  have hp₀ : 3 ∈ goldbachLeft 16 := by decide
  have hm : intMargin 16 3 = 1 := by decide
  have h := chen_self_dominating_lower_bound 16 hmid 3 hp₀ s hs0 hsym hsabs
  rw [← intMargin_cast 16 3, hm] at h
  simpa using h

theorem chen_self_32_no_balancing
    (s : ℕ → ℝ)
    (hs0 : ∀ n, n ∉ goldbachSet 32 → s n = 0)
    (hsym : ∀ p ∈ goldbachLeft 32, s (32 - p) = - s p)
    (hsabs : ∀ p ∈ goldbachSet 32, |s p| = 1) :
    (5 : ℝ) ≤ |chenSelf 32 (fun n => 1 + s n) - chenSelf 32 (fun _ => 1)| := by
  have hmid : ¬ Nat.Prime (32 / 2) := by decide
  have hp₀ : 3 ∈ goldbachLeft 32 := by decide
  have hm : intMargin 32 3 = 5 := by decide
  have h := chen_self_dominating_lower_bound 32 hmid 3 hp₀ s hs0 hsym hsabs
  rw [← intMargin_cast 32 3, hm] at h
  simpa using h

end HeavyCoinLowerBound

#print axioms HeavyCoinLowerBound.dominating_coin_lower_bound
#print axioms HeavyCoinLowerBound.dual_cert_sup_lower_bound
#print axioms HeavyCoinLowerBound.quadratic_dominating_coin_lower_bound
#print axioms HeavyCoinLowerBound.chen_self_dev_eq
#print axioms HeavyCoinLowerBound.chen_self_dominating_lower_bound
#print axioms HeavyCoinLowerBound.chen_self_16_no_balancing
#print axioms HeavyCoinLowerBound.chen_self_32_no_balancing

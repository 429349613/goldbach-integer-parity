import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# SV-89. Exact ASDA double tails

See A1–A3 of the chapter on extremal factors. The natural cutoff D can be
the floor of any real cutoff. The real function f, evaluated at a prime,
can be any weight, including a normalized log power. The finite identities
hold for unequal weights and an asymmetric test function. No prime-pair
estimate or analytic error term is imported.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace SV89.ASDA

noncomputable section

/-- Largest prime divisor, with the convention P⁺(1) = 1. -/
def pPlus (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

/-- The signed high-divisor tail, with the minus sign included. -/
def tail (D : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with D < d, ((-μ d : ℤ) : ℝ) * f (pPlus d)

/-- Coefficient c_D(p,k). The strict product test avoids rounded division. -/
def coeff (D p k : ℕ) : ℤ :=
  ∑ e ∈ k.divisors with D < p * e ∧ pPlus e < p, μ e

private theorem top_mem {d : ℕ} (hd : 1 < d) : pPlus d ∈ d.primeFactors := by
  have h := Nat.nonempty_primeFactors.mpr hd
  rw [pPlus, dite_eq_left h]
  exact max'_mem _ _

private theorem le_top {q d : ℕ} (hq : q ∈ d.primeFactors) : q ≤ pPlus d := by
  rw [pPlus, dite_eq_left (show d.primeFactors.Nonempty from ⟨q, hq⟩)]
  exact le_max' _ _ hq

private theorem lt_top_bound {p d : ℕ} (hp : p.Prime)
    (h : ∀ q ∈ d.primeFactors, q < p) : pPlus d < p := by
  unfold pPlus
  split
  · exact h _ (max'_mem _ _)
  · exact hp.one_lt

private theorem top_mul {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hlt : pPlus e < p) : pPlus (p * e) = p := by
  have hm := hp.mem_primeFactors (dvd_mul_right p e) (Nat.mul_ne_zero hp.ne_zero he)
  have hn : (p * e).primeFactors.Nonempty := ⟨p, hm⟩
  rw [pPlus, dite_eq_left hn]
  apply (max'_eq_iff _ _ _).mpr
  refine ⟨hm, ?_⟩
  intro q hq
  rw [Nat.primeFactors_mul hp.ne_zero he, hp.primeFactors, mem_union, mem_singleton] at hq
  rcases hq with rfl | hq
  · exact le_refl _
  · exact (le_top hq).trans hlt.le

/-- Reindex all nonzero terms with largest prime p by d = p e.
A repeated p cannot survive, by squarefreeness of the actual Möbius support. -/
theorem largest_prime_fiber {D p : ℕ} (hD : 1 ≤ D) (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ ((p * k).divisors.filter fun d => D < d) with pPlus d = p, -μ d) =
      coeff D p k := by
  symm
  unfold coeff
  refine sum_bij_ne_zero (fun e _ _ => p * e) ?_ ?_ ?_ ?_
  · intro e he _
    obtain ⟨hem, hprod, hlt⟩ := mem_filter.mp he
    obtain ⟨hed, hk⟩ := Nat.mem_divisors.mp hem
    have hd := (Nat.mul_dvd_mul_iff_left hp.pos).mpr hed
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, Nat.mul_ne_zero hp.ne_zero hk⟩, hprod⟩,
      top_mul hp (Nat.pos_of_mem_divisors hem).ne' hlt⟩
  · intro e _ _ e' _ _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro d hd hneg
    obtain ⟨hd', htop⟩ := mem_filter.mp hd
    obtain ⟨hdm, hgt⟩ := mem_filter.mp hd'
    have hmem := top_mem (lt_of_le_of_lt hD hgt)
    rw [htop] at hmem
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_primeFactors hmem
    have hμ : μ (p * e) ≠ 0 := neg_ne_zero.mp hneg
    have hcop := Nat.coprime_of_squarefree_mul (moebius_ne_zero_iff_squarefree.mp hμ)
    have hnot := hp.coprime_iff_not_dvd.mp hcop
    have hpos := (Nat.pos_of_mem_divisors hdm).ne'
    have hlt : pPlus e < p := by
      apply lt_top_bound hp
      intro q hq
      have hq' := Nat.primeFactors_mono (dvd_mul_left e p) hpos hq
      have hle := le_top hq'
      rw [htop] at hle
      exact lt_of_le_of_ne hle (fun heq => hnot (heq ▸ Nat.dvd_of_mem_primeFactors hq))
    obtain ⟨hdiv, hpk⟩ := Nat.mem_divisors.mp hdm
    have hem := Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv,
      right_ne_zero_of_mul hpk⟩
    have heμ : μ e ≠ 0 := by
      intro hz
      apply hμ
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, hz, mul_zero]
    exact ⟨e, mem_filter.mpr ⟨hem, hgt, hlt⟩, heμ, rfl⟩
  · intro e he _
    obtain ⟨hem, _, hlt⟩ := mem_filter.mp he
    have hcop : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr fun h =>
      (not_le.mpr hlt) (le_top (hp.mem_primeFactors h (Nat.pos_of_mem_divisors hem).ne'))
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp,
      neg_one_mul, neg_neg]

/-- Exact reassembly of the signed divisor sum as prime/cofactor fibers. -/
theorem regroup_tail {D : ℕ} (hD : 1 ≤ D) (f : ℕ → ℝ) (n : ℕ) :
    tail D f n = ∑ p ∈ n.primeFactors, (coeff D p (n / p) : ℝ) * f p := by
  have hm : ∀ d ∈ n.divisors.filter (fun d => D < d), pPlus d ∈ n.primeFactors := by
    intro d hd
    obtain ⟨hd', hgt⟩ := mem_filter.mp hd
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd'
    exact Nat.primeFactors_mono hdn hn (top_mem (lt_of_le_of_lt hD hgt))
  unfold tail
  rw [← sum_fiberwise_of_maps_to hm (fun d => ((-μ d : ℤ) : ℝ) * f (pPlus d))]
  apply sum_congr rfl
  intro p hp
  have h := largest_prime_fiber hD (Nat.prime_of_mem_primeFactors hp) (n / p)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h
  rw [← h, Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

/-- Above D the full cofactor sum cancels for every 1 < k < p.
The statement does not assert cancellation for individual divisor slices. -/
theorem large_coefficient {D p k : ℕ} (hp : p.Prime) (hD : D < p) (hk : k < p) :
    coeff D p k = if k = 1 then 1 else 0 := by
  have hall : ∀ e ∈ k.divisors, D < p * e ∧ pPlus e < p := by
    intro e he
    obtain ⟨hd, hk0⟩ := Nat.mem_divisors.mp he
    have hepos := Nat.pos_of_mem_divisors he
    refine ⟨hD.trans_le (Nat.le_mul_of_pos_right p hepos), lt_top_bound hp ?_⟩
    intro q hq
    exact (Nat.le_of_mem_primeFactors hq).trans_lt ((Nat.le_of_dvd
      (Nat.pos_of_ne_zero hk0) hd).trans_lt hk)
  rw [coeff, filter_true_of_mem hall, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

def high (D : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with D < p, (coeff D p (n / p) : ℝ) * f p

def smooth (D : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with p ≤ D, (coeff D p (n / p) : ℝ) * f p

def primeWeight (D : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ D < n then f n else 0

/-- The largest-prime-above-D part is exactly the weighted prime indicator.
The integer threshold n < (D+1)² covers D = floor(sqrt N), n < N. -/
theorem high_eq_prime {D n : ℕ} (hn : n < (D + 1)^2) (f : ℕ → ℝ) :
    high D f n = primeWeight D f n := by
  calc
    high D f n = ∑ p ∈ n.primeFactors with D < p, if p = n then f p else 0 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hmem, hgt⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hmem
      have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hmem)
      have hk : n / p < p := by
        by_contra! hle
        have h₁ : D + 1 ≤ p := hgt
        have h₂ := Nat.mul_le_mul h₁ (h₁.trans hle)
        rw [hmul, ← pow_two] at h₂
        exact (not_le.mpr hn) h₂
      have heq : n / p = 1 ↔ p = n := by
        constructor
        · intro h
          rw [h, mul_one] at hmul
          exact hmul
        · intro h
          rw [← h, Nat.div_self hprime.pos]
      rw [large_coefficient hprime hgt hk]
      by_cases h : p = n
      · rw [ite_eq_left (heq.mpr h), ite_eq_left h, Int.cast_one, one_mul]
      · rw [ite_eq_right (mt heq.mp h), ite_eq_right h, Int.cast_zero, zero_mul]
    _ = primeWeight D f n := by
      rw [sum_ite_eq']
      by_cases h : n.Prime
      · simp [primeWeight, h]
      · simp [primeWeight, h]

/-- The lower-prime residual remains explicit; it can be nonzero. -/
theorem tail_split {D n : ℕ} (hD : 1 ≤ D) (hn : n < (D + 1)^2) (f : ℕ → ℝ) :
    tail D f n = primeWeight D f n + smooth D f n := by
  rw [regroup_tail hD, ← high_eq_prime hn]
  unfold high smooth
  simpa only [not_lt] using (sum_filter_add_sum_filter_not n.primeFactors
    (fun p => D < p) (fun p => (coeff D p (n / p) : ℝ) * f p)).symm

/-- Ordered positive odd pairs a+b=N. W a allows arbitrary asymmetric weights. -/
def corr (N : ℕ) (W u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ (Ico 1 N).filter (fun a => a % 2 = 1 ∧ (N - a) % 2 = 1),
    W a * u a * v (N - a)

/-- Exact double-tail change of variables with both signs retained. -/
theorem double_tail {D : ℕ} (hD : 1 ≤ D) (N : ℕ) (W f g : ℕ → ℝ) :
    corr N W (tail D f) (tail D g) =
      ∑ a ∈ (Ico 1 N).filter (fun a => a % 2 = 1 ∧ (N - a) % 2 = 1),
        ∑ p ∈ a.primeFactors, ∑ q ∈ (N - a).primeFactors,
          W a * ((coeff D p (a / p) : ℝ) * f p) * ((coeff D q ((N - a) / q) : ℝ) * g q) := by
  unfold corr
  apply sum_congr rfl
  intro a _
  rw [regroup_tail hD f a, mul_sum, sum_mul, regroup_tail hD g (N - a)]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]

/-- Both large prime factors give precisely the large-prime pair term.
Three residual contributions are displayed, not silently set to zero. -/
theorem double_tail_split {N D : ℕ} (hD : 1 ≤ D) (hN : N ≤ (D + 1)^2)
    (W f g : ℕ → ℝ) :
    corr N W (tail D f) (tail D g) =
      corr N W (primeWeight D f) (primeWeight D g) +
      corr N W (primeWeight D f) (smooth D g) +
      corr N W (smooth D f) (primeWeight D g) +
      corr N W (smooth D f) (smooth D g) := by
  unfold corr
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp (mem_filter.mp ha).1
  have ha' : 0 < a := hpos
  have hb : N - a < (D + 1)^2 := (Nat.sub_lt (ha'.trans hlt) ha').trans_le hN
  rw [tail_split hD (hlt.trans_le hN), tail_split hD hb]
  ring

end

end SV89.ASDA

import IntegerParity.Sieve.SV89ASDA

/-!
# SV-89. Alladi duality, support of the signed tail and a residual example

A1 and A2, for arbitrary real prime weights. All proofs use the actual
Möbius function and the cutoff applied to squarefree and nonsquarefree
divisors alike. In particular a smooth semiprime is not a zero term.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace SV89.ASDA

noncomputable section

private theorem top_criterion {p : ℕ} (hp : p.Prime) (e : ℕ) :
    pPlus e < p ↔ ∀ q ∈ e.primeFactors, q < p := by
  unfold pPlus
  split
  · exact max'_lt_iff _ _
  · rename_i hempty
    constructor
    · intro _ q hq
      exact (hempty ⟨q, hq⟩).elim
    · intro _
      exact hp.one_lt

/-- For D = 1 the lower-prime subproduct supports the entire nonzero sum. -/
private theorem uncut_coeff {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime) :
    coeff 1 p k = if k.primeFactors.filter (fun q => q < p) = ∅ then 1 else 0 := by
  let S := k.primeFactors.filter (fun q => q < p)
  let m := ∏ q ∈ S, q
  have hmdiv : m ∣ k :=
    (prod_dvd_prod_of_subset S k.primeFactors (fun q => q)
      (filter_subset _ _)).trans k.prod_primeFactors_dvd
  have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmdiv (Nat.pos_of_ne_zero hk)).ne'
  have hm : m.primeFactors = S :=
    Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  have hsum : (∑ e ∈ m.divisors, μ e) = coeff 1 p k := by
    unfold coeff
    apply sum_subset
    · intro e he
      have he' := Nat.divisors_subset_of_dvd hk hmdiv he
      have hg := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p (Nat.pos_of_mem_divisors he))
      refine mem_filter.mpr ⟨he', hg, (top_criterion hp e).mpr ?_⟩
      intro q hq
      have hqm := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hm0 hq
      rw [hm] at hqm
      exact (mem_filter.mp hqm).2
    · intro e he hmiss
      apply moebius_eq_zero_of_not_squarefree
      intro hes
      obtain ⟨hem, _, hsmall⟩ := mem_filter.mp he
      apply hmiss
      refine Nat.mem_divisors.mpr ⟨?_, hm0⟩
      rw [← Nat.prod_primeFactors_of_squarefree hes]
      apply prod_dvd_prod_of_subset
      intro q hq
      exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hem) hk hq,
        (top_criterion hp e).mp hsmall q hq⟩
  have hiff : m = 1 ↔ S = ∅ := by
    rw [← hm, Nat.primeFactors_eq_empty, or_iff_right hm0]
  rw [← hsum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases h : m = 1
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

private theorem selector {n p : ℕ} (hn : 1 < n) (hmem : p ∈ n.primeFactors) :
    coeff 1 p (n / p) = if p = n.minFac then 1 else 0 := by
  obtain ⟨hp, hdiv, hn0⟩ := Nat.mem_primeFactors.mp hmem
  have hmul := Nat.mul_div_cancel' hdiv
  have hk : n / p ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn0 : p * (n / p) ≠ 0)
  have hset : n.primeFactors = {p} ∪ (n / p).primeFactors := by
    calc
      n.primeFactors = (p * (n / p)).primeFactors := congrArg Nat.primeFactors hmul.symm
      _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hk, hp.primeFactors]
  have hiff : (n / p).primeFactors.filter (fun q => q < p) = ∅ ↔ p = n.minFac := by
    constructor
    · intro hnone
      have hle := Nat.minFac_le_of_dvd hp.two_le hdiv
      by_contra hne
      have hlt := lt_of_le_of_ne hle (Ne.symm hne)
      have hm := (Nat.minFac_prime hn.ne').mem_primeFactors (Nat.minFac_dvd n) hn0
      rw [hset, mem_union, mem_singleton] at hm
      have hbad : n.minFac ∈ (n / p).primeFactors.filter (fun q => q < p) :=
        mem_filter.mpr ⟨hm.resolve_left hlt.ne, hlt⟩
      rw [hnone] at hbad
      exact notMem_empty _ hbad
    · intro hpmin
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq', hlt⟩ := mem_filter.mp hq
      have hmem' : q ∈ n.primeFactors := by
        rw [hset]
        exact mem_union_right _ hq'
      have hle := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hmem').two_le
        (Nat.dvd_of_mem_primeFactors hmem')
      rw [hpmin] at hlt
      exact (not_lt.mpr hle) hlt
  rw [uncut_coeff hk hp]
  by_cases h : p = n.minFac
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Alladi duality for every n > 1, including repeated prime factors. -/
theorem alladi {n : ℕ} (hn : 1 < n) (f : ℕ → ℝ) :
    tail 1 f n = f n.minFac := by
  have hm := (Nat.minFac_prime hn.ne').mem_primeFactors (Nat.minFac_dvd n)
    (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
  rw [regroup_tail (le_refl 1), sum_eq_single_of_mem n.minFac hm]
  · rw [selector hn hm, ite_eq_left rfl, Int.cast_one, one_mul]
  · intro p hp hne
    rw [selector hn hp, ite_eq_right hne, Int.cast_zero, zero_mul]

/-- The signed low-divisor part excludes d = 1. -/
def low (D : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (n.divisors.filter fun d => 1 < d) with d ≤ D, ((-μ d : ℤ) : ℝ) * f (pPlus d)

theorem alladi_split {D n : ℕ} (hD : 1 ≤ D) (hn : 1 < n) (f : ℕ → ℝ) :
    low D f n + tail D f n = f n.minFac := by
  have hw : ((n.divisors.filter fun d => 1 < d).filter fun d => ¬d ≤ D) =
      n.divisors.filter (fun d => D < d) := by
    ext d
    simp only [mem_filter, not_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hD.trans_lt h.2⟩, h.2⟩⟩
  have heq := sum_filter_add_sum_filter_not (n.divisors.filter fun d => 1 < d)
    (fun d => d ≤ D) (fun d => ((-μ d : ℤ) : ℝ) * f (pPlus d))
  rw [hw] at heq
  exact heq.trans (alladi hn f)

private theorem positive_split {D n : ℕ} (hD : 1 ≤ D) (hn : 0 < n)
    {f : ℕ → ℝ} (hf : f 1 = 0) :
    low D f n + tail D f n = f n.minFac := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
  · subst n
    simp [low, tail, hf, filter_singleton, not_lt.mpr hD]
  · exact alladi_split hD h f

/-- The A3 expansion of the *ordered* correlation, including a=1 and b=1.
The two mixed terms have distinct orders. -/
theorem alladi_correlation {D : ℕ} (hD : 1 ≤ D) (N : ℕ) (W : ℕ → ℝ)
    {f g : ℕ → ℝ} (hf : f 1 = 0) (hg : g 1 = 0) :
    corr N W (fun a => f a.minFac) (fun b => g b.minFac) =
      corr N W (low D f) (low D g) + corr N W (low D f) (tail D g) +
      corr N W (tail D f) (low D g) + corr N W (tail D f) (tail D g) := by
  unfold corr
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp (mem_filter.mp ha).1
  dsimp only
  rw [← positive_split hD (show 0 < a from hpos) hf, ← positive_split hD (Nat.sub_pos_of_lt hlt) hg]
  ring

private theorem low_prime {D p : ℕ} (hp : p.Prime) (hD : D < p) (f : ℕ → ℝ) :
    low D f p = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd', hsmall⟩ := mem_filter.mp hd
  obtain ⟨hdm, hgt⟩ := mem_filter.mp hd'
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hdm) with h | h
  · exact (hgt.ne' h).elim
  · exact ((not_le.mpr hD) (h ▸ hsmall)).elim

/-- Edit supported only at endpoints of a pair of primes above D. -/
def pairEdit (N D : ℕ) (δ : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a.Prime ∧ D < a ∧ (N - a).Prime ∧ D < N - a then δ a else 0

/-- A4. Such edits cannot affect either order of the low–tail terms.
No assumption on the sum or sign of the edits and no symmetry of W. -/
theorem cross_edits (N D : ℕ) (W f g δ ε : ℕ → ℝ) :
    corr N W (low D f) (fun b => tail D g b + pairEdit N D ε b) +
    corr N W (fun a => tail D f a + pairEdit N D δ a) (low D g) =
    corr N W (low D f) (tail D g) + corr N W (tail D f) (low D g) := by
  unfold corr
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hle := (mem_Ico.mp (mem_filter.mp ha).1).2.le
  dsimp only [pairEdit]
  rw [Nat.sub_sub_self hle]
  by_cases h : a.Prime ∧ D < a ∧ (N - a).Prime ∧ D < N - a
  · rw [low_prime h.1 h.2.1, low_prime h.2.2.1 h.2.2.2]
    ring
  · have h' : ¬ ((N - a).Prime ∧ D < N - a ∧ a.Prime ∧ D < a) :=
      fun k => h ⟨k.2.2.1, k.2.2.2, k.1, k.2.1⟩
    rw [ite_eq_right h, ite_eq_right h', add_zero, add_zero]

private theorem forced_factor {p k d D : ℕ} (hp : p.Prime) (hk : 0 < k) (hkd : k ≤ D)
    (hd : d ∣ p * k) (hbig : D < d) : p ∣ d := by
  by_contra h
  have he := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd
  exact (not_le.mpr hbig) ((Nat.le_of_dvd hk he).trans hkd)

/-- For p>D and 1<k≤D the whole high-divisor tail at pk vanishes. -/
theorem mixed_composite_zero {p k D : ℕ} (hp : p.Prime) (hpk : D < p) (hk : 1 < k)
    (hkd : k ≤ D) (f : ℕ → ℝ) : tail D f (p * k) = 0 := by
  have hk0 := Nat.zero_lt_of_lt hk
  have hpk0 := Nat.mul_ne_zero hp.ne_zero hk0.ne'
  have ht : ∀ d ∈ (p * k).divisors.filter (fun d => D < d), pPlus d = p := by
    intro d hd
    obtain ⟨hd', hbig⟩ := mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hd'
    have hmem := hp.mem_primeFactors (forced_factor hp hk0 hkd hdiv hbig)
      (Nat.pos_of_mem_divisors hd').ne'
    rw [pPlus, dite_eq_left (show d.primeFactors.Nonempty from ⟨p, hmem⟩)]
    apply (max'_eq_iff _ _ _).mpr
    refine ⟨hmem, ?_⟩
    intro q hq
    have hq' := Nat.primeFactors_mono hdiv hpk0 hq
    rw [Nat.primeFactors_mul hp.ne_zero hk0.ne', hp.primeFactors, mem_union, mem_singleton] at hq'
    rcases hq' with rfl | hq'
    · exact le_refl _
    · exact (Nat.le_of_mem_primeFactors hq').trans (hkd.trans hpk.le)
  have heq := largest_prime_fiber (hk.le.trans hkd) hp k
  rw [filter_true_of_mem ht, large_coefficient hp hpk (hkd.trans_lt hpk),
    ite_eq_right hk.ne'] at heq
  calc
    tail D f (p * k) = (((∑ d ∈ (p * k).divisors with D < d, -μ d) : ℤ) : ℝ) * f p := by
      rw [tail, Int.cast_sum, sum_mul]
      apply sum_congr rfl
      intro d hd
      rw [ht d hd]
    _ = 0 := by rw [heq, Int.cast_zero, zero_mul]

/-- All squarefree divisors lie below the cutoff if the radical does. -/
theorem radical_zero {n D : ℕ} (h : (∏ p ∈ n.primeFactors, p) ≤ D) (f : ℕ → ℝ) :
    tail D f n = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd', hbig⟩ := mem_filter.mp hd
  obtain ⟨hdiv, hn0⟩ := Nat.mem_divisors.mp hd'
  have hns : ¬Squarefree d := by
    intro hsq
    have hdvd : d ∣ ∏ p ∈ n.primeFactors, p := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdiv hn0)
    have hm := Nat.pos_of_dvd_of_pos n.prod_primeFactors_dvd (Nat.pos_of_ne_zero hn0)
    exact (not_le.mpr hbig) ((Nat.le_of_dvd hm hdvd).trans h)
  rw [moebius_eq_zero_of_not_squarefree hns, neg_zero, Int.cast_zero, zero_mul]

theorem prime_power_zero {p D j : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hd : p ≤ D)
    (f : ℕ → ℝ) : tail D f (p ^ j) = 0 := by
  apply radical_zero
  rw [Nat.primeFactors_prime_pow hj hp, prod_singleton]
  exact hd

/-- The remaining smooth-composite term cannot be discarded. -/
theorem smooth_semiprime {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hqd : q ≤ D) (hprod : D < p * q) (f : ℕ → ℝ) : tail D f (p * q) = -f q := by
  have h0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  have hc := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hs : ((p * q).divisors.filter fun d => D < d) = {p * q} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, hbig⟩
      have h := Nat.dvd_of_mem_divisors hd
      have hpd := forced_factor hp hq.pos hqd h hbig
      have hqd' := forced_factor hq hp.pos (hlt.le.trans hqd) ((mul_comm p q) ▸ h : d ∣ q * p) hbig
      exact Nat.dvd_antisymm h (hc.mul_dvd_of_dvd_of_dvd hpd hqd')
    · rintro rfl
      exact ⟨Nat.mem_divisors_self _ h0, hprod⟩
  have htop : pPlus (p * q) = q := by
    have hm := hq.mem_primeFactors (dvd_mul_left q p) h0
    rw [pPlus, dite_eq_left (show (p * q).primeFactors.Nonempty from ⟨q, hm⟩)]
    apply (max'_eq_iff _ _ _).mpr
    refine ⟨hm, ?_⟩
    intro a ha
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      mem_union, mem_singleton, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hlt.le
    · exact le_refl _
  rw [tail, hs, sum_singleton, htop, isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime hp, moebius_apply_prime hq]
  simp

end

end SV89.ASDA

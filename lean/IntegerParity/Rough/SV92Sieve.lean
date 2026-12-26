import IntegerParity.Rough.SV90Sieve
import Mathlib.Tactic.FieldSimp

/-!
# SV-92. Multi-band, convex-dual weighted, pre-sieve `W₀ = 210`, and split-4th finite budgets

Extends `SV90.Sieve` cleanly to arbitrary rational roughness cutoffs `u = b / a`
(encoded by `N ^ a ≤ p ^ b`), proves the exact Track B eq. (5.8) local factor
cancellation identity, the convex-dual weighted Cauchy–Schwarz pincer (and its
strict separation from separate band caps), the 3-band monotone charge rewrite,
and the outward-rounded finite conditional Goldbach pair-count budgets at
`u = 153/20 (W₀ = 210)`, `u = 211/25`, `u = 89/10`, and `u = 10`.
No unproved distributional or moment bound is assumed as an axiom.
-/

noncomputable section
open Finset
open scoped Classical

namespace SV92.Sieve

/-- Exact prime-by-prime local factor cancellation of Track B eq. (5.8). -/
theorem cn_local_cancellation {ℓ : ℚ} (h1 : ℓ ≠ 1) (h2 : ℓ ≠ 2) (h3 : ℓ ≠ 3) :
    (1 - 1 / (ℓ - 2) ^ 2) ^ 2 * (1 + (2 * ℓ - 5) / ((ℓ - 1) * (ℓ - 3) ^ 2)) =
      1 + 1 / (ℓ - 2) ^ 3 := by
  have h1' : ℓ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : ℓ - 2 ≠ 0 := sub_ne_zero.mpr h2
  have h3' : ℓ - 3 ≠ 0 := sub_ne_zero.mpr h3
  field_simp
  ring

/-! ## Parameterized LPF decomposition and row bands for `N ^ a ≤ p ^ b` -/

/-- Integers `1 < c < N` with `N ^ a ≤ c.minFac ^ b`. -/
def roughP (a b N : ℕ) : Finset ℕ :=
  (range N).filter fun c => 1 < c ∧ N ^ a ≤ c.minFac ^ b

/-- Primes `q < N` with `N ^ a ≤ q ^ b`. -/
def primesP (a b N : ℕ) : Finset ℕ :=
  (range N).filter fun q => q.Prime ∧ N ^ a ≤ q ^ b

/-- Composite LPF cells `(p, m)` with `p.Prime`, `N ^ a ≤ p ^ b`, `1 < m`,
`p ≤ m.minFac`, and `p * m < N`. -/
def cellsP (a b N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter fun t =>
    t.1.Prime ∧ N ^ a ≤ t.1 ^ b ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ t.1 * t.2 < N

/-- Rough sieve mass at cutoff `(a, b)`. -/
def sieveP (a b N : ℕ) : ℝ := ∑ c ∈ roughP a b N, SV90.Bands.weight (N - c)

/-- Genuine Goldbach prime pairs retained by `primesP a b N`. -/
def genuineP (a b N : ℕ) : Finset ℕ :=
  (primesP a b N).filter fun q => (N - q).Prime

/-- Total von Mangoldt pair mass retained by `genuineP a b N`. -/
def pairMassP (a b N : ℕ) : ℝ :=
  ∑ q ∈ genuineP a b N, SV90.Bands.weight (N - q)

/-- Proper prime powers in `primesP a b N`, plus all omitted composite cells. -/
def lossP (a b N : ℕ) (covered : Finset (ℕ × ℕ)) : ℝ :=
  (∑ q ∈ (primesP a b N).filter (fun q => ¬ (N - q).Prime), SV90.Bands.weight (N - q)) +
  ∑ t ∈ cellsP a b N \ covered, SV90.Sieve.cell N t

/-- Admissible composite cells coprime to `30` after reflection `N - p * m`. -/
def goodP (a b N : ℕ) : Finset (ℕ × ℕ) :=
  (cellsP a b N).filter fun t => Nat.Coprime (N - t.1 * t.2) 30

/-- Retained nonempty prime rows with `N ^ a ≤ p ^ b` and `p ^ 2 < N`. -/
def rowsP (a b N : ℕ) : Finset ℕ :=
  (range N).filter fun p =>
    p.Prime ∧ N ^ a ≤ p ^ b ∧ p ^ 2 < N ∧ 0 < (SV90.Bands.row N p).card

/-- High (semiprime) band `N ≤ p ^ 3`. -/
def highP (a b N : ℕ) : Finset ℕ :=
  (rowsP a b N).filter fun p => N ≤ p ^ 3

/-- Mixed band `p ^ 3 < N`. -/
def mixedP (a b N : ℕ) : Finset ℕ :=
  (rowsP a b N).filter fun p => ¬ N ≤ p ^ 3

/-- Intermediate band `p ^ 3 < N ≤ p ^ 4` (`Ω(m) ∈ {1, 2}`). -/
def mid3P (a b N : ℕ) : Finset ℕ :=
  (rowsP a b N).filter fun p => ¬ N ≤ p ^ 3 ∧ N ≤ p ^ 4

/-- Low band `p ^ 4 < N`. -/
def lowP (a b N : ℕ) : Finset ℕ :=
  (rowsP a b N).filter fun p => ¬ N ≤ p ^ 4

private theorem product_minP {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hmin : p ≤ m.minFac) : (p * m).minFac = p := by
  have hpm := Nat.mul_le_mul hp.two_le hm
  have hq := Nat.minFac_prime (show p * m ≠ 1 by omega)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)) ?_
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (p * m)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm.le
  · exact hmin.trans (Nat.minFac_le_of_dvd hq.two_le h)

/-- Parameterized LPF weighted decomposition for any cutoff `(a, b)` and additive weight `w`. -/
theorem weighted_decompositionP {A : Type*} [AddCommGroup A] (a b N : ℕ) (w : ℕ → A) :
    (∑ q ∈ primesP a b N, w (N - q)) =
      (∑ c ∈ roughP a b N, w (N - c)) - ∑ t ∈ cellsP a b N, w (N - t.1 * t.2) := by
  have hprime : (roughP a b N).filter Nat.Prime = primesP a b N := by
    ext q
    simp only [roughP, primesP, mem_filter]
    constructor
    · rintro ⟨⟨hN, _, hq⟩, hp⟩
      exact ⟨hN, hp, by rwa [hp.minFac_eq] at hq⟩
    · rintro ⟨hN, hp, hq⟩
      exact ⟨⟨hN, hp.one_lt, by rwa [hp.minFac_eq]⟩, hp⟩
  have hcomp : (∑ t ∈ cellsP a b N, w (N - t.1 * t.2)) =
      ∑ c ∈ (roughP a b N).filter (fun c => ¬ c.Prime), w (N - c) := by
    refine sum_nbij' (fun t => t.1 * t.2) (fun c => (c.minFac, c / c.minFac))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨p, m⟩ h
      obtain ⟨hp, hz, hm, hmin, hpm⟩ := (mem_filter.mp h).2
      have hprod : 2 * 2 ≤ p * m := Nat.mul_le_mul hp.two_le hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpm, ?_, ?_⟩,
        Nat.not_prime_mul hp.ne_one (ne_of_gt hm)⟩
      · exact lt_of_lt_of_le (show 1 < 2 * 2 by decide) hprod
      · change N ^ a ≤ (p * m).minFac ^ b
        rwa [product_minP hp hm hmin]
    · intro c hc
      obtain ⟨hr, hnp⟩ := mem_filter.mp hc
      obtain ⟨hcN, hc1, hz⟩ := mem_filter.mp hr
      have hc0 : 0 < c := lt_trans Nat.zero_lt_one hc1
      have hlt := mem_range.mp hcN
      have hp := Nat.minFac_prime (ne_of_gt hc1)
      have hm : 1 < c / c.minFac := hp.one_lt.trans_le (Nat.minFac_le_div hc0 hnp)
      have he : c.minFac * (c / c.minFac) = c := Nat.mul_div_cancel' (Nat.minFac_dvd c)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((Nat.minFac_le hc0).trans_lt hlt),
        mem_range.mpr ((Nat.div_le_self c c.minFac).trans_lt hlt)⟩,
        hp, hz, hm, ?_, he.trans_lt hlt⟩
      have hd : c / c.minFac ∣ c := ⟨c.minFac, by rw [mul_comm]; exact he.symm⟩
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt hm)).two_le
        (dvd_trans (Nat.minFac_dvd _) hd)
    · rintro ⟨p, m⟩ h
      obtain ⟨hp, _, hm, hmin, _⟩ := (mem_filter.mp h).2
      dsimp only
      rw [product_minP hp hm hmin, Nat.mul_div_cancel_left _ hp.pos]
    · intro c _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd c)
  apply eq_sub_iff_add_eq.mpr
  rw [← hprime, hcomp]
  exact sum_filter_add_sum_filter_not (roughP a b N) Nat.Prime (fun c => w (N - c))

/-- Exact parameterized budget for any covered subset of `cellsP a b N`. -/
theorem budgetP {a b N : ℕ} {covered : Finset (ℕ × ℕ)} (h : covered ⊆ cellsP a b N) :
    pairMassP a b N = sieveP a b N - (∑ t ∈ covered, SV90.Sieve.cell N t) - lossP a b N covered := by
  have hcomp : (∑ t ∈ cellsP a b N \ covered, SV90.Sieve.cell N t) +
      (∑ t ∈ covered, SV90.Sieve.cell N t) =
      ∑ t ∈ cellsP a b N, SV90.Sieve.cell N t := sum_sdiff h
  have hmain : (∑ q ∈ primesP a b N, SV90.Bands.weight (N - q)) =
      sieveP a b N - (∑ t ∈ cellsP a b N, SV90.Sieve.cell N t) :=
    weighted_decompositionP a b N SV90.Bands.weight
  have hpr : pairMassP a b N +
      (∑ q ∈ (primesP a b N).filter (fun q => ¬ (N - q).Prime), SV90.Bands.weight (N - q)) =
      ∑ q ∈ primesP a b N, SV90.Bands.weight (N - q) :=
    sum_filter_add_sum_filter_not (primesP a b N) (fun q => (N - q).Prime)
      (fun q => SV90.Bands.weight (N - q))
  unfold lossP
  linarith only [hcomp, hmain, hpr]

/-- Every retained prime pair contributes at most `log N` and maps injectively into `SV90.Sieve.ordered N`. -/
theorem mass_le_countP {a b N : ℕ} (hN : 1 ≤ N) :
    pairMassP a b N ≤ (SV90.Sieve.ordered N).card * Real.log N := by
  have hinj : (genuineP a b N).card ≤ (SV90.Sieve.ordered N).card := by
    refine card_le_card_of_injOn (fun q => (N - q, q)) ?_ ?_
    · intro q hq
      obtain ⟨hp, hprime⟩ := mem_filter.mp hq
      obtain ⟨hqr, hqprime, _⟩ := mem_filter.mp hp
      have hlt := mem_range.mp hqr
      have hpos := hqprime.pos
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show N - q < N by omega), hqr⟩,
        hprime, hqprime, Nat.sub_add_cancel hlt.le⟩
    · intro p _ q _ h
      exact congrArg Prod.snd h
  calc
    pairMassP a b N ≤ ∑ _q ∈ genuineP a b N, Real.log N := by
      refine sum_le_sum ?_
      intro q hq
      have hp := (mem_filter.mp hq).2
      rw [SV90.Bands.weight, hp.minFac_eq, ite_eq_left hp.prime.isPrimePow]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (Nat.sub_le _ _))
    _ = (genuineP a b N).card * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (SV90.Sieve.ordered N).card * Real.log N :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hinj)
        (Real.log_nonneg (Nat.one_le_cast.mpr hN))

private theorem row_coverP (a b N : ℕ) :
    goodP a b N = (rowsP a b N).biUnion (fun p => ({p} : Finset ℕ) ×ˢ SV90.Bands.row N p) := by
  ext t
  obtain ⟨p, m⟩ := t
  constructor
  · intro h
    obtain ⟨hc, hadm⟩ := mem_filter.mp h
    obtain ⟨hr, hp, hz, hm, hmin, hprod⟩ := mem_filter.mp hc
    obtain ⟨hpN, hmN⟩ := mem_product.mp hr
    have hrow : m ∈ SV90.Bands.row N p :=
      mem_filter.mpr ⟨hmN, hm, hmin, hprod, hadm⟩
    have hsq : p ^ 2 < N := by
      rw [sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left p
        (hmin.trans (Nat.minFac_le (lt_trans Nat.zero_lt_one hm)))) hprod
    have hrows : p ∈ rowsP a b N :=
      mem_filter.mpr ⟨hpN, hp, hz, hsq, card_pos.mpr ⟨m, hrow⟩⟩
    exact mem_biUnion.mpr ⟨p, hrows, mem_product.mpr ⟨mem_singleton_self p, hrow⟩⟩
  · intro h
    obtain ⟨q, hq, hpm⟩ := mem_biUnion.mp h
    obtain ⟨hpq, hm⟩ := mem_product.mp hpm
    have he : p = q := mem_singleton.mp hpq
    subst q
    obtain ⟨hpN, hp, hz, _, _⟩ := mem_filter.mp hq
    obtain ⟨hmN, hm1, hmin, hprod, hadm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hpN, hmN⟩, hp, hz,
      hm1, hmin, hprod⟩, hadm⟩

/-- Parameterized full-row identity matching `SV90.Sieve.row_identity`. -/
theorem row_identityP (a b N : ℕ) :
    pairMassP a b N = sieveP a b N - SV90.Bands.charge N (rowsP a b N) - lossP a b N (goodP a b N) := by
  have hd : (rowsP a b N : Set ℕ).PairwiseDisjoint
      (fun p => ({p} : Finset ℕ) ×ˢ SV90.Bands.row N p) := by
    intro p _ q _ hne
    refine disjoint_left.mpr ?_
    intro t htp htq
    have hp := mem_singleton.mp (mem_product.mp htp).1
    have hq := mem_singleton.mp (mem_product.mp htq).1
    exact hne (hp.symm.trans hq)
  have he : (∑ t ∈ goodP a b N, SV90.Sieve.cell N t) = SV90.Bands.charge N (rowsP a b N) := by
    rw [row_coverP, sum_biUnion hd]
    refine sum_congr rfl ?_
    intro p _
    rw [sum_product, sum_singleton]
    rfl
  have hsub : goodP a b N ⊆ cellsP a b N := filter_subset _ _
  rw [budgetP hsub, he]

/-! ## General weighted Cauchy–Schwarz, 3-band monotone bound, and 4th-moment band clamp -/

private theorem row_clamp_general {N : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, 0 < (SV90.Bands.row N p).card) :
    SV90.Bands.charge N s ^ 2 ≤ SV90.Bands.size N s * SV90.Bands.energy N s := by
  unfold SV90.Bands.charge SV90.Bands.size SV90.Bands.energy
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
  intro p hp
  have hpos : (0 : ℝ) < (SV90.Bands.row N p).card := Nat.cast_pos.mpr (hs p hp)
  rw [mul_div_cancel₀ _ hpos.ne']

private theorem charge_cap_general {N : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, 0 < (SV90.Bands.row N p).card)
    {μ c d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) (hcd : c ≤ d ^ 2)
    (hK : SV90.Bands.K N s μ ≤ c) :
    SV90.Bands.charge N s ≤ d * (μ * SV90.Bands.size N s) := by
  by_cases hne : s.Nonempty
  · have ht : 0 < SV90.Bands.size N s :=
      sum_pos (fun p hp => Nat.cast_pos.mpr (hs p hp)) hne
    have he : SV90.Bands.energy N s ≤ c * (μ ^ 2 * SV90.Bands.size N s) :=
      (div_le_iff₀ (mul_pos (pow_pos hμ 2) ht)).mp hK
    refine le_of_sq_le_sq ?_ (mul_nonneg hd (mul_nonneg hμ.le ht.le))
    calc
      SV90.Bands.charge N s ^ 2 ≤ SV90.Bands.size N s * SV90.Bands.energy N s :=
        row_clamp_general hs
      _ ≤ SV90.Bands.size N s * (c * (μ ^ 2 * SV90.Bands.size N s)) :=
        mul_le_mul_of_nonneg_left he ht.le
      _ = c * (μ * SV90.Bands.size N s) ^ 2 := by ring
      _ ≤ d ^ 2 * (μ * SV90.Bands.size N s) ^ 2 :=
        mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
      _ = (d * (μ * SV90.Bands.size N s)) ^ 2 := (mul_pow _ _ _).symm
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp [SV90.Bands.charge, SV90.Bands.size]

/-- Convex-dual single-inequality weighted Cauchy–Schwarz pincer: for any positive
weights `dM, dH > 0`, a single weighted energy bound controls `charge M + charge H`. -/
theorem weighted_split_charge_le {N : ℕ} {sM sH : Finset ℕ}
    (hM : ∀ p ∈ sM, 0 < (SV90.Bands.row N p).card)
    (hH : ∀ p ∈ sH, 0 < (SV90.Bands.row N p).card)
    {dM dH μ : ℝ} (hdM : 0 < dM) (hdH : 0 < dH) (hμ : 0 < μ)
    (hw : SV90.Bands.energy N sM / dM + SV90.Bands.energy N sH / dH ≤
      μ ^ 2 * (dM * SV90.Bands.size N sM + dH * SV90.Bands.size N sH)) :
    SV90.Bands.charge N sM + SV90.Bands.charge N sH ≤
      μ * (dM * SV90.Bands.size N sM + dH * SV90.Bands.size N sH) := by
  set cM := SV90.Bands.charge N sM
  set cH := SV90.Bands.charge N sH
  set TM := SV90.Bands.size N sM
  set TH := SV90.Bands.size N sH
  set EM := SV90.Bands.energy N sM
  set EH := SV90.Bands.energy N sH
  have hTM : 0 ≤ TM := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hTH : 0 ≤ TH := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hEM : 0 ≤ EM := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hEH : 0 ≤ EH := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h1 : cM ^ 2 ≤ (dM * TM) * (EM / dM) := by
    have hcl := row_clamp_general hM
    have heq : (dM * TM) * (EM / dM) = TM * EM := by field_simp [hdM.ne']
    rw [heq]
    exact hcl
  have h2 : cH ^ 2 ≤ (dH * TH) * (EH / dH) := by
    have hcl := row_clamp_general hH
    have heq : (dH * TH) * (EH / dH) = TH * EH := by field_simp [hdH.ne']
    rw [heq]
    exact hcl
  have hA : 0 ≤ dM * TM := mul_nonneg hdM.le hTM
  have hB : 0 ≤ dH * TH := mul_nonneg hdH.le hTH
  have hC : 0 ≤ EM / dM := div_nonneg hEM hdM.le
  have hD : 0 ≤ EH / dH := div_nonneg hEH hdH.le
  have hcross_sq : (2 * (cM * cH)) ^ 2 ≤ ((dM * TM) * (EH / dH) + (dH * TH) * (EM / dM)) ^ 2 := by
    have hprod : cM ^ 2 * cH ^ 2 ≤ ((dM * TM) * (EM / dM)) * ((dH * TH) * (EH / dH)) :=
      mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hA hC)
    nlinarith [sq_nonneg ((dM * TM) * (EH / dH) - (dH * TH) * (EM / dM))]
  have hcross : 2 * (cM * cH) ≤ (dM * TM) * (EH / dH) + (dH * TH) * (EM / dM) :=
    le_of_sq_le_sq hcross_sq (add_nonneg (mul_nonneg hA hD) (mul_nonneg hB hC))
  have hcs : (cM + cH) ^ 2 ≤ (dM * TM + dH * TH) * (EM / dM + EH / dH) := by
    nlinarith only [h1, h2, hcross]
  refine le_of_sq_le_sq ?_ (mul_nonneg hμ.le (add_nonneg hA hB))
  calc
    (cM + cH) ^ 2 ≤ (dM * TM + dH * TH) * (EM / dM + EH / dH) := hcs
    _ ≤ (dM * TM + dH * TH) * (μ ^ 2 * (dM * TM + dH * TH)) :=
      mul_le_mul_of_nonneg_left hw (add_nonneg hA hB)
    _ = (μ * (dM * TM + dH * TH)) ^ 2 := by ring

/-- Separate band caps `K_M ≤ dM^2` and `K_H ≤ dH^2` always imply the single weighted inequality. -/
theorem separate_caps_imply_weighted {N : ℕ} {sM sH : Finset ℕ}
    (hM : ∀ p ∈ sM, 0 < (SV90.Bands.row N p).card)
    (hH : ∀ p ∈ sH, 0 < (SV90.Bands.row N p).card)
    {dM dH μ : ℝ} (hdM : 0 < dM) (hdH : 0 < dH) (hμ : 0 < μ)
    (hKM : SV90.Bands.K N sM μ ≤ dM ^ 2)
    (hKH : SV90.Bands.K N sH μ ≤ dH ^ 2) :
    SV90.Bands.energy N sM / dM + SV90.Bands.energy N sH / dH ≤
      μ ^ 2 * (dM * SV90.Bands.size N sM + dH * SV90.Bands.size N sH) := by
  have hband : ∀ (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < (SV90.Bands.row N p).card)
      (d : ℝ) (hd : 0 < d) (hK : SV90.Bands.K N s μ ≤ d ^ 2),
      SV90.Bands.energy N s / d ≤ μ ^ 2 * (d * SV90.Bands.size N s) := by
    intro s hs d hd hK
    by_cases hne : s.Nonempty
    · have ht : 0 < SV90.Bands.size N s :=
        sum_pos (fun p hp => Nat.cast_pos.mpr (hs p hp)) hne
      have he : SV90.Bands.energy N s ≤ d ^ 2 * (μ ^ 2 * SV90.Bands.size N s) :=
        (div_le_iff₀ (mul_pos (pow_pos hμ 2) ht)).mp hK
      rw [div_le_iff₀ hd]
      linarith only [he]
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp [SV90.Bands.energy, SV90.Bands.size]
  have h1 := hband sM hM dM hdM hKM
  have h2 := hband sH hH dH hdH hKH
  linarith only [h1, h2]

/-- The converse fails: the single weighted inequality holds strictly at a parameter tuple
modeled on `N = 246868` where the mixed cap `K_M ≤ dM^2` fails. -/
theorem weighted_strictly_weaker :
    let dM : ℚ := 111804 / 100000
    let dH : ℚ := 178886 / 100000
    let TM : ℚ := 26 / 10
    let TH : ℚ := 7 / 10
    let KM : ℚ := 133 / 100
    let KH : ℚ := 104 / 100
    (KM * TM) / dM + (KH * TH) / dH < dM * TM + dH * TH ∧ dM ^ 2 < KM := by
  norm_num

/-- Three-band monotone charge bound: for `0 < dLow ≤ d3 ≤ dH`, separate caps on
`lowP`, `mid3P`, `highP` yield an upper bound depending only on upper envelopes for
`T_all`, `T_3 + T_H`, and `T_H`. -/
theorem triband_monotone_charge_le {a b N : ℕ} {μ dLow d3 dH : ℝ}
    (hμ : 0 < μ) (hdLow : 0 < dLow) (h12 : dLow ≤ d3) (h23 : d3 ≤ dH)
    (hKL : SV90.Bands.K N (lowP a b N) μ ≤ dLow ^ 2)
    (hK3 : SV90.Bands.K N (mid3P a b N) μ ≤ d3 ^ 2)
    (hKH : SV90.Bands.K N (highP a b N) μ ≤ dH ^ 2) :
    SV90.Bands.charge N (rowsP a b N) ≤
      μ * (dLow * SV90.Bands.size N (rowsP a b N) +
        (d3 - dLow) * (SV90.Bands.size N (mid3P a b N) + SV90.Bands.size N (highP a b N)) +
        (dH - d3) * SV90.Bands.size N (highP a b N)) := by
  have hrows : ∀ p ∈ rowsP a b N, 0 < (SV90.Bands.row N p).card :=
    fun _ hp => (mem_filter.mp hp).2.2.2.2
  have hlow_pos : ∀ p ∈ lowP a b N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hmid_pos : ∀ p ∈ mid3P a b N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hhigh_pos : ∀ p ∈ highP a b N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hcL := charge_cap_general hlow_pos hμ hdLow.le (le_refl _) hKL
  have hc3 := charge_cap_general hmid_pos hμ (hdLow.le.trans h12) (le_refl _) hK3
  have hcH := charge_cap_general hhigh_pos hμ ((hdLow.le.trans h12).trans h23) (le_refl _) hKH
  let up4 := (rowsP a b N).filter fun p => N ≤ p ^ 4
  have hup4_high : up4.filter (fun p => N ≤ p ^ 3) = highP a b N := by
    ext p
    simp only [up4, highP, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, h3⟩
      exact ⟨hp, h3⟩
    · rintro ⟨hp, h3⟩
      have hp1 : 1 ≤ p := (mem_filter.mp hp).2.1.one_le
      have h34 : p ^ 3 ≤ p ^ 4 := by
        calc
          p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
          _ ≤ p ^ 3 * p := Nat.mul_le_mul_left _ hp1
          _ = p ^ 4 := by ring
      exact ⟨⟨hp, h3.trans h34⟩, h3⟩
  have hup4_mid : up4.filter (fun p => ¬ N ≤ p ^ 3) = mid3P a b N := by
    ext p
    simp only [up4, mid3P, mem_filter]
    tauto
  have hsz1 : SV90.Bands.size N up4 + SV90.Bands.size N (lowP a b N) =
      SV90.Bands.size N (rowsP a b N) :=
    sum_filter_add_sum_filter_not (rowsP a b N) (fun p => N ≤ p ^ 4)
      (fun p => ((SV90.Bands.row N p).card : ℝ))
  have hsz2 : SV90.Bands.size N (highP a b N) + SV90.Bands.size N (mid3P a b N) =
      SV90.Bands.size N up4 := by
    rw [← hup4_high, ← hup4_mid]
    exact sum_filter_add_sum_filter_not up4 (fun p => N ≤ p ^ 3)
      (fun p => ((SV90.Bands.row N p).card : ℝ))
  have hch1 : SV90.Bands.charge N up4 + SV90.Bands.charge N (lowP a b N) =
      SV90.Bands.charge N (rowsP a b N) :=
    sum_filter_add_sum_filter_not (rowsP a b N) (fun p => N ≤ p ^ 4) (SV90.Bands.rowMass N)
  have hch2 : SV90.Bands.charge N (highP a b N) + SV90.Bands.charge N (mid3P a b N) =
      SV90.Bands.charge N up4 := by
    rw [← hup4_high, ← hup4_mid]
    exact sum_filter_add_sum_filter_not up4 (fun p => N ≤ p ^ 3) (SV90.Bands.rowMass N)
  have hch : SV90.Bands.charge N (rowsP a b N) =
      SV90.Bands.charge N (lowP a b N) + SV90.Bands.charge N (mid3P a b N) +
        SV90.Bands.charge N (highP a b N) := by linarith only [hch1, hch2]
  have hsz : SV90.Bands.size N (rowsP a b N) =
      SV90.Bands.size N (lowP a b N) + SV90.Bands.size N (mid3P a b N) +
        SV90.Bands.size N (highP a b N) := by linarith only [hsz1, hsz2]
  have hid :
      dLow * (μ * SV90.Bands.size N (lowP a b N)) +
      d3 * (μ * SV90.Bands.size N (mid3P a b N)) +
      dH * (μ * SV90.Bands.size N (highP a b N)) =
      μ * (dLow * SV90.Bands.size N (rowsP a b N) +
        (d3 - dLow) * (SV90.Bands.size N (mid3P a b N) + SV90.Bands.size N (highP a b N)) +
        (dH - d3) * SV90.Bands.size N (highP a b N)) := by
    rw [hsz]
    ring
  linarith only [hcL, hc3, hcH, hch, hid]

private theorem fourth_band_charge_le {κ : Type*} (s : Finset κ)
    (U V : κ → Finset ℕ) (W : κ → ℕ → ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 < SV90.Moment.area (U i) (V i))
    {C μ qCap d : ℝ} (hC : 0 < C) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hnum : qCap * C ≤ d ^ 4)
    (hQ : SV90.Moment.fourthMean s U V W C μ ≤ qCap) :
    (∑ i ∈ s, |SV90.Moment.mass (U i) (V i) (W i)|) ≤
      d * (μ * ∑ i ∈ s, SV90.Moment.area (U i) (V i)) := by
  by_cases hs : s.Nonempty
  · let T := ∑ i ∈ s, SV90.Moment.area (U i) (V i)
    let Q := ∑ i ∈ s, SV90.Moment.gram (U i) (V i) (W i) / SV90.Moment.area (U i) (V i)
    let B := ∑ i ∈ s, |SV90.Moment.mass (U i) (V i) (W i)|
    have ht : 0 < T := sum_pos ha hs
    have hq : Q ≤ qCap * (C * μ ^ 4 * T) :=
      (div_le_iff₀ (mul_pos (mul_pos hC (pow_pos hμ 4)) ht)).mp hQ
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
    calc
      B ^ 4 ≤ T ^ 3 * Q := SV90.Moment.fourth_clamp s U V W ha
      _ ≤ T ^ 3 * (qCap * (C * μ ^ 4 * T)) :=
        mul_le_mul_of_nonneg_left hq (pow_nonneg ht.le _)
      _ = (qCap * C) * (μ * T) ^ 4 := by ring
      _ ≤ d ^ 4 * (μ * T) ^ 4 := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (d * (μ * T)) ^ 4 := (mul_pow _ _ _).symm
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp

/-! ## Certified outward-rounded finite conditional pair-count theorems (Track B §3.3) -/

/-- `u = 153/20` fourth-moment pincer with pre-sieve `W₀ = 210` (`C ≤ 1.002936`, `q̄ < 2.518`),
reusing `SV90.Sieve.budget` and `SV90.Sieve.mass_le_count` directly. -/
theorem fourth_pairs_W210_net {N : ℕ} (hN : 1 ≤ N) {κ : Type*} (s : Finset κ)
    (U V : κ → Finset ℕ) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 < SV90.Moment.area (U i) (V i))
    (hd : (s : Set κ).PairwiseDisjoint (fun i => U i ×ˢ V i))
    (hsub : s.biUnion (fun i => U i ×ˢ V i) ⊆ SV90.LPF.cells N)
    {H C μ : ℝ} (hH : 0 < H) (hμ : 0 < μ)
    (hC : 0 < C) (hCup : C ≤ 1002936 / 1000000)
    (hS : 415403 / 100000 * H ≤ SV90.Sieve.sieve N)
    (hE : SV90.Sieve.loss N (s.biUnion (fun i => U i ×ˢ V i)) ≤ 1 / 100000 * H)
    (hT : μ * (∑ i ∈ s, SV90.Moment.area (U i) (V i)) ≤ 329517 / 100000 * H)
    (hQ : SV90.Moment.fourthMean s U V (fun _ p m => SV90.Bands.weight (N - p * m)) C μ <
      2518 / 1000) :
    7 / 100000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  have _ := hs
  let W := fun (_ : κ) (p m : ℕ) => SV90.Bands.weight (N - p * m)
  have hnum : (2518 / 1000 : ℝ) * C ≤ (1260615 / 1000000 : ℝ) ^ 4 := by
    linarith only [hCup]
  have hcost := fourth_band_charge_le s U V W ha hC hμ (d := 1260615 / 1000000)
    (by norm_num) hnum hQ.le
  have hbill : (∑ t ∈ s.biUnion (fun i => U i ×ˢ V i), SV90.Sieve.cell N t) ≤
      ∑ i ∈ s, |SV90.Moment.mass (U i) (V i) (W i)| := by
    rw [sum_biUnion hd]
    refine sum_le_sum ?_
    intro i _
    rw [sum_product]
    exact le_abs_self (SV90.Moment.mass (U i) (V i) (W i))
  apply lt_of_lt_of_le _ (SV90.Sieve.mass_le_count hN)
  rw [SV90.Sieve.budget hsub]
  linarith only [hS, hE, hT, hH, hcost, hbill]

/-- Split-band second-moment budget at `u = 211/25 = 8.44` (`K_M ≤ 5/4`, `K_H ≤ 337/100`). -/
theorem split_pairs_u844_budget {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 467853 / 100000 * H ≤ sieveP 25 211 N)
    (hE : lossP 25 211 N (goodP 25 211 N) ≤ 1 / 100000 * H)
    (hT : μ * SV90.Bands.size N (rowsP 25 211 N) ≤ 373872 / 100000 * H)
    (hV : μ * SV90.Bands.size N (highP 25 211 N) ≤ 69315 / 100000 * H)
    (hM : SV90.Bands.K N (mixedP 25 211 N) μ ≤ 5 / 4)
    (hP : SV90.Bands.K N (highP 25 211 N) μ ≤ 337 / 100) :
    9 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  have hrows : ∀ p ∈ rowsP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun _ hp => (mem_filter.mp hp).2.2.2.2
  have hm : ∀ p ∈ mixedP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hp : ∀ p ∈ highP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hcm := charge_cap_general hm hμ (c := 5 / 4) (d := 111804 / 100000)
    (by norm_num) (by norm_num) hM
  have hcp := charge_cap_general hp hμ (c := 337 / 100) (d := 183576 / 100000)
    (by norm_num) (by norm_num) hP
  have hsize : SV90.Bands.size N (highP 25 211 N) + SV90.Bands.size N (mixedP 25 211 N) =
      SV90.Bands.size N (rowsP 25 211 N) :=
    sum_filter_add_sum_filter_not (rowsP 25 211 N) (fun p => N ≤ p ^ 3)
      (fun p => ((SV90.Bands.row N p).card : ℝ))
  have hsplit : SV90.Bands.charge N (highP 25 211 N) + SV90.Bands.charge N (mixedP 25 211 N) =
      SV90.Bands.charge N (rowsP 25 211 N) :=
    sum_filter_add_sum_filter_not (rowsP 25 211 N) (fun p => N ≤ p ^ 3) (SV90.Bands.rowMass N)
  rw [← hsize, mul_add] at hT
  apply lt_of_lt_of_le _ (mass_le_countP (a := 25) (b := 211) hN)
  rw [row_identityP]
  linarith only [hS, hE, hT, hV, hH, hcm, hcp, hsplit]

/-- Convex-dual single-inequality weighted split budget at `u = 211/25 = 8.44`. -/
theorem weighted_split_u844_budget {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 467853 / 100000 * H ≤ sieveP 25 211 N)
    (hE : lossP 25 211 N (goodP 25 211 N) ≤ 1 / 100000 * H)
    (hT : μ * SV90.Bands.size N (rowsP 25 211 N) ≤ 373872 / 100000 * H)
    (hV : μ * SV90.Bands.size N (highP 25 211 N) ≤ 69315 / 100000 * H)
    (hW : SV90.Bands.energy N (mixedP 25 211 N) / (111804 / 100000) +
        SV90.Bands.energy N (highP 25 211 N) / (183576 / 100000) ≤
      μ ^ 2 * (111804 / 100000 * SV90.Bands.size N (mixedP 25 211 N) +
        183576 / 100000 * SV90.Bands.size N (highP 25 211 N))) :
    9 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  have hrows : ∀ p ∈ rowsP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun _ hp => (mem_filter.mp hp).2.2.2.2
  have hm : ∀ p ∈ mixedP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hp : ∀ p ∈ highP 25 211 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hch := weighted_split_charge_le hm hp (dM := 111804 / 100000) (dH := 183576 / 100000)
    (by norm_num) (by norm_num) hμ hW
  have hsize : SV90.Bands.size N (highP 25 211 N) + SV90.Bands.size N (mixedP 25 211 N) =
      SV90.Bands.size N (rowsP 25 211 N) :=
    sum_filter_add_sum_filter_not (rowsP 25 211 N) (fun p => N ≤ p ^ 3)
      (fun p => ((SV90.Bands.row N p).card : ℝ))
  have hsplit : SV90.Bands.charge N (highP 25 211 N) + SV90.Bands.charge N (mixedP 25 211 N) =
      SV90.Bands.charge N (rowsP 25 211 N) :=
    sum_filter_add_sum_filter_not (rowsP 25 211 N) (fun p => N ≤ p ^ 3) (SV90.Bands.rowMass N)
  rw [← hsize, mul_add] at hT
  apply lt_of_lt_of_le _ (mass_le_countP (a := 25) (b := 211) hN)
  rw [row_identityP]
  linarith only [hS, hE, hT, hV, hH, hch, hsplit]

/-- Split-band fourth-moment budget at `u = 211/25 = 8.44` (`W₀ = 30`, `q̄_M ≤ 25/16`, `q̄_H ≤ 109/10`). -/
theorem split_fourth_u844_budget {N : ℕ} (hN : 1 ≤ N) {κ : Type*} (sM sH : Finset κ)
    (U V : κ → Finset ℕ) (hdisj : Disjoint sM sH)
    (ha : ∀ i ∈ sM ∪ sH, 0 < SV90.Moment.area (U i) (V i))
    (hd : ((sM ∪ sH : Finset κ) : Set κ).PairwiseDisjoint (fun i => U i ×ˢ V i))
    (hsub : (sM ∪ sH).biUnion (fun i => U i ×ˢ V i) ⊆ cellsP 25 211 N)
    {H C μ : ℝ} (hH : 0 < H) (hμ : 0 < μ)
    (hC : 0 < C) (hCup : C ≤ 1010960 / 1000000)
    (hS : 467853 / 100000 * H ≤ sieveP 25 211 N)
    (hE : lossP 25 211 N ((sM ∪ sH).biUnion (fun i => U i ×ˢ V i)) ≤ 1 / 100000 * H)
    (hT : μ * (∑ i ∈ sM ∪ sH, SV90.Moment.area (U i) (V i)) ≤ 373872 / 100000 * H)
    (hTH : μ * (∑ i ∈ sH, SV90.Moment.area (U i) (V i)) ≤ 69315 / 100000 * H)
    (hQM : SV90.Moment.fourthMean sM U V (fun _ p m => SV90.Bands.weight (N - p * m)) C μ ≤
      25 / 16)
    (hQH : SV90.Moment.fourthMean sH U V (fun _ p m => SV90.Bands.weight (N - p * m)) C μ ≤
      109 / 10) :
    12 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  let W := fun (_ : κ) (p m : ℕ) => SV90.Bands.weight (N - p * m)
  have haM : ∀ i ∈ sM, 0 < SV90.Moment.area (U i) (V i) :=
    fun i hi => ha i (mem_union_left sH hi)
  have haH : ∀ i ∈ sH, 0 < SV90.Moment.area (U i) (V i) :=
    fun i hi => ha i (mem_union_right sM hi)
  have hnumM : (25 / 16 : ℝ) * C ≤ (112110 / 100000 : ℝ) ^ 4 := by linarith only [hCup]
  have hnumH : (109 / 10 : ℝ) * C ≤ (182198 / 100000 : ℝ) ^ 4 := by linarith only [hCup]
  have hcM := fourth_band_charge_le sM U V W haM hC hμ (d := 112110 / 100000)
    (by norm_num) hnumM hQM
  have hcH := fourth_band_charge_le sH U V W haH hC hμ (d := 182198 / 100000)
    (by norm_num) hnumH hQH
  have harea : (∑ i ∈ sM ∪ sH, SV90.Moment.area (U i) (V i)) =
      (∑ i ∈ sM, SV90.Moment.area (U i) (V i)) + ∑ i ∈ sH, SV90.Moment.area (U i) (V i) :=
    sum_union hdisj
  have hbill : (∑ t ∈ (sM ∪ sH).biUnion (fun i => U i ×ˢ V i), SV90.Sieve.cell N t) ≤
      (∑ i ∈ sM, |SV90.Moment.mass (U i) (V i) (W i)|) +
        ∑ i ∈ sH, |SV90.Moment.mass (U i) (V i) (W i)| := by
    rw [sum_biUnion hd, sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      rw [sum_product]
      exact le_abs_self (SV90.Moment.mass (U i) (V i) (W i))
    · refine sum_le_sum fun i _ => ?_
      rw [sum_product]
      exact le_abs_self (SV90.Moment.mass (U i) (V i) (W i))
  rw [harea, mul_add] at hT
  apply lt_of_lt_of_le _ (mass_le_countP (a := 25) (b := 211) hN)
  rw [budgetP hsub]
  linarith only [hS, hE, hT, hTH, hH, hcM, hcH, hbill]

/-- Split-band fourth-moment budget at `u = 211/25 = 8.44` with pre-sieve `W₀ = 210`
(`C ≤ 1.002936`, `q̄_M ≤ 25/16`, `q̄_H ≤ 45/4`). -/
theorem split_fourth_u844_W210_budget {N : ℕ} (hN : 1 ≤ N) {κ : Type*} (sM sH : Finset κ)
    (U V : κ → Finset ℕ) (hdisj : Disjoint sM sH)
    (ha : ∀ i ∈ sM ∪ sH, 0 < SV90.Moment.area (U i) (V i))
    (hd : ((sM ∪ sH : Finset κ) : Set κ).PairwiseDisjoint (fun i => U i ×ˢ V i))
    (hsub : (sM ∪ sH).biUnion (fun i => U i ×ˢ V i) ⊆ cellsP 25 211 N)
    {H C μ : ℝ} (hH : 0 < H) (hμ : 0 < μ)
    (hC : 0 < C) (hCup : C ≤ 1002936 / 1000000)
    (hS : 467853 / 100000 * H ≤ sieveP 25 211 N)
    (hE : lossP 25 211 N ((sM ∪ sH).biUnion (fun i => U i ×ˢ V i)) ≤ 1 / 100000 * H)
    (hT : μ * (∑ i ∈ sM ∪ sH, SV90.Moment.area (U i) (V i)) ≤ 373872 / 100000 * H)
    (hTH : μ * (∑ i ∈ sH, SV90.Moment.area (U i) (V i)) ≤ 69315 / 100000 * H)
    (hQM : SV90.Moment.fourthMean sM U V (fun _ p m => SV90.Bands.weight (N - p * m)) C μ ≤
      25 / 16)
    (hQH : SV90.Moment.fourthMean sH U V (fun _ p m => SV90.Bands.weight (N - p * m)) C μ ≤
      45 / 4) :
    5 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  let W := fun (_ : κ) (p m : ℕ) => SV90.Bands.weight (N - p * m)
  have haM : ∀ i ∈ sM, 0 < SV90.Moment.area (U i) (V i) :=
    fun i hi => ha i (mem_union_left sH hi)
  have haH : ∀ i ∈ sH, 0 < SV90.Moment.area (U i) (V i) :=
    fun i hi => ha i (mem_union_right sM hi)
  have hnumM : (25 / 16 : ℝ) * C ≤ (111886 / 100000 : ℝ) ^ 4 := by linarith only [hCup]
  have hnumH : (45 / 4 : ℝ) * C ≤ (183282 / 100000 : ℝ) ^ 4 := by linarith only [hCup]
  have hcM := fourth_band_charge_le sM U V W haM hC hμ (d := 111886 / 100000)
    (by norm_num) hnumM hQM
  have hcH := fourth_band_charge_le sH U V W haH hC hμ (d := 183282 / 100000)
    (by norm_num) hnumH hQH
  have harea : (∑ i ∈ sM ∪ sH, SV90.Moment.area (U i) (V i)) =
      (∑ i ∈ sM, SV90.Moment.area (U i) (V i)) + ∑ i ∈ sH, SV90.Moment.area (U i) (V i) :=
    sum_union hdisj
  have hbill : (∑ t ∈ (sM ∪ sH).biUnion (fun i => U i ×ˢ V i), SV90.Sieve.cell N t) ≤
      (∑ i ∈ sM, |SV90.Moment.mass (U i) (V i) (W i)|) +
        ∑ i ∈ sH, |SV90.Moment.mass (U i) (V i) (W i)| := by
    rw [sum_biUnion hd, sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      rw [sum_product]
      exact le_abs_self (SV90.Moment.mass (U i) (V i) (W i))
    · refine sum_le_sum fun i _ => ?_
      rw [sum_product]
      exact le_abs_self (SV90.Moment.mass (U i) (V i) (W i))
  rw [harea, mul_add] at hT
  apply lt_of_lt_of_le _ (mass_le_countP (a := 25) (b := 211) hN)
  rw [budgetP hsub]
  linarith only [hS, hE, hT, hTH, hH, hcM, hcH, hbill]

/-- Split-band second-moment budget at `u = 89/10 = 8.90` (`K_M ≤ 23/20`, `K_H ≤ 209/50 > 4`). -/
theorem split_pairs_u890_budget {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 496093 / 100000 * H ≤ sieveP 10 89 N)
    (hE : lossP 10 89 N (goodP 10 89 N) ≤ 1 / 100000 * H)
    (hT : μ * SV90.Bands.size N (rowsP 10 89 N) ≤ 399699 / 100000 * H)
    (hV : μ * SV90.Bands.size N (highP 10 89 N) ≤ 69315 / 100000 * H)
    (hM : SV90.Bands.K N (mixedP 10 89 N) μ ≤ 23 / 20)
    (hP : SV90.Bands.K N (highP 10 89 N) μ ≤ 209 / 50) :
    7 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  have hrows : ∀ p ∈ rowsP 10 89 N, 0 < (SV90.Bands.row N p).card :=
    fun _ hp => (mem_filter.mp hp).2.2.2.2
  have hm : ∀ p ∈ mixedP 10 89 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hp : ∀ p ∈ highP 10 89 N, 0 < (SV90.Bands.row N p).card :=
    fun p hp => hrows p (filter_subset _ _ hp)
  have hcm := charge_cap_general hm hμ (c := 23 / 20) (d := 107239 / 100000)
    (by norm_num) (by norm_num) hM
  have hcp := charge_cap_general hp hμ (c := 209 / 50) (d := 204451 / 100000)
    (by norm_num) (by norm_num) hP
  have hsize : SV90.Bands.size N (highP 10 89 N) + SV90.Bands.size N (mixedP 10 89 N) =
      SV90.Bands.size N (rowsP 10 89 N) :=
    sum_filter_add_sum_filter_not (rowsP 10 89 N) (fun p => N ≤ p ^ 3)
      (fun p => ((SV90.Bands.row N p).card : ℝ))
  have hsplit : SV90.Bands.charge N (highP 10 89 N) + SV90.Bands.charge N (mixedP 10 89 N) =
      SV90.Bands.charge N (rowsP 10 89 N) :=
    sum_filter_add_sum_filter_not (rowsP 10 89 N) (fun p => N ≤ p ^ 3) (SV90.Bands.rowMass N)
  rw [← hsize, mul_add] at hT
  apply lt_of_lt_of_le _ (mass_le_countP (a := 10) (b := 89) hN)
  rw [row_identityP]
  linarith only [hS, hE, hT, hV, hH, hcm, hcp, hsplit]

/-- Three-band monotone second-moment budget at `u = 10` (`K_low ≤ 21/20`, `K_3 ≤ 5/4`,
`K_H ≤ 49/10`). -/
theorem triband_pairs_u10_budget {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 560472 / 100000 * H ≤ sieveP 1 10 N)
    (hE : lossP 1 10 N (goodP 1 10 N) ≤ 1 / 100000 * H)
    (hT : μ * SV90.Bands.size N (rowsP 1 10 N) ≤ 461460 / 100000 * H)
    (hT3H : μ * (SV90.Bands.size N (mid3P 1 10 N) + SV90.Bands.size N (highP 1 10 N)) ≤
      124584 / 100000 * H)
    (hTH : μ * SV90.Bands.size N (highP 1 10 N) ≤ 69315 / 100000 * H)
    (hKL : SV90.Bands.K N (lowP 1 10 N) μ ≤ 21 / 20)
    (hK3 : SV90.Bands.K N (mid3P 1 10 N) μ ≤ 5 / 4)
    (hKH : SV90.Bands.K N (highP 1 10 N) μ ≤ 49 / 10) :
    4 / 10000 * H < (SV90.Sieve.ordered N).card * Real.log N := by
  have hKL' : SV90.Bands.K N (lowP 1 10 N) μ ≤ (102470 / 100000 : ℝ) ^ 2 := by
    linarith only [hKL]
  have hK3' : SV90.Bands.K N (mid3P 1 10 N) μ ≤ (111804 / 100000 : ℝ) ^ 2 := by
    linarith only [hK3]
  have hKH' : SV90.Bands.K N (highP 1 10 N) μ ≤ (221360 / 100000 : ℝ) ^ 2 := by
    linarith only [hKH]
  have hch := triband_monotone_charge_le (a := 1) (b := 10) (N := N) hμ
    (dLow := 102470 / 100000) (d3 := 111804 / 100000) (dH := 221360 / 100000)
    (by norm_num) (by norm_num) (by norm_num) hKL' hK3' hKH'
  apply lt_of_lt_of_le _ (mass_le_countP (a := 1) (b := 10) hN)
  rw [row_identityP]
  linarith only [hS, hE, hT, hT3H, hTH, hH, hch]

end SV92.Sieve

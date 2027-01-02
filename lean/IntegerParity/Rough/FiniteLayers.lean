import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.IntervalCases

open Finset ArithmeticFunction
open scoped BigOperators
namespace FifthRoughLayers

theorem pow_cardFactors_le (B : ℕ) :
    ∀ (k m : ℕ), m ≠ 0 → ArithmeticFunction.cardFactors m = k →
      (∀ p : ℕ, Nat.Prime p → p ∣ m → B ≤ p) → B ^ k ≤ m := by
  intro k
  induction k with
  | zero =>
    intro m hm0 _ _
    simp only [pow_zero]
    omega
  | succ k ih =>
    intro m hm0 hk hB
    have hpos : 0 < ArithmeticFunction.cardFactors m := by omega
    have hm1 : 1 < m := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp hpos
    let p : ℕ := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdp : p ∣ m := Nat.minFac_dvd m
    let q : ℕ := m / p
    have hmul : p * q = m := Nat.mul_div_cancel' hdp
    have hq0 : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hmul
      exact hm0 hmul.symm
    have hkq : ArithmeticFunction.cardFactors q = k := by
      have h1 : ArithmeticFunction.cardFactors (p * q) = k + 1 := by rw [hmul, hk]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
          ArithmeticFunction.cardFactors_apply_prime hp] at h1
      omega
    have hBq : ∀ r : ℕ, Nat.Prime r → r ∣ q → B ≤ r := by
      intro r hr hrd
      exact hB r hr (dvd_trans hrd ⟨p, by rw [← hmul, mul_comm]⟩)
    have ihq : B ^ k ≤ q := ih q hq0 hkq hBq
    have hBp : B ≤ p := hB p hp hdp
    calc
      B ^ (k + 1) = B * B ^ k := by ring
      _ ≤ p * q := Nat.mul_le_mul hBp ihq
      _ = m := hmul

def carrier (N : ℕ) := (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
  1 < N-p ∧ N < (N-p).minFac^5)

def layer (S : Finset ℕ) (N k : ℕ) := S.filter (fun p => cardFactors (N-p) = k)

theorem rough_of_mem {N p : ℕ} (hp : p ∈ carrier N) :
    1 < N-p ∧ N-p < (N-p).minFac^5 := by
  obtain ⟨_,_,_,_,hm,h⟩ := mem_filter.mp hp
  exact ⟨hm, (Nat.sub_le N p).trans_lt h⟩

theorem support {m : ℕ} (hm : 1 < m) (hrough : m < m.minFac^5) :
    1 ≤ cardFactors m ∧ cardFactors m ≤ 4 := by
  refine ⟨cardFactors_pos_iff_one_lt.mpr hm,?_⟩
  by_contra! h
  have hb := pow_cardFactors_le m.minFac (cardFactors m) m (by omega) rfl
    (fun p hp hpm => Nat.minFac_le_of_dvd hp.two_le hpm)
  have hpow := Nat.pow_le_pow_right (Nat.minFac_pos m) (show 5 ≤ cardFactors m by omega)
  omega

theorem card_four_layers {N : ℕ} {S : Finset ℕ} (hS : S ⊆ carrier N) :
    S.card = (layer S N 1).card + (layer S N 2).card +
      (layer S N 3).card + (layer S N 4).card := by
  classical
  have ha (p : ℕ) (hp : p ∈ S) :
      (1:ℕ) = (if cardFactors (N-p)=1 then 1 else 0) +
      (if cardFactors (N-p)=2 then 1 else 0) + (if cardFactors (N-p)=3 then 1 else 0) +
      (if cardFactors (N-p)=4 then 1 else 0) := by
    obtain ⟨hm,hr⟩ := rough_of_mem (hS hp)
    obtain ⟨h₁,h₄⟩ := support hm hr
    interval_cases (cardFactors (N-p)) <;> norm_num
  simpa [sum_add_distrib, sum_boole, layer] using
    (sum_congr (s₂:=S) rfl ha)

theorem frozen_iff_signed (N : ℕ) :
    10*(layer (carrier N) N 3).card ≤ 3*(carrier N).card ↔
    7*(layer (carrier N) N 3).card ≤ 3*((layer (carrier N) N 1).card +
      (layer (carrier N) N 2).card + (layer (carrier N) N 4).card) := by
  have h := card_four_layers (N:=N) (Finset.Subset.rfl (s:=carrier N))
  omega

def bandPrimes (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (W m)

def admissible (W : ℕ → ℕ → Prop) : Prop := ∀ m r, W m r → m^2 < r^5 ∧ r^2 < m

theorem prime_in_band_layers {m r : ℕ} (hm : 1 < m) (hr : r.Prime) (hd : r ∣ m)
    (hrough : m < m.minFac^5) (hlo : m^2 < r^5) (hhi : r^2 < m) :
    cardFactors m = 2 ∨ cardFactors m = 3 := by
  let t := m/r
  have eq : r*t=m := Nat.mul_div_cancel' hd
  have ht : t ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
  have hlen := cardFactors_mul hr.ne_zero ht
  rw [eq, cardFactors_apply_prime hr] at hlen
  have hsub : t ∣ m := ⟨r, by rw [←eq,mul_comm]⟩
  have htbig : 1 < t := by
    by_cases ht1 : t=1
    · rw [ht1,mul_one] at eq
      nlinarith [hr.two_le]
    · exact lt_of_le_of_ne (Nat.pos_of_ne_zero ht) (Ne.symm ht1)
  have hpos := cardFactors_pos_iff_one_lt.mpr htbig
  have hu := (support hm hrough).2
  by_contra! hh
  have hk : cardFactors t = 3 := by omega
  have hmin := pow_cardFactors_le m.minFac 3 t ht hk
    (fun q hq hqt => Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqt hsub))
  have h3 : m^3 < t^5 := calc
    _ < (m.minFac^5)^3 := Nat.pow_lt_pow_left hrough (by decide)
    _ = (m.minFac^3)^5 := by ring
    _ ≤ t^5 := Nat.pow_le_pow_left hmin _
  have hab : m^2*m^3 < r^5*t^5 := Nat.mul_lt_mul_of_lt_of_lt hlo h3
  rw [← mul_pow,eq,←pow_add] at hab
  exact (lt_irrefl _ hab)

theorem band_semiprime_lower_factor {m r : ℕ} (hm : 1 < m) (hr : r.Prime) (hd : r ∣ m)
    (hk : cardFactors m=2) (hhi : r^2 < m) : (m/r).Prime ∧ r < m/r := by
  have eq := Nat.mul_div_cancel' hd
  have ht : m/r ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
  have he := cardFactors_mul hr.ne_zero ht
  rw [eq,hk,cardFactors_apply_prime hr] at he
  refine ⟨cardFactors_eq_one_iff_prime.mp (by omega), ?_⟩
  by_contra! h
  have hh := Nat.mul_le_mul_left r h
  rw [eq] at hh
  nlinarith only [hhi,hh]

theorem band_triple_largest_factor {m r : ℕ} (hm : 1 < m) (hr : r.Prime) (hd : r ∣ m)
    (hrough : m < m.minFac^5) (hk : cardFactors m=3) (hlo : m^2 < r^5) :
    ∀ s : ℕ, s.Prime → s ∣ m/r → s < r := by
  intro s hs hsd
  by_contra! hrs
  obtain ⟨t,ht⟩ := hsd
  have eq : r*s*t = m := by rw [mul_assoc, ← ht, Nat.mul_div_cancel' hd]
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
  have he := cardFactors_mul (mul_ne_zero hr.ne_zero hs.ne_zero) ht0
  rw [eq,hk,cardFactors_mul hr.ne_zero hs.ne_zero, cardFactors_apply_prime hs,
    cardFactors_apply_prime hr] at he
  have htp : t.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
  have hdt : t ∣ m := ⟨r*s, by rw [←eq,mul_comm]⟩
  have hsmall := hrough.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd htp.two_le hdt) 5)
  have hslo := hlo.trans_le (Nat.pow_le_pow_left hrs 5)
  have hfalse : m^5 < m^5 := calc
    _ = m^2*m^2*m := by ring
    _ < (r^5*s^5)*t^5 := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hlo hslo) hsmall
    _ = (r*s*t)^5 := by ring
    _ = _ := by rw [eq]
  exact (lt_irrefl _ hfalse)

theorem band_unique {m r s : ℕ} (hm : 1 < m) (hrough : m < m.minFac^5)
    (hr : r.Prime) (hs : s.Prime) (hdr : r ∣ m) (hds : s ∣ m)
    (hrlo : m^2 < r^5) (hrhi : r^2 < m) (hslo : m^2 < s^5) (hshi : s^2 < m) : r = s := by
  by_contra hne
  have hc := (Nat.coprime_primes hr hs).mpr hne
  obtain ⟨t, ht⟩ := hc.mul_dvd_of_dvd_of_dvd hdr hds
  by_cases ht1 : t=1
  · rw [ht1,mul_one] at ht
    rw [ht] at hrhi hshi
    nlinarith only [hrhi,hshi,sq_nonneg ((r:ℤ)-(s:ℤ))]
  · have ht0 : 0<t := by
      by_contra! h
      have htzero : t=0 := Nat.eq_zero_of_le_zero h
      have hmzero : m=0 := by simpa [htzero] using ht
      omega
    have ht2 : 2 ≤ t := by omega
    have hdm : t ∣ m := ⟨r*s, by rw [ht,mul_comm]⟩
    have hmm := Nat.minFac_le_of_dvd ht2 hdm
    have htlo := hrough.trans_le (Nat.pow_le_pow_left hmm 5)
    have hrs := Nat.mul_lt_mul_of_lt_of_lt hrlo hslo
    have hlast := Nat.mul_lt_mul_of_lt_of_lt hrs htlo
    have hf : m^5 < m^5 := calc
      _ = (m^2*m^2)*m := by ring
      _ < (r^5*s^5)*t^5 := hlast
      _ = (r*s*t)^5 := by ring
      _ = _ := by rw [← ht]
    exact (lt_irrefl _ hf)

noncomputable def realBand (β : ℝ) (m r : ℕ) : Prop := (m:ℝ)^β < r ∧ r^2 < m

theorem realBand_admissible {β : ℝ} (hβ : 2/5 ≤ β) : admissible (realBand β) := by
  intro m r ⟨hlo,hhi⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h := (Real.rpow_le_rpow_of_exponent_le hm hβ).trans_lt hlo
  have h5 := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ)≠0)
  rw [← Real.rpow_natCast (x := (m:ℝ)^(2/5:ℝ)), ← Real.rpow_mul (by positivity)] at h5
  norm_num at h5
  exact ⟨by exact_mod_cast h5, hhi⟩

def occupied (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (S : Finset ℕ) (N k : ℕ) :=
  S.filter (fun p => cardFactors (N-p)=k ∧ (bandPrimes W (N-p)).Nonempty)

theorem band_sum_exact {N : ℕ} {S : Finset ℕ} (hS : S ⊆ carrier N)
    (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (hW : admissible W) :
    ∑ p ∈ S, (bandPrimes W (N-p)).card = (occupied W S N 2).card + (occupied W S N 3).card := by
  classical
  have hpt (p : ℕ) (hp : p∈S) :
      (bandPrimes W (N-p)).card = (if cardFactors (N-p)=2 ∧ (bandPrimes W (N-p)).Nonempty then 1 else 0) +
      (if cardFactors (N-p)=3 ∧ (bandPrimes W (N-p)).Nonempty then 1 else 0) := by
    let m := N-p
    have ⟨hm,hrough⟩ := rough_of_mem (hS hp)
    let B := bandPrimes W m
    have hmem (r) (hr : r∈B) : r.Prime ∧ r ∣ m ∧ m^2 < r^5 ∧ r^2 < m := by
      obtain ⟨hrf,hwr⟩ := mem_filter.mp hr
      exact ⟨Nat.prime_of_mem_primeFactors hrf, Nat.dvd_of_mem_primeFactors hrf,hW m r hwr⟩
    have hB : B.card ≤ 1 := Finset.card_le_one.mpr (by
      intro r hr s hs
      obtain ⟨hrp,hrd,hlo,hhi⟩ := hmem _ hr
      obtain ⟨hsp,hsd,hslo,hshi⟩ := hmem _ hs
      exact band_unique hm hrough hrp hsp hrd hsd hlo hhi hslo hshi)
    change B.card = (if cardFactors m = 2 ∧ B.Nonempty then 1 else 0) +
      (if cardFactors m = 3 ∧ B.Nonempty then 1 else 0)
    by_cases hne : B.Nonempty
    · obtain ⟨r,hr⟩ := hne
      obtain ⟨hrp,hrd,hlo,hhi⟩ := hmem _ hr
      have hc : B.card=1 := Nat.le_antisymm hB (Finset.card_pos.mpr ⟨r,hr⟩)
      obtain h|h := prime_in_band_layers (m:=m) hm hrp hrd hrough hlo hhi <;> simp [hc,h,show B.Nonempty from ⟨r,hr⟩]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  simpa [sum_add_distrib, Finset.sum_boole, occupied] using (sum_congr (s₂:=S) rfl hpt)

theorem split_repeated (N k : ℕ) :
    (layer (carrier N) N k).card =
      ((layer (carrier N) N k).filter (fun p => Squarefree (N-p))).card +
      ((layer (carrier N) N k).filter (fun p => ¬Squarefree (N-p))).card := by
  exact (Finset.card_filter_add_card_filter_not ..).symm

theorem signed_with_band {N : ℕ} {S : Finset ℕ} (hS : S ⊆ carrier N)
    (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (hW : admissible W) :
    3*(S.card:ℤ) - 10*(layer S N 3).card =
      3*((layer S N 1).card + ((layer S N 2).card - ((occupied W S N 2).card:ℤ)) +
          (layer S N 4).card) - 7*((layer S N 3).card - ((occupied W S N 3).card:ℤ)) +
          3*((∑ p ∈ S, (bandPrimes W (N-p)).card):ℕ) - 10*(occupied W S N 3).card := by
  have hc := card_four_layers hS
  have hb := band_sum_exact hS W hW
  omega

theorem squarefree_transfer {N : ℕ} :
    let S := (carrier N).filter (fun p => Squarefree (N-p))
    let D := (carrier N).filter (fun p => ¬Squarefree (N-p))
    3*((carrier N).card:ℤ)-10*(layer (carrier N) N 3).card =
      (3*(S.card:ℤ)-10*(layer S N 3).card) + (3*(D.card:ℤ)-10*(layer D N 3).card) := by
  dsimp only
  have hC := Finset.card_filter_add_card_filter_not (fun p => Squarefree (N-p)) (s:=carrier N)
  have hT := Finset.card_filter_add_card_filter_not (fun p => Squarefree (N-p)) (s:=layer (carrier N) N 3)
  simp only [layer, filter_filter, and_comm] at hT ⊢
  omega

theorem liouville_layers {N : ℕ} {S : Finset ℕ} (hS : S ⊆ carrier N) :
    ∑ p ∈ S, liouville (N-p) =
      -((layer S N 1).card:ℤ) + (layer S N 2).card - (layer S N 3).card + (layer S N 4).card := by
  have hp (p : ℕ) (hp : p ∈ S) : liouville (N-p) =
      -(if cardFactors (N-p)=1 then 1 else 0) + (if cardFactors (N-p)=2 then 1 else 0) -
      (if cardFactors (N-p)=3 then 1 else 0) + (if cardFactors (N-p)=4 then 1 else 0) := by
    obtain ⟨hm,hr⟩ := rough_of_mem (hS hp)
    obtain ⟨h₁,h₄⟩ := support hm hr
    rw [liouville_apply (by omega)]
    interval_cases (cardFactors (N-p)) <;> norm_num
  simpa [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_boole, layer] using
    (sum_congr (s₂:=S) rfl hp)

theorem prime_layer (N : ℕ) (S : Finset ℕ) :
    S.filter (fun p => (N-p).Prime) = layer S N 1 := by
  ext p
  simp [layer, cardFactors_eq_one_iff_prime]

theorem parity_budget_iff_frozen (N : ℕ) :
    2*((carrier N).card:ℤ) ≤ 5*(∑ p ∈ carrier N, liouville (N-p)) +
      10*(((carrier N).filter (fun p => (N-p).Prime)).card:ℤ) ↔
    10*(layer (carrier N) N 3).card ≤ 3*(carrier N).card := by
  rw [liouville_layers (Finset.Subset.rfl (s:=carrier N)), prime_layer]
  have h := card_four_layers (N:=N) (Finset.Subset.rfl (s:=carrier N))
  omega

end FifthRoughLayers

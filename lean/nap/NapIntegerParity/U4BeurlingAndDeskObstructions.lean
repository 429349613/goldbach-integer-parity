import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# `U4BeurlingCapacityObstruction`, `B22` `U = 5` 4-Cycle Witness & Desk Parity X-Ray

Author: `nap`

Contents:
1. Theorem 1.1 core for `U4BeurlingCapacityObstruction`:
   - `goldbach_hitting_selberg_lower`
   - `small_prime_part_card_bound` (plus `a2_mem_semiprime_of_gt_cbrt`)
   - `selberg_char_orthogonality_transfer`
   - `u4_beurling_master_obstruction` and `u4_beurling_contradiction_of_rich_goldbach`
2. Exact real-integer `B22` `U = 5` per-divisor 4-cycle witness at `N = 1171986337612`
   with genuine Lean `Nat.Prime` proofs of `905206387, 909548623, 3759919, 3475711` via
   `lucas_primality` + verified binary-exponentiation certificates (zero `decide` on big ints,
   zero `native_decide`).
3. Desk parity X-ray exact identities:
   - `dyadic_cell_reflected_identity` (and multi-cell sum version)
   - `two_positive_weights_omega_layer_identity`
   - `product_square_parity_lock` (energy gap, finite-sum identity, and generalized-exponential
     `T_2(β)` closed form with sign flip between `β = 1/2, 4` and `β = 5`).
-/

namespace NapIntegerParity

open scoped BigOperators
open ArithmeticFunction

/-! ## Section 1: Theorem 1.1 Core for `U4BeurlingCapacityObstruction` -/

/-- Full set of Goldbach representations `p + (H - p) = H` with `p < H`. -/
def fullGoldbachPairs (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p.Prime ∧ (H - p).Prime)

/-- Goldbach pairs avoiding small primes `≤ Q0` on both sides. -/
def goldbachPairs (H Q0 : ℕ) : Finset ℕ :=
  (Finset.Icc (Q0 + 1) (H - Q0 - 1)).filter (fun p => p.Prime ∧ (H - p).Prime)

/-- Small-prime tail bound relating `fullGoldbachPairs` and `goldbachPairs`. -/
theorem fullGoldbachPairs_card_le_add_tail (H Q0 : ℕ) :
    (fullGoldbachPairs H).card ≤ (goldbachPairs H Q0).card + 2 * Q0 := by
  set G := goldbachPairs H Q0
  set L := Finset.Icc 1 Q0
  set U := (Finset.Icc 1 Q0).image (fun k => H - k)
  have hsub : fullGoldbachPairs H ⊆ G ∪ (L ∪ U) := by
    intro p hp
    simp only [fullGoldbachPairs, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpH, hp_prime, hq_prime⟩
    by_cases h1 : p ≤ Q0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_Icc.mpr ⟨hp_prime.pos, h1⟩))
    · by_cases h2 : H - p ≤ Q0
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_image]
        exact ⟨H - p, Finset.mem_Icc.mpr ⟨hq_prime.pos, h2⟩, by omega⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_prime, hq_prime⟩)
  calc (fullGoldbachPairs H).card
      ≤ (G ∪ (L ∪ U)).card := Finset.card_le_card hsub
    _ ≤ G.card + (L ∪ U).card := Finset.card_union_le _ _
    _ ≤ G.card + (L.card + U.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ G.card + (L.card + L.card) := Nat.add_le_add_left (Nat.add_le_add_left Finset.card_image_le _) _
    _ = G.card + 2 * Q0 := by simp [L]; ring

/-- Selberg hitting lower bound: under `(H1)`, `2 * ∑_{p ∈ D_H} W(H - p) ≥ |goldbachPairs H Q0|`. -/
theorem goldbach_hitting_selberg_lower
    {H Q0 : ℕ} {D_H A_H : Finset ℕ} {W : ℕ → ℝ}
    (hH1 : ∀ x ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           ∀ y ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           x + y ≠ H)
    (hW_nonneg : ∀ n : ℕ, 0 ≤ W n)
    (hW_prime : ∀ p : ℕ, p.Prime → Q0 < p → W p = 1) :
    ((goldbachPairs H Q0).card : ℝ) ≤ 2 * ∑ p ∈ D_H, W (H - p) := by
  set G := goldbachPairs H Q0
  set GD := G ∩ D_H
  have hcover : G ⊆ GD ∪ GD.image (fun p => H - p) := by
    intro p hp
    simp only [G, goldbachPairs, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hp_prime, hq_prime⟩
    have hp_lt : p < H := by omega
    have hq_lt : H - p < H := by omega
    have hq_mem : H - p ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq_prime, by rwa [Nat.sub_sub_self (le_of_lt hp_lt)]⟩
    have hhit : p ∈ D_H ∨ H - p ∈ D_H := by
      by_contra hno
      push Not at hno
      have hx : p ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp_prime⟩, hno.1⟩)
      have hy : H - p ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_prime⟩, hno.2⟩)
      exact hH1 p hx (H - p) hy (by omega)
    rcases hhit with hpD | hqD
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hp_prime, hq_prime⟩, hpD⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      exact ⟨H - p, Finset.mem_inter.mpr ⟨hq_mem, hqD⟩, Nat.sub_sub_self (le_of_lt hp_lt)⟩
  have hcard_nat : G.card ≤ 2 * GD.card := by
    calc G.card ≤ (GD ∪ GD.image (fun p => H - p)).card := Finset.card_le_card hcover
      _ ≤ GD.card + (GD.image (fun p => H - p)).card := Finset.card_union_le _ _
      _ ≤ GD.card + GD.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * GD.card := by ring
  have hcard_real : (G.card : ℝ) ≤ 2 * (GD.card : ℝ) := by exact_mod_cast hcard_nat
  have hsum_GD : (GD.card : ℝ) = ∑ p ∈ GD, W (H - p) := by
    calc (GD.card : ℝ) = ∑ _p ∈ GD, (1 : ℝ) := by simp
      _ = ∑ p ∈ GD, W (H - p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpG := (Finset.mem_inter.mp hp).1
        simp only [G, goldbachPairs, Finset.mem_filter, Finset.mem_Icc] at hpG
        exact (hW_prime (H - p) hpG.2.2 (by omega)).symm
  have hsum_le : ∑ p ∈ GD, W (H - p) ≤ ∑ p ∈ D_H, W (H - p) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => hW_nonneg (H - n))
  linarith

open scoped Classical in
/-- Small-prime factor partition `A_1 = {a ∈ A_H : ∃ q ≤ Z prime, q ∣ a}`. -/
noncomputable def smallPrimePart (Z : ℕ) (A_H : Finset ℕ) : Finset ℕ :=
  A_H.filter (fun a => ∃ q ∈ (Finset.Icc 2 Z).filter Nat.Prime, q ∣ a)

open scoped Classical in
/-- Large-prime factor partition `A_2 = A_H \ A_1`. -/
noncomputable def roughPart (Z : ℕ) (A_H : Finset ℕ) : Finset ℕ :=
  A_H.filter (fun a => ¬ ∃ q ∈ (Finset.Icc 2 Z).filter Nat.Prime, q ∣ a)

open scoped Classical in
/-- Exact partition identity `|A_1| + |A_2| = |A_H|`. -/
theorem card_smallPrimePart_add_roughPart (Z : ℕ) (A_H : Finset ℕ) :
    (smallPrimePart Z A_H).card + (roughPart Z A_H).card = A_H.card := by
  unfold smallPrimePart roughPart
  convert Finset.card_filter_add_card_filter_not (s := A_H)
    (p := fun a => ∃ q ∈ (Finset.Icc 2 Z).filter Nat.Prime, q ∣ a)

/-- Small-prime part cardinality bound: `|A_1| ≤ π(Z) * (1 + B_char)`. -/
theorem small_prime_part_card_bound
    {H Z : ℕ} {D_H A_H : Finset ℕ} {B_char : ℝ}
    (hD_sub : D_H ⊆ (Finset.range H).filter Nat.Prime)
    (_hB_nonneg : 0 ≤ B_char)
    (hchar : ∀ q ∈ (Finset.Icc 2 Z).filter Nat.Prime,
      ((A_H.filter (fun a => q ∣ a)).card : ℝ) ≤
        ((D_H.filter (fun p => q ∣ p)).card : ℝ) + B_char) :
    ((smallPrimePart Z A_H).card : ℝ) ≤
      (((Finset.Icc 2 Z).filter Nat.Prime).card : ℝ) * (1 + B_char) := by
  set Pz := (Finset.Icc 2 Z).filter Nat.Prime
  have hsub : smallPrimePart Z A_H ⊆ Pz.biUnion (fun q => A_H.filter (fun a => q ∣ a)) := by
    intro a ha
    simp only [smallPrimePart, Finset.mem_filter] at ha
    obtain ⟨haA, q, hqP, hqa⟩ := ha
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr hqP, Finset.mem_filter.mpr ⟨haA, hqa⟩⟩
  have hcard_nat : (smallPrimePart Z A_H).card ≤ ∑ q ∈ Pz, (A_H.filter (fun a => q ∣ a)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_real : ((smallPrimePart Z A_H).card : ℝ) ≤
      ∑ q ∈ Pz, ((A_H.filter (fun a => q ∣ a)).card : ℝ) := by exact_mod_cast hcard_nat
  have hterm : ∀ q ∈ Pz, ((A_H.filter (fun a => q ∣ a)).card : ℝ) ≤ 1 + B_char := by
    intro q hq
    have hq_p : q.Prime := (Finset.mem_filter.mp hq).2
    have hD_le_one : (D_H.filter (fun p => q ∣ p)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p1 hp1 p2 hp2 => ?_
      have hp1_p : p1.Prime := (Finset.mem_filter.mp (hD_sub (Finset.mem_filter.mp hp1).1)).2
      have hp2_p : p2.Prime := (Finset.mem_filter.mp (hD_sub (Finset.mem_filter.mp hp2).1)).2
      have hd1 : q ∣ p1 := (Finset.mem_filter.mp hp1).2
      have hd2 : q ∣ p2 := (Finset.mem_filter.mp hp2).2
      have e1 : p1 = q := ((hp1_p.eq_one_or_self_of_dvd q hd1).resolve_left hq_p.ne_one).symm
      have e2 : p2 = q := ((hp2_p.eq_one_or_self_of_dvd q hd2).resolve_left hq_p.ne_one).symm
      exact e1.trans e2.symm
    have hD_r : ((D_H.filter (fun p => q ∣ p)).card : ℝ) ≤ 1 := by exact_mod_cast hD_le_one
    linarith [hchar q hq]
  have hsum := Finset.sum_le_sum hterm
  calc ((smallPrimePart Z A_H).card : ℝ)
      ≤ ∑ q ∈ Pz, ((A_H.filter (fun a => q ∣ a)).card : ℝ) := hcard_real
    _ ≤ ∑ _q ∈ Pz, (1 + B_char) := hsum
    _ = (Pz.card : ℝ) * (1 + B_char) := by simp [Finset.sum_const]; ring

open scoped Classical in
/-- Every composite `a ∈ A_2` with `2 ≤ a < H ≤ Z^3` is a semiprime `p1 * p2` with `Z < p1 ≤ p2`. -/
theorem a2_mem_semiprime_of_gt_cbrt
    {H Z a : ℕ} {A_H : Finset ℕ}
    (ha : a ∈ roughPart Z A_H)
    (ha_ge : 2 ≤ a) (ha_lt : a < H) (ha_comp : ¬ a.Prime)
    (hZ3 : H ≤ Z ^ 3) :
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ Z < p1 ∧ p1 ≤ p2 ∧ a = p1 * p2 := by
  have hno : ∀ q : ℕ, q.Prime → q ∣ a → Z < q := by
    intro q hq hqa
    by_contra hle
    unfold roughPart at ha
    simp only [Finset.mem_filter] at ha
    exact ha.2 ⟨q, ⟨Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_of_not_lt hle⟩, hq⟩, hqa⟩
  set p1 := a.minFac
  have hp1 : p1.Prime := Nat.minFac_prime (by omega)
  have hp1_dvd : p1 ∣ a := Nat.minFac_dvd a
  have hp1_gt : Z < p1 := hno p1 hp1 hp1_dvd
  set k := a / p1
  have ha_eq : a = p1 * k := (Nat.mul_div_cancel' hp1_dvd).symm
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk1 : k = 1 := by
      rcases Nat.eq_zero_or_pos k with hz | hpos
      · exfalso; rw [hz, mul_zero] at ha_eq; omega
      · exact le_antisymm (Nat.le_of_not_lt hle) hpos
    rw [hk1, mul_one] at ha_eq
    exact ha_comp (ha_eq ▸ hp1)
  have hp1_le_k : p1 ≤ k := Nat.minFac_le_of_dvd hk_gt1 (by rw [ha_eq]; exact dvd_mul_left k p1)
  have hk_prime : k.Prime := by
    by_contra hk_np
    set q := k.minFac
    have hq_p : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_gt : Z < q := hno q hq_p (dvd_trans hq_dvd_k (by rw [ha_eq]; exact dvd_mul_left k p1))
    have hq_sq : q * q ≤ k := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hk_np
    have hZ_cube : Z ^ 3 < a := by
      rw [ha_eq]
      have h1 : Z * Z < q * q := Nat.mul_lt_mul'' hq_gt hq_gt
      have h2 : Z * (Z * Z) < p1 * (q * q) := Nat.mul_lt_mul'' hp1_gt h1
      calc Z ^ 3 = Z * (Z * Z) := by ring
        _ < p1 * (q * q) := h2
        _ ≤ p1 * k := Nat.mul_le_mul_left p1 hq_sq
    omega
  exact ⟨p1, k, hp1, hk_prime, hp1_gt, hp1_le_k, ha_eq⟩

/-- Selberg character-orthogonality transfer bound:
`|∑_{a ∈ A_H} W(H - a) - ∑_{p ∈ D_H} W(H - p)| ≤ E * ∑_{q ∈ Q_set} |c q|`. -/
theorem selberg_char_orthogonality_transfer
    {H : ℕ} {A_H D_H Q_set : Finset ℕ} {W c : ℕ → ℝ} {E : ℝ}
    (hW : ∀ n : ℕ, n < H → W (H - n) = ∑ q ∈ Q_set, c q * if q ∣ (H - n) then (1 : ℝ) else 0)
    (hA_lt : ∀ a ∈ A_H, a < H)
    (hD_lt : ∀ p ∈ D_H, p < H)
    (hE : ∀ q ∈ Q_set,
      |(∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
       (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0)| ≤ E) :
    |(∑ a ∈ A_H, W (H - a)) - (∑ p ∈ D_H, W (H - p))| ≤ E * ∑ q ∈ Q_set, |c q| := by
  have hsumA : ∑ a ∈ A_H, W (H - a) =
      ∑ q ∈ Q_set, c q * ∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0 := by
    trans ∑ a ∈ A_H, ∑ q ∈ Q_set, c q * if q ∣ (H - a) then (1 : ℝ) else 0
    · exact Finset.sum_congr rfl fun a ha => hW a (hA_lt a ha)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have hsumD : ∑ p ∈ D_H, W (H - p) =
      ∑ q ∈ Q_set, c q * ∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0 := by
    trans ∑ p ∈ D_H, ∑ q ∈ Q_set, c q * if q ∣ (H - p) then (1 : ℝ) else 0
    · exact Finset.sum_congr rfl fun p hp => hW p (hD_lt p hp)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  rw [hsumA, hsumD, ← Finset.sum_sub_distrib]
  calc |∑ q ∈ Q_set,
          (c q * (∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
           c q * (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0))|
      ≤ ∑ q ∈ Q_set,
          |c q * (∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
           c q * (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ Q_set,
          |c q| * |(∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
                   (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0)| := by
        refine Finset.sum_congr rfl fun q _ => by rw [← mul_sub, abs_mul]
    _ ≤ ∑ q ∈ Q_set, |c q| * E := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hE q hq) (abs_nonneg _)
    _ = E * ∑ q ∈ Q_set, |c q| := by rw [← Finset.sum_mul, mul_comm]

/-- End-to-end master obstruction theorem (`Theorem 1.1` assembly for `U4BeurlingCapacityObstruction`). -/
theorem u4_beurling_master_obstruction
    {H Q0 Z : ℕ} {D_H A_H Q_set : Finset ℕ} {W c : ℕ → ℝ}
    {B_char E E_A1 E_A2 B_A2 small_primes : ℝ}
    (hD_sub : D_H ⊆ (Finset.range H).filter Nat.Prime)
    (hA_lt : ∀ a ∈ A_H, a < H)
    (h_eq_card : D_H.card = A_H.card)
    (hH1 : ∀ x ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           ∀ y ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           x + y ≠ H)
    (hW_nonneg : ∀ n : ℕ, 0 ≤ W n)
    (hW_prime : ∀ p : ℕ, p.Prime → Q0 < p → W p = 1)
    (hW_exp : ∀ n : ℕ, n < H → W (H - n) = ∑ q ∈ Q_set, c q * if q ∣ (H - n) then (1 : ℝ) else 0)
    (hE : ∀ q ∈ Q_set,
      |(∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
       (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0)| ≤ E)
    (hB_nonneg : 0 ≤ B_char)
    (hchar : ∀ q ∈ (Finset.Icc 2 Z).filter Nat.Prime,
      ((A_H.filter (fun a => q ∣ a)).card : ℝ) ≤
        ((D_H.filter (fun p => q ∣ p)).card : ℝ) + B_char)
    (h_A1_upper : ∑ a ∈ smallPrimePart Z A_H, W (H - a) ≤ E_A1)
    (h_A2_upper : ∑ a ∈ roughPart Z A_H, W (H - a) ≤ E_A2)
    (h_A2_card : ((roughPart Z A_H).card : ℝ) ≤ B_A2)
    (h_small_tail : ((fullGoldbachPairs H).card : ℝ) ≤ ((goldbachPairs H Q0).card : ℝ) + 2 * small_primes) :
    ((fullGoldbachPairs H).card : ℝ) ≤ 2 * (E * (∑ q ∈ Q_set, |c q|) + E_A1 + E_A2 + small_primes) ∧
    (D_H.card : ℝ) ≤ (((Finset.Icc 2 Z).filter Nat.Prime).card : ℝ) * (1 + B_char) + B_A2 := by
  have hD_lt : ∀ p ∈ D_H, p < H := fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp (hD_sub hp)).1
  have h_hit := goldbach_hitting_selberg_lower hH1 hW_nonneg hW_prime
  have h_tr := selberg_char_orthogonality_transfer hW_exp hA_lt hD_lt hE
  have h_split_sum : ∑ a ∈ A_H, W (H - a) =
      (∑ a ∈ smallPrimePart Z A_H, W (H - a)) + (∑ a ∈ roughPart Z A_H, W (H - a)) := by
    unfold smallPrimePart roughPart
    convert (Finset.sum_filter_add_sum_filter_not A_H
      (fun a => ∃ q ∈ (Finset.Icc 2 Z).filter Nat.Prime, q ∣ a)
      (fun a => W (H - a))).symm
  have h_tr_upper : ∑ p ∈ D_H, W (H - p) ≤
      (∑ a ∈ A_H, W (H - a)) + E * ∑ q ∈ Q_set, |c q| := by
    linarith [(abs_le.mp h_tr).1]
  have h_A1_card := small_prime_part_card_bound hD_sub hB_nonneg hchar
  have h_card_split : (A_H.card : ℝ) =
      ((smallPrimePart Z A_H).card : ℝ) + ((roughPart Z A_H).card : ℝ) := by
    exact_mod_cast (card_smallPrimePart_add_roughPart Z A_H).symm
  have hD_eq_A : (D_H.card : ℝ) = (A_H.card : ℝ) := by exact_mod_cast h_eq_card
  exact ⟨by linarith, by linarith⟩

/-- Immediate vacuous closure on every Goldbach-rich even `H`. -/
theorem u4_beurling_contradiction_of_rich_goldbach
    {H Q0 Z : ℕ} {D_H A_H Q_set : Finset ℕ} {W c : ℕ → ℝ}
    {B_char E E_A1 E_A2 B_A2 small_primes : ℝ}
    (hD_sub : D_H ⊆ (Finset.range H).filter Nat.Prime)
    (hA_lt : ∀ a ∈ A_H, a < H)
    (h_eq_card : D_H.card = A_H.card)
    (hH1 : ∀ x ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           ∀ y ∈ (((Finset.range H).filter Nat.Prime) \ D_H) ∪ A_H,
           x + y ≠ H)
    (hW_nonneg : ∀ n : ℕ, 0 ≤ W n)
    (hW_prime : ∀ p : ℕ, p.Prime → Q0 < p → W p = 1)
    (hW_exp : ∀ n : ℕ, n < H → W (H - n) = ∑ q ∈ Q_set, c q * if q ∣ (H - n) then (1 : ℝ) else 0)
    (hE : ∀ q ∈ Q_set,
      |(∑ a ∈ A_H, if q ∣ (H - a) then (1 : ℝ) else 0) -
       (∑ p ∈ D_H, if q ∣ (H - p) then (1 : ℝ) else 0)| ≤ E)
    (hB_nonneg : 0 ≤ B_char)
    (hchar : ∀ q ∈ (Finset.Icc 2 Z).filter Nat.Prime,
      ((A_H.filter (fun a => q ∣ a)).card : ℝ) ≤
        ((D_H.filter (fun p => q ∣ p)).card : ℝ) + B_char)
    (h_A1_upper : ∑ a ∈ smallPrimePart Z A_H, W (H - a) ≤ E_A1)
    (h_A2_upper : ∑ a ∈ roughPart Z A_H, W (H - a) ≤ E_A2)
    (h_A2_card : ((roughPart Z A_H).card : ℝ) ≤ B_A2)
    (h_small_tail : ((fullGoldbachPairs H).card : ℝ) ≤ ((goldbachPairs H Q0).card : ℝ) + 2 * small_primes)
    (h_rich : 2 * (E * (∑ q ∈ Q_set, |c q|) + E_A1 + E_A2 + small_primes) <
      ((fullGoldbachPairs H).card : ℝ)) :
    False := by
  have h := (u4_beurling_master_obstruction hD_sub hA_lt h_eq_card hH1 hW_nonneg hW_prime
    hW_exp hE hB_nonneg hchar h_A1_upper h_A2_upper h_A2_card h_small_tail).1
  linarith

/-! ## Section 2: `B22` Exact Real-Integer `U = 5` Per-Divisor 4-Cycle Witness -/

/-- Fast binary modular exponentiation accumulator (LSB-first bit list). -/
private def powModList (m : ℕ) : ℕ → ℕ → List Bool → ℕ
  | acc, _, [] => acc % m
  | acc, base, false :: bs => powModList m acc (base * base % m) bs
  | acc, base, true :: bs => powModList m (acc * base % m) (base * base % m) bs

/-- Converts an LSB-first bit list to its natural number value. -/
private def bitsNat : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * bitsNat bs
  | true :: bs => 2 * bitsNat bs + 1

private lemma powModList_spec (m : ℕ) (acc base : ℕ) (bs : List Bool) :
    powModList m acc base bs = (acc * base ^ bitsNat bs) % m := by
  induction bs generalizing acc base with
  | nil => simp [powModList, bitsNat]
  | cons b rest ih =>
    cases b
    · simp only [powModList, bitsNat, ih]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.pow_mul, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_two]
    · simp only [powModList, bitsNat, ih]
      have h1 : (acc * base % m * (base * base % m) ^ bitsNat rest) % m =
          (acc * base * (base * base) ^ bitsNat rest) % m := by
        rw [Nat.mul_mod (acc * base % m), Nat.mod_mod,
            Nat.pow_mod (base * base % m), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [h1]
      congr 1
      have : (base * base) ^ bitsNat rest = base ^ (2 * bitsNat rest) := by
        rw [← pow_two, ← pow_mul]
      rw [this, pow_succ]
      ring

private lemma zmod_pow_eq_of_cert (p a e r : ℕ) [NeZero p] (bs : List Bool)
    (he : bitsNat bs = e) (hr : powModList p 1 a bs = r) :
    (a : ZMod p) ^ e = (r : ZMod p) := by
  have hmod : a ^ e % p = r := by
    have := powModList_spec p 1 a bs
    rw [he, one_mul, hr] at this
    exact this.symm
  calc (a : ZMod p) ^ e = ((a ^ e : ℕ) : ZMod p) := by push_cast; rfl
    _ = ((a ^ e % p : ℕ) : ZMod p) := by rw [← ZMod.natCast_mod]
    _ = (r : ZMod p) := by rw [hmod]

private lemma zmod_natCast_ne_one {p r : ℕ} [Fact (1 < p)] (hlt : r < p) (hne : r ≠ 1) :
    (r : ZMod p) ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hv
  exact hne hv

private lemma dvd_list_prod_of_prime {q : ℕ} (hq : q.Prime) :
    ∀ {ls : List (ℕ × ℕ)}, q ∣ (ls.map (fun x => x.1 ^ x.2)).prod →
      ∃ x ∈ ls, q ∣ x.1
  | [], hd => by simp at hd; exact absurd hd hq.ne_one
  | x :: rest, hd => by
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨x, by simp, hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨y, hy, hyd⟩ := dvd_list_prod_of_prime hq h2
      exact ⟨y, by simp [hy], hyd⟩

private lemma lucas_from_list {p a : ℕ} (hp1 : 1 < p) (qs : List (ℕ × ℕ))
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprimes : ∀ x ∈ qs, x.1.Prime)
    (hfull : (a : ZMod p) ^ (p - 1) = 1)
    (hdivs : ∀ x ∈ qs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (a : ZMod p) hfull fun q hq hd => ?_
  rw [← hprod] at hd
  obtain ⟨x, hx, hqx⟩ := dvd_list_prod_of_prime hq hd
  have hxeq : q = x.1 := ((hprimes x hx).eq_one_or_self_of_dvd q hqx).resolve_left hq.ne_one
  subst hxeq
  exact hdivs x hx

private lemma powModList_nil (m acc base : ℕ) : powModList m acc base [] = acc % m := rfl
private lemma powModList_false (m acc base : ℕ) (bs : List Bool) :
    powModList m acc base (false :: bs) = powModList m acc (base * base % m) bs := rfl
private lemma powModList_true (m acc base : ℕ) (bs : List Bool) :
    powModList m acc base (true :: bs) = powModList m (acc * base % m) (base * base % m) bs := rfl

private lemma bitsNat_nil : bitsNat [] = 0 := rfl
private lemma bitsNat_false (bs : List Bool) : bitsNat (false :: bs) = 2 * bitsNat bs := rfl
private lemma bitsNat_true (bs : List Bool) : bitsNat (true :: bs) = 2 * bitsNat bs + 1 := rfl

local macro "eval_powmod" : tactic =>
  `(tactic| focus (
    repeat (first
      | (rw [powModList_false]; conv_lhs => arg 3; norm_num1)
      | (rw [powModList_true]; (conv_lhs => arg 2; norm_num1); (conv_lhs => arg 3; norm_num1)))
    rw [powModList_nil]))

local macro "eval_bits" : tactic =>
  `(tactic| focus (
    repeat (first | rw [bitsNat_false] | rw [bitsNat_true])
    rw [bitsNat_nil]))

private lemma prime_347621 : Nat.Prime 347621 := by
  have : Fact (1 < 347621) := ⟨by norm_num⟩
  refine lucas_from_list (a := 3) (by norm_num)
    [(2, 2), (5, 1), (7, 1), (13, 1), (191, 1)]
    (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (zmod_pow_eq_of_cert 347621 3 347620 1
      [false, false, true, false, false, true, true, true, true, false, true, true, false, false, true, false, true, false, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 347621 3 (347620 / 2) 347620
          [false, true, false, false, true, true, true, true, false, true, true, false, false, true, false, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 347621 3 (347620 / 5) 192688
          [false, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 347621 3 (347620 / 7) 109772
          [false, false, true, true, true, true, true, true, true, false, false, false, false, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 347621 3 (347620 / 13) 258991
          [false, false, true, false, true, true, true, false, false, false, false, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 347621 3 (347620 / 191) 148910
          [false, false, true, true, true, false, false, false, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

private lemma prime_695243 : Nat.Prime 695243 := by
  have : Fact (1 < 695243) := ⟨by norm_num⟩
  refine lucas_from_list (a := 2) (by norm_num)
    [(2, 1), (347621, 1)]
    (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl
        · norm_num
        · exact prime_347621)
    (zmod_pow_eq_of_cert 695243 2 695242 1
      [false, true, false, true, false, false, true, true, true, true, false, true, true, false, false, true, false, true, false, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · rw [zmod_pow_eq_of_cert 695243 2 (695242 / 2) 695242
          [true, false, true, false, false, true, true, true, true, false, true, true, false, false, true, false, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 695243 2 (695242 / 347621) 4 [false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

/-- Certified primality of `p1 = 905206387` (Lucas certificate, base `3`). -/
theorem b22_p1_prime : Nat.Prime 905206387 := by
  have : Fact (1 < 905206387) := ⟨by norm_num⟩
  refine lucas_from_list (a := 3) (by norm_num)
    [(2, 1), (3, 1), (7, 1), (31, 1), (695243, 1)]
    (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_695243)
    (zmod_pow_eq_of_cert 905206387 3 905206386 1
      [false, true, false, false, true, true, true, false, false, true, false, true, true, false, true, false, false, false, true, false, true, true, true, true, true, false, true, false, true, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 905206387 3 (905206386 / 2) 905206386
          [true, false, false, true, true, true, false, false, true, false, true, true, false, true, false, false, false, true, false, true, true, true, true, true, false, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 905206387 3 (905206386 / 3) 864040496
          [false, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 905206387 3 (905206386 / 7) 587793320
          [false, true, true, true, true, true, true, false, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 905206387 3 (905206386 / 31) 602204072
          [false, true, true, true, false, false, true, false, true, true, true, true, false, false, false, true, true, false, true, true, true, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 905206387 3 (905206386 / 695243) 114614811
          [false, true, true, false, true, false, false, false, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

private lemma prime_1109 : Nat.Prime 1109 := by
  have : Fact (1 < 1109) := ⟨by norm_num⟩
  refine lucas_from_list (a := 2) (by norm_num) [(2, 2), (277, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num)
    (zmod_pow_eq_of_cert 1109 2 1108 1
      [false, false, true, false, true, false, true, false, false, false, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · rw [zmod_pow_eq_of_cert 1109 2 (1108 / 2) 1108
          [false, true, false, true, false, true, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 1109 2 (1108 / 277) 16 [false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

private lemma prime_3797 : Nat.Prime 3797 := by
  have : Fact (1 < 3797) := ⟨by norm_num⟩
  refine lucas_from_list (a := 2) (by norm_num) [(2, 2), (13, 1), (73, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (zmod_pow_eq_of_cert 3797 2 3796 1
      [false, false, true, false, true, false, true, true, false, true, true, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 3797 2 (3796 / 2) 3796
          [false, true, false, true, false, true, true, false, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3797 2 (3796 / 13) 2970
          [false, false, true, false, false, true, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3797 2 (3796 / 73) 3565
          [false, false, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

private lemma prime_16843493 : Nat.Prime 16843493 := by
  have : Fact (1 < 16843493) := ⟨by norm_num⟩
  refine lucas_from_list (a := 2) (by norm_num) [(2, 2), (1109, 1), (3797, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · norm_num
        · exact prime_1109
        · exact prime_3797)
    (zmod_pow_eq_of_cert 16843493 2 16843492 1
      [false, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 16843493 2 (16843492 / 2) 16843492
          [false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 16843493 2 (16843492 / 1109) 383695
          [false, false, true, false, true, false, true, false, true, true, false, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 16843493 2 (16843492 / 3797) 11693569
          [false, false, true, false, true, false, true, false, true, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

/-- Certified primality of `p2 = 909548623` (Lucas certificate, base `5`). -/
theorem b22_p2_prime : Nat.Prime 909548623 := by
  have : Fact (1 < 909548623) := ⟨by norm_num⟩
  refine lucas_from_list (a := 5) (by norm_num) [(2, 1), (3, 3), (16843493, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_16843493)
    (zmod_pow_eq_of_cert 909548623 5 909548622 1
      [false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, true, false, true, true, false, true, true, false, false, false, true, true, false, true, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 909548623 5 (909548622 / 2) 909548622
          [true, true, true, false, false, true, false, false, false, true, true, true, false, false, true, false, true, true, false, true, true, false, false, false, true, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 909548623 5 (909548622 / 3) 434778753
          [false, true, false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 909548623 5 (909548622 / 16843493) 128073926
          [false, true, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

private lemma prime_10273 : Nat.Prime 10273 := by
  have : Fact (1 < 10273) := ⟨by norm_num⟩
  refine lucas_from_list (a := 10) (by norm_num) [(2, 5), (3, 1), (107, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (zmod_pow_eq_of_cert 10273 10 10272 1
      [false, false, false, false, false, true, false, false, false, false, false, true, false, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 10273 10 (10272 / 2) 10272
          [false, false, false, false, true, false, false, false, false, false, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 10273 10 (10272 / 3) 2019
          [false, false, false, false, false, true, true, false, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 10273 10 (10272 / 107) 6857
          [false, false, false, false, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

/-- Certified primality of `q1 = 3759919` (Lucas certificate, base `7`). -/
theorem b22_q1_prime : Nat.Prime 3759919 := by
  have : Fact (1 < 3759919) := ⟨by norm_num⟩
  refine lucas_from_list (a := 7) (by norm_num) [(2, 1), (3, 1), (61, 1), (10273, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_10273)
    (zmod_pow_eq_of_cert 3759919 7 3759918 1
      [false, true, true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, true, true, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 3759919 7 (3759918 / 2) 3759918
          [true, true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3759919 7 (3759918 / 3) 850306
          [false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, false, true, true, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3759919 7 (3759918 / 61) 2313629
          [false, true, true, false, false, false, true, true, false, false, false, false, true, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3759919 7 (3759918 / 10273) 1431262
          [false, true, true, true, false, true, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

/-- Certified primality of `q2 = 3475711` (Lucas certificate, base `7`). -/
theorem b22_q2_prime : Nat.Prime 3475711 := by
  have : Fact (1 < 3475711) := ⟨by norm_num⟩
  refine lucas_from_list (a := 7) (by norm_num) [(2, 1), (3, 4), (5, 1), (7, 1), (613, 1)] (by norm_num)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (zmod_pow_eq_of_cert 3475711 7 3475710 1
      [false, true, true, true, true, true, true, true, false, false, false, true, false, false, false, false, true, false, true, false, true, true]
      (by eval_bits) (by eval_powmod))
    (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [zmod_pow_eq_of_cert 3475711 7 (3475710 / 2) 3475710
          [true, true, true, true, true, true, true, false, false, false, true, false, false, false, false, true, false, true, false, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3475711 7 (3475710 / 3) 2458863
          [false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3475711 7 (3475710 / 5) 2062394
          [false, true, true, false, false, true, true, false, true, true, false, true, true, false, false, true, false, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3475711 7 (3475710 / 7) 2895951
          [false, true, false, false, true, false, false, true, true, true, false, false, true, false, false, true, true, true, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num)
      · rw [zmod_pow_eq_of_cert 3475711 7 (3475710 / 613) 489839
          [false, true, true, false, false, true, false, false, false, true, true, false, true]
          (by eval_bits) (by eval_powmod)]
        exact zmod_natCast_ne_one (by norm_num) (by norm_num))

/-- `B22` `U = 5` edge record `(row, col, a, b, sgn)`. -/
structure B22Edge where
  row : ℕ
  col : ℕ
  a : ℕ
  b : ℕ
  sgn : ℤ

/-- Explicit target `N = 1171986337612` (`5^16 ≤ N < 6^16`, so `U = 5` exact). -/
def b22N : ℕ := 1171986337612

/-- Explicit row primes `p1, p2`. -/
def b22P (r : ℕ) : ℕ := if r = 0 then 905206387 else 909548623

/-- Explicit column primes `q1, q2`. -/
def b22Q (c : ℕ) : ℕ := if c = 0 then 3759919 else 3475711

/-- The 4 edges of the `U = 5` per-divisor balanced 4-cycle witness. -/
def b22Edges : List B22Edge :=
  [ ⟨0, 0, 1251, 10525, 1⟩,
    ⟨0, 1, 1257, 9823, -1⟩,
    ⟨1, 0, 1259, 7145, -1⟩,
    ⟨1, 1, 1271, 4589, 1⟩ ]

/-- Truncated divisor-sieve weight `c_{U=5}(x) = -∑_{d ∣ x, d ≤ 5} μ(d)`. -/
def cU5 (x : ℕ) : ℤ :=
  -1 + (if 2 ∣ x then 1 else 0) + (if 3 ∣ x then 1 else 0) + (if 5 ∣ x then 1 else 0)

/-- Signed `a`-divisibility marginal on row `r` at divisor `d`. -/
def rowMarginalA (r d : ℕ) : ℤ :=
  (b22Edges.map fun e => if e.row = r ∧ d ∣ e.a then e.sgn else 0).sum

/-- Signed total row mass on row `r` (corresponds to `b`-divisor `d = 1`). -/
def rowMarginalB1 (r : ℕ) : ℤ :=
  (b22Edges.map fun e => if e.row = r then e.sgn else 0).sum

/-- Signed `b`-divisibility marginal on column `c` at divisor `d`. -/
def colMarginalB (c d : ℕ) : ℤ :=
  (b22Edges.map fun e => if e.col = c ∧ d ∣ e.b then e.sgn else 0).sum

/-- Total 4-cycle score `∑ e, c_{U=5}(a_e) * c_{U=5}(b_e) * sgn_e`. -/
def b22FourCycleScore : ℤ :=
  (b22Edges.map fun e => cU5 e.a * cU5 e.b * e.sgn).sum

/-- Complete `cU5` matches `-∑_{d ∈ [1, 5], d ∣ x} μ(d)` for every `x : ℕ`. -/
theorem cU5_eq_moebius_sum (x : ℕ) :
    cU5 x = - ∑ d ∈ (Finset.Icc 1 5).filter (· ∣ x), ArithmeticFunction.moebius d := by
  have hμ1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have hμ2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)
  have hμ3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)
  have hμ4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]
    simp
  have hμ5 : ArithmeticFunction.moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)
  rw [Finset.sum_filter, show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by ext k; simp; omega]
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_singleton]
  simp only [one_dvd, ↓reduceIte, hμ1, hμ2, hμ3, hμ4, hμ5]
  unfold cU5
  split_ifs <;> omega

/-- Complete verification of the real-integer `B22` `U = 5` per-divisor 4-cycle witness:
exact `U = 5` bounds, genuine primality of all 4 primes, distinctness and `p^2 > N`,
all 4 equations `a_i * p_r + b_i * q_c = N`, short-factor/separation bounds, zero signed
marginals for every `d ∈ {1, 2, 3, 4, 5}`, strictly positive 4-cycle score `+1`, and
nonzero cross-product determinant `30 * N`. -/
theorem b22_u5_four_cycle_witness :
    (5 ^ 16 ≤ b22N ∧ b22N < 6 ^ 16) ∧
    (2 ∣ b22N ∧ ¬ 3 ∣ b22N ∧ ¬ 5 ∣ b22N) ∧
    (b22P 0).Prime ∧ (b22P 1).Prime ∧ (b22Q 0).Prime ∧ (b22Q 1).Prime ∧
    (b22P 0 ≠ b22P 1 ∧ b22Q 0 ≠ b22Q 1) ∧
    ((b22P 0) ^ 2 > b22N ∧ (b22P 1) ^ 2 > b22N ∧ (b22Q 0) ^ 2 > b22N ∧ (b22Q 1) ^ 2 > b22N) ∧
    (∀ e ∈ b22Edges,
      e.a * b22P e.row + e.b * b22Q e.col = b22N ∧
      e.a ^ 4 > b22N ∧ e.b ^ 3 ≤ b22N ∧
      36 * e.a < 10 * e.b ∧ e.a < b22Q e.col ∧ e.b < b22P e.row) ∧
    (∀ d ∈ Finset.Icc 1 5,
      rowMarginalA 0 d = 0 ∧ rowMarginalA 1 d = 0 ∧
      colMarginalB 0 d = 0 ∧ colMarginalB 1 d = 0) ∧
    (rowMarginalB1 0 = 0 ∧ rowMarginalB1 1 = 0) ∧
    (0 < b22FourCycleScore ∧ b22FourCycleScore = 1) ∧
    ((1251 * 9823 * 1271 * 7145 - 1257 * 10525 * 1259 * 4589 : ℤ) = 30 * (b22N : ℤ) ∧
     (1251 * 9823 * 1271 * 7145 - 1257 * 10525 * 1259 * 4589 : ℤ) ≠ 0) := by
  refine ⟨by norm_num [b22N], by norm_num [b22N],
    b22_p1_prime, b22_p2_prime, b22_q1_prime, b22_q2_prime,
    by norm_num [b22P, b22Q], by norm_num [b22P, b22Q, b22N],
    ?_, ?_, by norm_num [rowMarginalB1, b22Edges],
    by norm_num [b22FourCycleScore, b22Edges, cU5],
    by norm_num [b22N]⟩
  · intro e he
    simp only [b22Edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num [b22P, b22Q, b22N]
  · intro d hd
    have hmem : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
      simp only [Finset.mem_Icc] at hd; omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rowMarginalA, colMarginalB, b22Edges]

/-! ## Section 3: Desk Parity X-Ray Exact Identities -/

/-- Exact dyadic-cell reflected cancellation identity (single cell):
`(1 / (2H)) * ∑_s ∑_t (a_s - a_t)(b_s - b_t) = (∑_s a_s b_s) - (1 / H) * (∑_s a_s)(∑_t b_t)`. -/
theorem dyadic_cell_reflected_identity {H : ℕ} (hH : 0 < H) (a b : Fin H → ℝ) :
    (1 / (2 * (H : ℝ))) * ∑ s : Fin H, ∑ t : Fin H, (a s - a t) * (b s - b t) =
      (∑ s : Fin H, a s * b s) - (1 / (H : ℝ)) * (∑ s : Fin H, a s) * (∑ t : Fin H, b t) := by
  have hHr : (H : ℝ) ≠ 0 := by positivity
  have hexp : ∑ s : Fin H, ∑ t : Fin H, (a s - a t) * (b s - b t) =
      2 * (H : ℝ) * (∑ s : Fin H, a s * b s) - 2 * (∑ s : Fin H, a s) * (∑ t : Fin H, b t) := by
    have h1 : ∀ s t : Fin H, (a s - a t) * (b s - b t) =
        (a s * b s + a t * b t) - (a s * b t + a t * b s) := fun s t => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hexp]
  field_simp [hHr]

/-- Multi-cell version summed over `j : Fin B`. -/
theorem dyadic_cell_reflected_identity_multi {B H : ℕ} (hH : 0 < H) (a b : Fin B → Fin H → ℝ) :
    ∑ j : Fin B, (1 / (2 * (H : ℝ))) * ∑ s : Fin H, ∑ t : Fin H,
        (a j s - a j t) * (b j s - b j t) =
      (∑ j : Fin B, ∑ s : Fin H, a j s * b j s) -
        (1 / (H : ℝ)) * ∑ j : Fin B, (∑ s : Fin H, a j s) * (∑ t : Fin H, b j t) := by
  trans ∑ j : Fin B, ((∑ s : Fin H, a j s * b j s) -
      (1 / (H : ℝ)) * (∑ s : Fin H, a j s) * (∑ t : Fin H, b j t))
  · exact Finset.sum_congr rfl fun j _ => dyadic_cell_reflected_identity hH (a j) (b j)
  · rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact `Ω`-layer weight `4 * (1/4)^k - (1/2)^k` for `RoughFifthTwoPositiveWeightsSemiprimeNull`. -/
def twoPosWeight (k : ℕ) : ℚ := 4 * (1 / 4 : ℚ) ^ k - (1 / 2 : ℚ) ^ k

/-- Exact rational evaluations for `k = 1, 2, 3, 4` and deduction `T_1 ≥ (1/5) * (T_1 + T_2 + T_3 + T_4)`. -/
theorem two_positive_weights_omega_layer_identity :
    twoPosWeight 1 = 1 / 2 ∧
    twoPosWeight 2 = 0 ∧
    twoPosWeight 3 = -1 / 16 ∧
    twoPosWeight 4 = -3 / 64 ∧
    (∀ T1 T2 T3 T4 : ℝ, 0 ≤ T1 → 0 ≤ T2 → 0 ≤ T3 → 0 ≤ T4 →
      (1 / 10 : ℝ) * (T1 + T2 + T3 + T4) ≤
        (twoPosWeight 1 : ℝ) * T1 + (twoPosWeight 2 : ℝ) * T2 +
        (twoPosWeight 3 : ℝ) * T3 + (twoPosWeight 4 : ℝ) * T4 →
      (1 / 5 : ℝ) * (T1 + T2 + T3 + T4) ≤ T1) := by
  have h1 : twoPosWeight 1 = 1 / 2 := by unfold twoPosWeight; norm_num
  have h2 : twoPosWeight 2 = 0 := by unfold twoPosWeight; norm_num
  have h3 : twoPosWeight 3 = -1 / 16 := by unfold twoPosWeight; norm_num
  have h4 : twoPosWeight 4 = -3 / 64 := by unfold twoPosWeight; norm_num
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro T1 T2 T3 T4 hT1 hT2 hT3 hT4 hineq
  rw [h1, h2, h3, h4] at hineq
  push_cast at hineq
  linarith

/-- Generalized-exponential energy `κ_true(β)`. -/
noncomputable def genExpKappaTrue (β : ℝ) : ℝ :=
  β ^ 2 * (1 - Real.exp (-2 * β)) ^ 2 / (4 * (1 - Real.exp (-β)) ^ 4)

/-- Generalized-exponential Liouville-adversary energy `κ_adv(β)`. -/
noncomputable def genExpKappaAdv (β : ℝ) : ℝ :=
  β ^ 2 * ((1 - Real.exp (-2 * β)) ^ 2 - 4 * β ^ 2 * Real.exp (-2 * β)) /
    (4 * (1 - Real.exp (-β)) ^ 4)

/-- Generalized-exponential low-modulus constant `C_2^exp(β)`. -/
noncomputable def genExpC2 (β : ℝ) : ℝ :=
  β ^ 2 * (1 + (7 - 2 * β) * Real.exp (-2 * β)) / (4 * (1 - Real.exp (-β)) ^ 4)

/-- Generalized-exponential high-modulus remainder `T_2^true(β) / B_I`. -/
noncomputable def genExpT2 (β : ℝ) : ℝ :=
  β ^ 2 * Real.exp (-2 * β) * (2 * β - 9 + Real.exp (-2 * β)) / (4 * (1 - Real.exp (-β)) ^ 4)

/-- Product-square universal parity-lock identity, finite-sum Liouville identity, and
generalized-exponential `T_2(β)` closed form with sign flip between `β ∈ {1/2, 4}` and `β = 5`. -/
theorem product_square_parity_lock :
    (∀ M_odd M_even : ℝ,
      (M_odd + M_even) ^ 2 - 4 * M_odd * M_even = (M_odd - M_even) ^ 2 ∧
      0 ≤ (M_odd + M_even) ^ 2 - 4 * M_odd * M_even) ∧
    (∀ (N : ℕ) (I : Finset ℕ) (W lam : ℕ → ℝ),
      (∑ m ∈ I, W m * W (N - m)) - (∑ m ∈ I, (1 - lam m * lam (N - m)) * W m * W (N - m)) =
        ∑ m ∈ I, (lam m * W m) * (lam (N - m) * W (N - m))) ∧
    (∀ β : ℝ, 0 < β →
      genExpKappaTrue β - genExpC2 β = genExpT2 β ∧
      0 ≤ genExpKappaTrue β - genExpKappaAdv β) ∧
    (0 < 2 * (5 : ℝ) - 9 + Real.exp (-10) ∧
     0 < genExpT2 5 ∧ genExpT2 4 < 0 ∧ genExpT2 (1 / 2) < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M_odd M_even
    exact ⟨by ring, by nlinarith [sq_nonneg (M_odd - M_even)]⟩
  · intro N I W lam
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · intro β hβ
    have hden_pos : 0 < 4 * (1 - Real.exp (-β)) ^ 4 := by
      have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have : 0 < 1 - Real.exp (-β) := by linarith
      positivity
    refine ⟨?_, ?_⟩
    · unfold genExpKappaTrue genExpC2 genExpT2
      field_simp [hden_pos.ne']
      ring
    · unfold genExpKappaTrue genExpKappaAdv
      have hdiff :
          β ^ 2 * (1 - Real.exp (-2 * β)) ^ 2 / (4 * (1 - Real.exp (-β)) ^ 4) -
          β ^ 2 * ((1 - Real.exp (-2 * β)) ^ 2 - 4 * β ^ 2 * Real.exp (-2 * β)) /
            (4 * (1 - Real.exp (-β)) ^ 4) =
          β ^ 4 * Real.exp (-2 * β) / (1 - Real.exp (-β)) ^ 4 := by
        field_simp [hden_pos.ne']; ring
      rw [hdiff]
      have : 0 < (1 - Real.exp (-β)) ^ 4 := by linarith
      positivity
  · have hpos5 : 0 < 2 * (5 : ℝ) - 9 + Real.exp (-10) := by linarith [Real.exp_pos (-10)]
    have hden5 : 0 < 4 * (1 - Real.exp (-5)) ^ 4 := by
      have : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 0 < 1 - Real.exp (-5) := by linarith
      positivity
    have hden4 : 0 < 4 * (1 - Real.exp (-4)) ^ 4 := by
      have : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 0 < 1 - Real.exp (-4) := by linarith
      positivity
    have hdenH : 0 < 4 * (1 - Real.exp (-(1 / 2 : ℝ))) ^ 4 := by
      have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
      positivity
    refine ⟨hpos5, ?_, ?_, ?_⟩
    · unfold genExpT2
      have hnum : 0 < (5 : ℝ) ^ 2 * Real.exp (-2 * 5) * (2 * 5 - 9 + Real.exp (-2 * 5)) := by
        have := Real.exp_pos (-2 * (5 : ℝ))
        have : 0 < 2 * (5 : ℝ) - 9 + Real.exp (-2 * 5) := by linarith [Real.exp_pos (-2 * (5 : ℝ))]
        positivity
      exact div_pos hnum hden5
    · unfold genExpT2
      have hneg4 : 2 * (4 : ℝ) - 9 + Real.exp (-2 * 4) < 0 := by
        have : Real.exp (-2 * (4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hnum : (4 : ℝ) ^ 2 * Real.exp (-2 * 4) * (2 * 4 - 9 + Real.exp (-2 * 4)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg4
      exact div_neg_of_neg_of_pos hnum hden4
    · unfold genExpT2
      have hnegH : 2 * (1 / 2 : ℝ) - 9 + Real.exp (-2 * (1 / 2 : ℝ)) < 0 := by
        have : Real.exp (-2 * (1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hnum : (1 / 2 : ℝ) ^ 2 * Real.exp (-2 * (1 / 2 : ℝ)) *
          (2 * (1 / 2 : ℝ) - 9 + Real.exp (-2 * (1 / 2 : ℝ))) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hnegH
      exact div_neg_of_neg_of_pos hnum hdenH

end NapIntegerParity

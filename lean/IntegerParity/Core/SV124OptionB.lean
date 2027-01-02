import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# SV-124 Option B Self-Normalized Pointwise Algebraic Identities

Formalizes the two pointwise Option B identities of SV-124 §2.1 for any self-normalized
squarefree divisor-weight profile `x : Fin r → ℝ` with `∑ i, x i = 1`:
1. `optionB_Zc_add_Uc`: for every `r ≥ 1` and every `c : ℝ`,
   `Z_c(x) + U_c(x) = if r = 1 then 1 else 0`.
2. `optionB_p1_eq_Q0_add_2D4`: if `∀ i, (238/1000 : ℝ) ≤ x i` (hence `1 ≤ r ≤ 4`),
   then `(if r = 1 then 1 else 0) = Q_0(x) + 2 * D_4(x)`.
-/

open Finset

namespace IntegerParity.Core.SV124OptionB

/-- Half-weight indicator at threshold `1/2`: `1` on `< 1/2`, `1/2` at `= 1/2`, `0` on `> 1/2`. -/
noncomputable def halfWeight (s : ℝ) : ℝ :=
  if s < (1 / 2 : ℝ) then 1 else if s = (1 / 2 : ℝ) then (1 / 2 : ℝ) else 0

lemma halfWeight_add_one_sub (s : ℝ) : halfWeight s + halfWeight (1 - s) = 1 := by
  unfold halfWeight
  rcases lt_trichotomy s (1 / 2 : ℝ) with hlt | heq | hgt
  · have h1 : ¬ (1 - s < (1 / 2 : ℝ)) := by linarith
    have h2 : ¬ (1 - s = (1 / 2 : ℝ)) := by linarith
    simp only [hlt, h1, h2, ↓reduceIte]
    norm_num
  · subst heq
    have h1 : ¬ ((1 / 2 : ℝ) < 1 / 2) := lt_irrefl _
    have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp only [h1, h3, ↓reduceIte]
    norm_num
  · have h1 : 1 - s < (1 / 2 : ℝ) := by linarith
    have h2 : ¬ (s < (1 / 2 : ℝ)) := by linarith
    have h3 : ¬ (s = (1 / 2 : ℝ)) := by linarith
    simp only [h1, h2, h3, ↓reduceIte]
    norm_num

lemma halfWeight_of_lt {s : ℝ} (h : s < (1 / 2 : ℝ)) : halfWeight s = 1 := by
  unfold halfWeight
  split_ifs <;> linarith

lemma halfWeight_of_gt {s : ℝ} (h : (1 / 2 : ℝ) < s) : halfWeight s = 0 := by
  unfold halfWeight
  split_ifs <;> linarith

/-- Subset mass `Σ(S) = ∑ i ∈ S, x i`. -/
def subsetMass {r : ℕ} (x : Fin r → ℝ) (S : Finset (Fin r)) : ℝ :=
  ∑ i ∈ S, x i

/-- Subset Möbius sign `(-1)^|S|`. -/
def subsetSign {r : ℕ} (S : Finset (Fin r)) : ℝ :=
  (-1 : ℝ) ^ S.card

/-- Signed Option B mark `Z_c(x) = ∑' (Σ(S) - c) μ(X \ S)`. -/
noncomputable def Zc {r : ℕ} (x : Fin r → ℝ) (c : ℝ) : ℝ :=
  ∑ S : Finset (Fin r), halfWeight (subsetMass x S) * (subsetMass x S - c) * subsetSign Sᶜ

/-- Unsigned Option B mark `U_c(x) = ∑' μ(S) (1 - c - Σ(S))`. -/
noncomputable def Uc {r : ℕ} (x : Fin r → ℝ) (c : ℝ) : ℝ :=
  ∑ S : Finset (Fin r), halfWeight (subsetMass x S) * subsetSign S * (1 - c - subsetMass x S)

lemma subsetMass_compl {r : ℕ} {x : Fin r → ℝ} (hx : ∑ i : Fin r, x i = 1)
    (S : Finset (Fin r)) : subsetMass x Sᶜ = 1 - subsetMass x S := by
  unfold subsetMass
  have h := Finset.sum_add_sum_compl S x
  linarith

private lemma sum_powerset_sign {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ S ∈ s.powerset, (-1 : ℝ) ^ S.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ S ∈ s.powerset, (-1 : ℝ) ^ (insert a S).card =
            -∑ S ∈ s.powerset, (-1 : ℝ) ^ S.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun S hS => ?_)
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ]
          ring
        rw [h1, add_neg_cancel]
        simp [Finset.insert_ne_empty]
      · intro S₁ hS₁ S₂ hS₂ hEq
        have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun t => t.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro S hS hmem
      rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

private lemma sum_subsetSign_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    ∑ S : Finset (Fin r), subsetSign S = 0 := by
  unfold subsetSign
  have hconv : (∑ S : Finset (Fin r), (-1 : ℝ) ^ S.card) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : ℝ) ^ S.card := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S; simp
  rw [hconv, sum_powerset_sign]
  have hne : (Finset.univ : Finset (Fin r)) ≠ ∅ := by
    intro h
    have : (Finset.univ : Finset (Fin r)).card = 0 := by rw [h]; rfl
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  simp [hne]

private lemma sum_subsetSign_mem {r : ℕ} (i : Fin r) :
    ∑ S : Finset (Fin r), (if i ∈ S then subsetSign S else 0) =
      if r = 1 then -1 else 0 := by
  have hbij :
      ∑ S : Finset (Fin r), (if i ∈ S then subsetSign S else 0) =
      ∑ T ∈ ((Finset.univ : Finset (Fin r)).erase i).powerset, (-1 : ℝ) * subsetSign T := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase]
      intro j hj
      exact ⟨hj.1, Finset.mem_univ j⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      have := congrArg (insert i) hEq
      simpa [Finset.insert_erase hi1, Finset.insert_erase hi2] using this
    · intro T hT
      have hTi : i ∉ T := by
        intro hi
        have := (Finset.mem_powerset.mp hT) hi
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨insert i T, ?_, Finset.erase_insert hTi⟩
      simp
    · intro S hS
      have hi : i ∈ S := (Finset.mem_filter.mp hS).2
      unfold subsetSign
      have hcard : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      rw [hcard, pow_succ]
      ring
  rw [hbij, ← Finset.mul_sum]
  unfold subsetSign
  rw [sum_powerset_sign]
  by_cases hr1 : r = 1
  · have hemp : (Finset.univ : Finset (Fin r)).erase i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact hji (Fin.ext (by omega))
    simp [hemp, hr1]
  · have hne : (Finset.univ : Finset (Fin r)).erase i ≠ ∅ := by
      intro hemp
      have hc : ((Finset.univ : Finset (Fin r)).erase i).card = 0 := by rw [hemp]; rfl
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      have hi := i.isLt
      omega
    simp [hne, hr1]

/-- Main Option B identity #1: `Z_c(x) + U_c(x) = 1_{r = 1}` for all `r ≥ 1`, `c : ℝ`,
and self-normalized `∑ i, x i = 1`. -/
theorem optionB_Zc_add_Uc {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ}
    (hx : ∑ i : Fin r, x i = 1) (c : ℝ) :
    Zc x c + Uc x c = if r = 1 then 1 else 0 := by
  have hZc : Zc x c =
      ∑ S : Finset (Fin r), halfWeight (1 - subsetMass x S) * subsetSign S * (1 - c - subsetMass x S) := by
    unfold Zc
    refine Finset.sum_bij (fun S _ => Sᶜ) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => compl_injective h)
      (fun S _ => ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩) ?_
    intro S _
    rw [subsetMass_compl hx S]
    have h1 : (1 : ℝ) - (1 - subsetMass x S) = subsetMass x S := by ring
    rw [h1]
    ring
  rw [hZc]
  unfold Uc
  rw [← Finset.sum_add_distrib]
  have hmerge :
      ∑ S : Finset (Fin r),
        (halfWeight (1 - subsetMass x S) * subsetSign S * (1 - c - subsetMass x S) +
         halfWeight (subsetMass x S) * subsetSign S * (1 - c - subsetMass x S)) =
      ∑ S : Finset (Fin r), subsetSign S * (1 - c - subsetMass x S) := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have hw := halfWeight_add_one_sub (subsetMass x S)
    calc
      halfWeight (1 - subsetMass x S) * subsetSign S * (1 - c - subsetMass x S) +
          halfWeight (subsetMass x S) * subsetSign S * (1 - c - subsetMass x S)
          = (halfWeight (subsetMass x S) + halfWeight (1 - subsetMass x S)) *
            (subsetSign S * (1 - c - subsetMass x S)) := by ring
      _ = subsetSign S * (1 - c - subsetMass x S) := by rw [hw, one_mul]
  rw [hmerge]
  have hsplit :
      ∑ S : Finset (Fin r), subsetSign S * (1 - c - subsetMass x S) =
      (1 - c) * (∑ S : Finset (Fin r), subsetSign S) -
      ∑ S : Finset (Fin r), subsetSign S * subsetMass x S := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_); ring
  rw [hsplit, sum_subsetSign_eq_zero hr, mul_zero, zero_sub]
  have hswap :
      ∑ S : Finset (Fin r), subsetSign S * subsetMass x S =
      ∑ i : Fin r, x i * ∑ S : Finset (Fin r), (if i ∈ S then subsetSign S else 0) := by
    unfold subsetMass
    simp_rw [Finset.mul_sum]
    calc
      ∑ S : Finset (Fin r), ∑ i ∈ S, subsetSign S * x i
          = ∑ S : Finset (Fin r), ∑ i : Fin r, if i ∈ S then subsetSign S * x i else 0 := by
              refine Finset.sum_congr rfl (fun S _ => ?_)
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp
      _ = ∑ i : Fin r, ∑ S : Finset (Fin r), if i ∈ S then subsetSign S * x i else 0 :=
              Finset.sum_comm
      _ = ∑ i : Fin r, ∑ S : Finset (Fin r), x i * (if i ∈ S then subsetSign S else 0) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun S _ => ?_))
              split_ifs <;> ring
  rw [hswap]
  simp_rw [sum_subsetSign_mem]
  by_cases hr1 : r = 1
  · simp [hr1, hx]
  · simp [hr1]

/-- Minimum-scale threshold `≥ 238/1000` forces `r ≤ 4`. -/
theorem card_le_four_of_min_ge {r : ℕ} {x : Fin r → ℝ}
    (hx : ∑ i : Fin r, x i = 1) (hmin : ∀ i, (238 / 1000 : ℝ) ≤ x i) : r ≤ 4 := by
  have hsum : (r : ℝ) * (238 / 1000 : ℝ) ≤ 1 := by
    calc
      (r : ℝ) * (238 / 1000 : ℝ) = ∑ _i : Fin r, (238 / 1000 : ℝ) := by simp
      _ ≤ ∑ i : Fin r, x i := Finset.sum_le_sum (fun i _ => hmin i)
      _ = 1 := hx
  have hr5 : (r : ℝ) < 5 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hr5)

/-- Half-weighted count of singletons `N₁(x) = ∑ i, halfWeight (x i)`. -/
noncomputable def N1 {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, halfWeight (x i)

/-- Half-weighted count of unordered pairs `N₂(x) = (1/2) ∑_{i ≠ j} halfWeight (x i + x j)`. -/
noncomputable def N2 {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then halfWeight (x i + x j) else 0

/-- Linear part `Q₀(x) = (2 - (-1)^r - N₁(x) - N₂(x)) / 3`. -/
noncomputable def Q0 {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  (2 - (-1 : ℝ) ^ r - N1 x - N2 x) / 3

/-- Four-factor indicator `D₄(x) = 1_{r = 4}`. -/
def D4 (r : ℕ) : ℝ := if r = 4 then 1 else 0

/-- Main Option B identity #2: if `r ≥ 1`, `∑ x_i = 1`, and `∀ i, x_i ≥ 238/1000`,
then `1_{r = 1} = Q₀(x) + 2 D₄(x)`. -/
theorem optionB_p1_eq_Q0_add_2D4 {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ}
    (hx : ∑ i : Fin r, x i = 1) (hmin : ∀ i, (238 / 1000 : ℝ) ≤ x i) :
    (if r = 1 then (1 : ℝ) else 0) = Q0 x + 2 * D4 r := by
  have hr4 := card_le_four_of_min_ge hx hmin
  interval_cases r
  · -- r = 1
    have hx0 : x 0 = 1 := by simpa using hx
    have hN1 : N1 x = 0 := by
      unfold N1
      simp [hx0, halfWeight_of_gt (by norm_num : (1 / 2 : ℝ) < 1)]
    have hN2 : N2 x = 0 := by
      unfold N2; simp
    unfold Q0 D4; rw [hN1, hN2]; norm_num
  · -- r = 2
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx
    have hN1 : N1 x = 1 := by
      unfold N1
      rw [Fin.sum_univ_two]
      have h1 : x 1 = 1 - x 0 := by linarith
      rw [h1, halfWeight_add_one_sub]
    have hN2 : N2 x = 0 := by
      unfold N2
      rw [Fin.sum_univ_two]
      simp [Fin.sum_univ_two, hsum, add_comm (x 1) (x 0),
        halfWeight_of_gt (by norm_num : (1 / 2 : ℝ) < 1)]
    unfold Q0 D4; rw [hN1, hN2]; norm_num
  · -- r = 3
    have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx
    have hN1 : N1 x = halfWeight (x 0) + halfWeight (x 1) + halfWeight (x 2) := by
      unfold N1; rw [Fin.sum_univ_three]
    have hN2 : N2 x = halfWeight (1 - x 0) + halfWeight (1 - x 1) + halfWeight (1 - x 2) := by
      unfold N2
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, zero_add, add_zero]
      have h01 : x 0 + x 1 = 1 - x 2 := by linarith
      have h02 : x 0 + x 2 = 1 - x 1 := by linarith
      have h12 : x 1 + x 2 = 1 - x 0 := by linarith
      rw [add_comm (x 1) (x 0), add_comm (x 2) (x 0), add_comm (x 2) (x 1), h01, h02, h12]
      ring
    have h12 : N1 x + N2 x = 3 := by
      rw [hN1, hN2]
      have w0 := halfWeight_add_one_sub (x 0)
      have w1 := halfWeight_add_one_sub (x 1)
      have w2 := halfWeight_add_one_sub (x 2)
      linarith
    unfold Q0 D4; norm_num; linarith
  · -- r = 4
    have hsum : x 0 + x 1 + x 2 + x 3 = 1 := by simpa [Fin.sum_univ_four] using hx
    have hlt : ∀ i : Fin 4, x i < (1 / 2 : ℝ) := by
      intro i
      have h0 := hmin 0; have h1 := hmin 1; have h2 := hmin 2; have h3 := hmin 3
      fin_cases i
      · change x 0 < (1 / 2 : ℝ); linarith
      · change x 1 < (1 / 2 : ℝ); linarith
      · change x 2 < (1 / 2 : ℝ); linarith
      · change x 3 < (1 / 2 : ℝ); linarith
    have hN1 : N1 x = 4 := by
      unfold N1
      have : ∀ i : Fin 4, halfWeight (x i) = 1 := fun i => halfWeight_of_lt (hlt i)
      simp [this]
    have hN2 : N2 x = 3 := by
      unfold N2
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, zero_add, add_zero]
      have c01 : x 2 + x 3 = 1 - (x 0 + x 1) := by linarith
      have c02 : x 1 + x 3 = 1 - (x 0 + x 2) := by linarith
      have c03 : x 1 + x 2 = 1 - (x 0 + x 3) := by linarith
      have w01 := halfWeight_add_one_sub (x 0 + x 1)
      have w02 := halfWeight_add_one_sub (x 0 + x 2)
      have w03 := halfWeight_add_one_sub (x 0 + x 3)
      rw [add_comm (x 1) (x 0), add_comm (x 2) (x 0), add_comm (x 3) (x 0),
          add_comm (x 2) (x 1), add_comm (x 3) (x 1), add_comm (x 3) (x 2),
          c01, c02, c03]
      linarith
    unfold Q0 D4; rw [hN1, hN2]; norm_num

end IntegerParity.Core.SV124OptionB

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.FieldSimp

open Finset ArithmeticFunction

namespace GoldbachG6cPrime

noncomputable def lamR (n : ℕ) : ℝ := (liouville n : ℝ)

theorem lamR_mul (m n : ℕ) : lamR (m * n) = lamR m * lamR n := by
  unfold lamR; rw [liouville_apply_mul]; push_cast; ring

theorem lamR_sq {n : ℕ} (h : n ≠ 0) : lamR n * lamR n = 1 := by
  unfold lamR; rw [liouville_apply h]; push_cast
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

theorem lamR_cases {n : ℕ} (h : n ≠ 0) : lamR n = 1 ∨ lamR n = -1 :=
  mul_self_eq_one_iff.mp (lamR_sq h)

theorem typeII_M3_conj (M K : Finset ℕ) (α β a : ℕ → ℝ) :
    ∑ m ∈ M, ∑ k ∈ K, α m * β k * (a (m * k) * (1 + lamR (m * k))) =
      ∑ m ∈ M, ∑ k ∈ K, α m * β k * a (m * k) +
      ∑ m ∈ M, ∑ k ∈ K, (lamR m * α m) * (lamR k * β k) * a (m * k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [lamR_mul]; ring

theorem twist_l2 (M : Finset ℕ) (hM : ∀ m ∈ M, m ≠ 0) (α : ℕ → ℝ) :
    ∑ m ∈ M, (lamR m * α m) ^ 2 = ∑ m ∈ M, α m ^ 2 := by
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have := lamR_sq (hM m hm)
  calc (lamR m * α m) ^ 2 = (lamR m * lamR m) * α m ^ 2 := by ring
    _ = α m ^ 2 := by rw [this, one_mul]

theorem dilation_factor (S : Finset ι) (c : ι → ℕ) (s : ℕ) (a : ℕ → ℝ) :
    ∏ i ∈ S, (a (c i * s) * (1 + lamR (c i * s))) =
      (∏ i ∈ S, a (c i * s)) * ∏ i ∈ S, (1 + lamR (c i) * lamR s) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lamR_mul]

theorem dilation_weight_zero (S : Finset ι) (c : ι → ℕ) (s : ℕ)
    (h : ∃ i ∈ S, lamR (c i) * lamR s = -1) :
    ∏ i ∈ S, (1 + lamR (c i) * lamR s) = 0 := by
  obtain ⟨i, hi, hi'⟩ := h
  exact Finset.prod_eq_zero hi (by rw [hi']; ring)

theorem dilation_weight_full (S : Finset ι) (c : ι → ℕ) (s : ℕ)
    (h : ∀ i ∈ S, lamR (c i) * lamR s = 1) :
    ∏ i ∈ S, (1 + lamR (c i) * lamR s) = 2 ^ S.card := by
  rw [Finset.prod_congr rfl (fun i hi => by rw [h i hi])]
  rw [Finset.prod_const]; norm_num

theorem dilation_opposite_kills (S : Finset ι) (c : ι → ℕ) (s : ℕ) (hs : s ≠ 0)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : lamR (c i) = - lamR (c j))
    (hcj : c j ≠ 0) (a : ℕ → ℝ) :
    ∏ l ∈ S, (a (c l * s) * (1 + lamR (c l * s))) = 0 := by
  rw [dilation_factor]
  have hs2 := lamR_sq hs
  have hc2 := lamR_sq hcj
  rcases lamR_cases hs with h1 | h1 <;> rcases lamR_cases hcj with h2 | h2
  · rw [dilation_weight_zero S c s ⟨i, hi, by rw [hij, h1, h2]; ring⟩, mul_zero]
  · rw [dilation_weight_zero S c s ⟨j, hj, by rw [h1, h2]; ring⟩, mul_zero]
  · rw [dilation_weight_zero S c s ⟨j, hj, by rw [h1, h2]; ring⟩, mul_zero]
  · rw [dilation_weight_zero S c s ⟨i, hi, by rw [hij, h1, h2]; ring⟩, mul_zero]

theorem box_coherence {m m' k k' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    lamR (m * k) * lamR (m * k') * lamR (m' * k) * lamR (m' * k') = 1 := by
  simp only [lamR_mul]
  have e : lamR m * lamR k * (lamR m * lamR k') * (lamR m' * lamR k) * (lamR m' * lamR k') =
      (lamR m * lamR m) * (lamR m' * lamR m') * (lamR k * lamR k) * (lamR k' * lamR k') := by ring
  rw [e, lamR_sq hm, lamR_sq hm', lamR_sq hk, lamR_sq hk']; ring

theorem box_fourth_corner {m m' k k' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0)
    (h1 : lamR (m * k) = 1) (h2 : lamR (m * k') = 1) (h3 : lamR (m' * k) = 1) :
    lamR (m' * k') = 1 := by
  have := box_coherence hm hm' hk hk'
  rw [h1, h2, h3] at this; linarith

theorem pow_sum_eq_sum_pi {κ : Type*} (Z : Finset κ) (f : κ → ℝ) (k : ℕ) :
    (∑ z ∈ Z, f z) ^ k = ∑ w ∈ Fintype.piFinset (fun _ : Fin k => Z), ∏ i, f (w i) := by
  rw [← Finset.prod_univ_sum]; simp

theorem holder_kpoint_reduction {υ κ : Type*} (Y : Finset υ) (Z : Finset κ)
    (c : υ → ℝ) (β : κ → ℝ) (G : υ → κ → ℝ) (k : ℕ) :
    ∑ y ∈ Y, c y * (∑ z ∈ Z, β z * G y z) ^ k =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => Z),
        (∏ i, β (w i)) * ∑ y ∈ Y, c y * ∏ i, G y (w i) := by
  simp_rw [pow_sum_eq_sum_pi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [Finset.prod_mul_distrib]; ring

theorem m3_kpoint_expansion {ι X : Type*} [DecidableEq ι] (S : Finset ι) (Xs : Finset X)
    (a l : ι → X → ℝ) :
    ∑ x ∈ Xs, ∏ i ∈ S, (a i x * (1 + l i x)) - ∑ x ∈ Xs, ∏ i ∈ S, a i x =
      ∑ T ∈ S.powerset.erase ∅, ∑ x ∈ Xs, (∏ i ∈ S, a i x) * ∏ i ∈ T, l i x := by
  have key : ∀ x, ∏ i ∈ S, (a i x * (1 + l i x)) =
      ∑ T ∈ S.powerset, (∏ i ∈ S, a i x) * ∏ i ∈ T, l i x := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_one_add, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
  simp

theorem card_powerset_erase_empty {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (S.powerset.erase ∅).card = 2 ^ S.card - 1 := by
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]

theorem exists_large_term {ι : Type*} (F : Finset ι) (x : ι → ℝ) (ε : ℝ)
    (hF : F.Nonempty) (h : ε < |∑ t ∈ F, x t|) :
    ∃ t ∈ F, ε / F.card < |x t| := by
  by_contra hc
  push Not at hc
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have h1 : |∑ t ∈ F, x t| ≤ ∑ t ∈ F, |x t| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ t ∈ F, |x t| ≤ ∑ _t ∈ F, ε / F.card := Finset.sum_le_sum hc
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (F.card : ℝ) * (ε / F.card) = ε := by field_simp
  linarith

theorem m3_gap_forces_twisted_correlation {ι X : Type*} [DecidableEq ι] (S : Finset ι)
    (hS : S.Nonempty) (Xs : Finset X) (a l : ι → X → ℝ) (δ : ℝ)
    (h : δ < |∑ x ∈ Xs, ∏ i ∈ S, (a i x * (1 + l i x)) - ∑ x ∈ Xs, ∏ i ∈ S, a i x|) :
    ∃ T ∈ S.powerset.erase ∅,
      δ / (2 ^ S.card - 1 : ℕ) < |∑ x ∈ Xs, (∏ i ∈ S, a i x) * ∏ i ∈ T, l i x| := by
  rw [m3_kpoint_expansion] at h
  have hne : (S.powerset.erase ∅).Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨{i}, Finset.mem_erase.mpr ⟨by simp, by simpa using hi⟩⟩
  obtain ⟨T, hT, hT'⟩ := exists_large_term _ _ δ hne h
  rw [card_powerset_erase_empty] at hT'
  exact ⟨T, hT, hT'⟩

theorem obstruction_transfer {α : Type*} {r : ℕ} (T : Fin r → α → ℝ) (t ε : Fin r → ℝ)
    (C : α → Prop) (method : ∀ a, (∀ i, |T i a - t i| ≤ ε i) → C a)
    (aP aM : α) (hP : ∀ i, |T i aP - t i| ≤ ε i / 2) (hM : ¬ C aM) :
    ∃ i, ε i / 2 < |T i aM - T i aP| := by
  by_contra hc
  push Not at hc
  apply hM
  apply method
  intro i
  have h1 := hc i
  have h2 := hP i
  calc |T i aM - t i| = |(T i aM - T i aP) + (T i aP - t i)| := by ring_nf
    _ ≤ |T i aM - T i aP| + |T i aP - t i| := abs_add_le _ _
    _ ≤ ε i / 2 + ε i / 2 := add_le_add h1 h2
    _ = ε i := by ring

end GoldbachG6cPrime

#print axioms GoldbachG6cPrime.typeII_M3_conj
#print axioms GoldbachG6cPrime.twist_l2
#print axioms GoldbachG6cPrime.dilation_opposite_kills
#print axioms GoldbachG6cPrime.dilation_weight_full
#print axioms GoldbachG6cPrime.box_coherence
#print axioms GoldbachG6cPrime.box_fourth_corner
#print axioms GoldbachG6cPrime.holder_kpoint_reduction
#print axioms GoldbachG6cPrime.m3_gap_forces_twisted_correlation
#print axioms GoldbachG6cPrime.obstruction_transfer

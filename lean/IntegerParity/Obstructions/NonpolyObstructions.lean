import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

open Finset

namespace NonpolyObstructions

theorem frob_sign_conj {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (A : ι → κ → ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (he : ∀ k, e k ^ 2 = 1) :
    ∑ i ∈ s, ∑ k ∈ t, (A i k + d i * A i k * e k) ^ 2
      = 2 * ∑ i ∈ s, ∑ k ∈ t, A i k ^ 2
        + 2 * ∑ i ∈ s, ∑ k ∈ t, d i * e k * A i k ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  have h1 := hd i; have h2 := he k
  have : (A i k + d i * A i k * e k) ^ 2
      = A i k ^ 2 + 2 * (d i * e k * A i k ^ 2) + (d i ^ 2) * (e k ^ 2) * A i k ^ 2 := by ring
  rw [this, h1, h2]; ring

def IsKiller {n m : ℕ} (L : Fin m → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ)
    (P : Finset (Fin n)) (b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ (∀ j, L j b = c j) ∧ ∑ i ∈ P, b i = 0

theorem killer_convex {n m : ℕ} (L : Fin m → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ)
    (P : Finset (Fin n)) : Convex ℝ {b | IsKiller L c P b} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hxL, hxP⟩ := hx
  obtain ⟨hy0, hyL, hyP⟩ := hy
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · rw [map_add, map_smul, map_smul, hxL j, hyL j, smul_eq_mul, smul_eq_mul, ← add_mul, hab,
      one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hxP, hyP]; ring

theorem convex_stat_mix_le {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    (x y : Fin n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Φ (a • x + b • y) ≤ max (Φ x) (Φ y) := by
  have h := hΦ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hx : Φ x ≤ max (Φ x) (Φ y) := le_max_left _ _
  have hy : Φ y ≤ max (Φ x) (Φ y) := le_max_right _ _
  calc Φ (a • x + b • y) ≤ a • Φ x + b • Φ y := h
    _ ≤ a * max (Φ x) (Φ y) + b * max (Φ x) (Φ y) := by
        simp only [smul_eq_mul]; gcongr
    _ = max (Φ x) (Φ y) := by rw [← add_mul, hab, one_mul]

theorem relaxation_fails {α : Type*} (C R : Set α) (hCR : C ⊆ R) (r : α → ℝ)
    (b : α) (hb : b ∈ C) (hkill : r b = 0) : ¬ ∀ x ∈ R, 0 < r x := by
  intro h; have := h b (hCR hb); rw [hkill] at this; exact lt_irrefl 0 this

theorem killer_mass_le (N D : ℕ) (hND : N ≤ D * D) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hsupp : ∀ n ∈ range N, b n ≠ 0 → 2 ≤ n ∧ ¬ n.Prime) :
    ∑ n ∈ range N, b n ≤
      ∑ p ∈ (range (D + 1)).filter Nat.Prime, ∑ n ∈ range N, (if p ∣ n then b n else 0) := by
  rw [sum_comm]
  refine sum_le_sum (fun n hn => ?_)
  have hnn : ∀ p ∈ (range (D + 1)).filter Nat.Prime, 0 ≤ (if p ∣ n then b n else 0) := by
    intro p _; split_ifs <;> simp [hb n]
  by_cases h0 : b n = 0
  · rw [h0]; exact sum_nonneg (fun p _ => by simp)
  obtain ⟨h2, hnp⟩ := hsupp n hn h0
  have hn1 : n ≠ 1 := by omega
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : n < N := mem_range.mp hn
  have hle : Nat.minFac n ≤ D := by
    by_contra hc
    push Not at hc
    have : (D + 1) * (D + 1) ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hc hc
    nlinarith
  have hmem : Nat.minFac n ∈ (range (D + 1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hmp⟩
  have := single_le_sum hnn hmem
  simpa [Nat.minFac_dvd n] using this

end NonpolyObstructions

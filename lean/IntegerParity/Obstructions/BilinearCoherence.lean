import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace GII

theorem coherence (S T : Finset ℕ) (α β a : ℕ → ℤ) (lam : ℕ → ℤ)
    (hmul : ∀ m k, lam (m * k) = lam m * lam k)
    (hα : ∀ m ∈ S, lam m = -1) :
    (∑ m ∈ S, ∑ k ∈ T, α m * β k * a (m * k) * (1 + lam (m * k)))
      = ∑ k ∈ T, β k * (1 - lam k) * ∑ m ∈ S, α m * a (m * k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [hmul, hα m hm]
  ring

theorem one_sub_sq_of_sign (x : ℤ) (hx : x = 1 ∨ x = -1) : (1 - x) ^ 2 = 2 * (1 - x) := by
  rcases hx with h | h <;> subst h <;> norm_num

theorem second_moment_doubling (T : Finset ℕ) (w R lam : ℕ → ℤ)
    (hsign : ∀ k ∈ T, lam k = 1 ∨ lam k = -1) :
    (∑ k ∈ T, w k * ((1 - lam k) * R k) ^ 2) = 2 * ∑ k ∈ T, w k * (1 - lam k) * R k ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have h := one_sub_sq_of_sign (lam k) (hsign k hk)
  calc w k * ((1 - lam k) * R k) ^ 2 = w k * ((1 - lam k) ^ 2 * R k ^ 2) := by ring
    _ = w k * (2 * (1 - lam k) * R k ^ 2) := by rw [h]
    _ = 2 * (w k * (1 - lam k) * R k ^ 2) := by ring

theorem line_pair_factor (lam : ℕ → ℤ) (hmul : ∀ m k, lam (m * k) = lam m * lam k)
    (m k₁ k₂ : ℕ) (hm : lam m = -1) :
    (1 + lam (m * k₁)) * (1 + lam (m * k₂)) = (1 - lam k₁) * (1 - lam k₂) := by
  rw [hmul, hmul, hm]; ring

theorem twisted_convolution (lam f g : ℕ → ℤ) (hmul : ∀ x y, lam (x * y) = lam x * lam y) (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, (lam p.1 * f p.1) * (lam p.2 * g p.2))
      = lam n * ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← h, hmul]; ring

theorem nu_deviation (s : Finset ℕ) (W a lam : ℕ → ℤ) :
    (∑ n ∈ s, W n * (a n * (1 + lam n))) - ∑ n ∈ s, W n * a n = ∑ n ∈ s, W n * lam n * a n := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

theorem no_certificate {X Y : Type*} (D : X → Y) (P : X → Prop) (Φ : Y → Prop)
    (sound : ∀ x, Φ (D x) → P x) (a b : X) (hD : D a = D b) (hb : ¬ P b) : ¬ Φ (D a) := by
  intro h
  exact hb (sound b (hD ▸ h))

theorem forced_deviation (G_b TI_b TII_b G_s TI_s TII_s main δ : ℝ)
    (hb : G_b = TI_b + TII_b) (hs : G_s = TI_s + TII_s) (hkill : G_b = 0)
    (hTI : |TI_b - TI_s| ≤ δ) (hmain : G_s = main) :
    TII_s - TII_b ≥ main - δ := by
  have h1 := (abs_le.mp hTI).1
  linarith

theorem gii_implies_positive (G TI TII TI_s TII_s main ε δ : ℝ)
    (h : G = TI + TII) (hs : TI_s + TII_s = main)
    (hTI : |TI - TI_s| ≤ δ) (hGII : TII ≥ TII_s - (1 - ε) * main) :
    G ≥ ε * main - δ := by
  have := (abs_le.mp hTI).1
  nlinarith

theorem knife_edge (TII_b TII_s main ε : ℝ) (hdev : TII_b = TII_s - main) (hε : 0 < ε) (hm : 0 < main) :
    ¬ (TII_b ≥ TII_s - (1 - ε) * main) := by
  intro h
  rw [hdev] at h
  nlinarith

theorem exists_block_ge (s : Finset ℕ) (x : ℕ → ℝ) (c : ℝ) (hne : s.Nonempty)
    (hsum : c ≤ ∑ i ∈ s, x i) : ∃ i ∈ s, c / s.card ≤ x i := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have : ∑ i ∈ s, x i < ∑ _i ∈ s, c / s.card := Finset.sum_lt_sum_of_nonempty hne hcon
  rw [Finset.sum_const, nsmul_eq_mul] at this
  have h2 : (s.card : ℝ) * (c / s.card) = c := by field_simp
  linarith

theorem ratio_scale_invariant (σ₁ σ₂ t : ℝ) (ht : t ≠ 0) : (t * σ₂) / (t * σ₁) = σ₂ / σ₁ := by
  rcases eq_or_ne σ₁ 0 with h | h
  · simp [h]
  · field_simp

end GII

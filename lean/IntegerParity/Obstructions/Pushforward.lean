import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.LinearCombination

namespace GoldbachL0

open Finset

section General

variable {ι R : Type*} [CommRing R]

def pushW (X : Finset ι) (π : ι → ℕ) (w : ι → R) (n : ℕ) : R :=
  ∑ x ∈ X with π x = n, w x

def S (X : Finset ι) (π : ι → ℕ) (w : ι → R) (f g : ℕ → R) (N : ℕ) : R :=
  ∑ x ∈ X, w x * f (π x) * g (N - π x)

def M3 (lam f : ℕ → R) : ℕ → R := fun n => f n * (1 + lam n)

theorem sum_pushforward (X : Finset ι) (T : Finset ℕ) (π : ι → ℕ) (w : ι → R) (F : ℕ → R)
    (hπ : ∀ x ∈ X, π x ∈ T) :
    ∑ x ∈ X, w x * F (π x) = ∑ n ∈ T, pushW X π w n * F n := by
  rw [← Finset.sum_fiberwise_of_maps_to hπ (fun x => w x * F (π x))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pushW, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

theorem L0 (X : Finset ι) (π : ι → ℕ) (w : ι → R) (f g : ℕ → R) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w f g N = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * f n * g (N - n) := by
  have h := sum_pushforward X _ π w (fun n => f n * g (N - n)) hπ
  unfold S; simp only [mul_assoc] at h ⊢; exact h

theorem L0_M3 (X : Finset ι) (π : ι → ℕ) (w : ι → R) (lam f g : ℕ → R) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w (M3 lam f) g N - S X π w f g N
      = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * lam n * f n * g (N - n) := by
  rw [L0 X π w _ g N hπ, L0 X π w f g N hπ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [M3]; ring

theorem L0_M3_right (X : Finset ι) (π : ι → ℕ) (w : ι → R) (lam f g : ℕ → R) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w f (M3 lam g) N - S X π w f g N
      = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * f n * lam (N - n) * g (N - n) := by
  rw [L0 X π w f _ N hπ, L0 X π w f g N hπ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [M3]; ring

theorem L0_dichotomy (X : Finset ι) (π : ι → ℕ) (w : ι → R) (lam f g : ℕ → R) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w (M3 lam f) g N = S X π w f g N ∨
      ∃ n ∈ Icc 1 (N - 1), pushW X π w n * lam n * f n * g (N - n) ≠ 0 := by
  by_cases h : S X π w (M3 lam f) g N = S X π w f g N
  · exact Or.inl h
  · right
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [← L0_M3 X π w lam f g N hπ]
    exact sub_ne_zero.2 h

theorem blind_all_iff (lam f g : ℕ → R) (N : ℕ) :
    (∀ (κ : Type) (X : Finset κ) (π : κ → ℕ) (w : κ → R), (∀ x ∈ X, π x ∈ Icc 1 (N - 1)) →
        S X π w (M3 lam f) g N = S X π w f g N) ↔
      ∀ n ∈ Icc 1 (N - 1), lam n * f n * g (N - n) = 0 := by
  constructor
  · intro h n hn
    have h1 := h ℕ {n} id (fun _ => 1) (by simpa using hn)
    simp only [S, M3, Finset.sum_singleton, id] at h1
    linear_combination h1
  · intro h κ X π w hπ
    rw [← sub_eq_zero, L0_M3 X π w lam f g N hπ]
    exact Finset.sum_eq_zero fun n hn => by linear_combination pushW X π w n * h n hn

theorem L0_product {κ₁ κ₂ : Type*} (X₁ : Finset κ₁) (X₂ : Finset κ₂) (π₁ : κ₁ → ℕ) (π₂ : κ₂ → ℕ)
    (α : κ₁ → R) (β : κ₂ → R) (F : ℕ → R) :
    ∑ x ∈ X₁ ×ˢ X₂, α x.1 * β x.2 * F (π₁ x.1 * π₂ x.2)
      = ∑ m ∈ X₁.image π₁, ∑ k ∈ X₂.image π₂, pushW X₁ π₁ α m * pushW X₂ π₂ β k * F (m * k) := by
  rw [Finset.sum_product]
  have h1 : ∀ x₁ ∈ X₁, ∑ x₂ ∈ X₂, α x₁ * β x₂ * F (π₁ x₁ * π₂ x₂)
      = α x₁ * ∑ k ∈ X₂.image π₂, pushW X₂ π₂ β k * F (π₁ x₁ * k) := by
    intro x₁ _
    have h := sum_pushforward X₂ (X₂.image π₂) π₂ β (fun k => F (π₁ x₁ * k))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₂ _ => by ring
  rw [Finset.sum_congr rfl h1]
  have h2 := sum_pushforward X₁ (X₁.image π₁) π₁ α
    (fun m => ∑ k ∈ X₂.image π₂, pushW X₂ π₂ β k * F (m * k)) (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem L0_event_twist (X : Finset ι) (T : Finset ℕ) (π : ι → ℕ) (w χ E : ι → R) (F : ℕ → R)
    (hπ : ∀ x ∈ X, π x ∈ T) (hE : ∀ x ∈ X, E x = F (π x)) :
    ∑ x ∈ X, w x * χ x * E x = ∑ n ∈ T, pushW X π (fun x => w x * χ x) n * F n := by
  rw [← sum_pushforward X T π _ F hπ]
  exact Finset.sum_congr rfl fun x hx => by rw [hE x hx]

theorem L0_twist (X : Finset ι) (π : ι → ℕ) (w χ : ι → R) (lam f g : ℕ → R) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π (fun x => w x * χ x) f g N
        = ∑ n ∈ Icc 1 (N - 1), pushW X π (fun x => w x * χ x) n * f n * g (N - n) ∧
      S X π (fun x => w x * χ x) (M3 lam f) g N - S X π (fun x => w x * χ x) f g N
        = ∑ n ∈ Icc 1 (N - 1), pushW X π (fun x => w x * χ x) n * lam n * f n * g (N - n) :=
  ⟨L0 X π _ f g N hπ, L0_M3 X π _ lam f g N hπ⟩

theorem pushW_twist_factor (X : Finset ι) (π : ι → ℕ) (w : ι → R) (c : ℕ → R) (n : ℕ) :
    pushW X π (fun x => w x * c (π x)) n = c n * pushW X π w n := by
  unfold pushW
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [(Finset.mem_filter.1 hx).2]; ring

end General

open ArithmeticFunction

noncomputable def primeInd (n : ℕ) : ℝ := if n.Prime then 1 else 0

noncomputable def lamR (n : ℕ) : ℝ := (liouville n : ℝ)

theorem lamR_prime {p : ℕ} (hp : p.Prime) : lamR p = -1 := by
  unfold lamR
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]; simp

theorem M3_primeInd (n : ℕ) : M3 lamR primeInd n = 0 := by
  by_cases h : n.Prime
  · simp [M3, primeInd, h, lamR_prime h]
  · simp [M3, primeInd, h]

variable {ι : Type*}

theorem goldbach_L0 (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w primeInd primeInd N
      = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * primeInd n * primeInd (N - n) :=
  L0 X π w primeInd primeInd N hπ

theorem goldbach_M3 (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w (M3 lamR primeInd) primeInd N = 0 ∧
      S X π w (M3 lamR primeInd) primeInd N - S X π w primeInd primeInd N
        = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * lamR n * primeInd n * primeInd (N - n) := by
  refine ⟨Finset.sum_eq_zero fun x _ => by rw [M3_primeInd]; ring, L0_M3 X π w lamR _ _ N hπ⟩

theorem goldbach_dichotomy (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w (M3 lamR primeInd) primeInd N = S X π w primeInd primeInd N ∨
      ∃ n ∈ Icc 1 (N - 1), pushW X π w n ≠ 0 ∧ n.Prime ∧ (N - n).Prime := by
  rcases L0_dichotomy X π w lamR primeInd primeInd N hπ with h | ⟨n, hn, hne⟩
  · exact Or.inl h
  · refine Or.inr ⟨n, hn, fun h0 => hne (by rw [h0]; ring), ?_, ?_⟩
    · by_contra hp; exact hne (by simp [primeInd, hp])
    · by_contra hp; exact hne (by simp [primeInd, hp])

theorem goldbach_M3_weighted (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (a : ℕ → ℝ) (N : ℕ)
    (hπ : ∀ x ∈ X, π x ∈ Icc 1 (N - 1)) :
    S X π w (M3 lamR a) primeInd N - S X π w a primeInd N
      = ∑ n ∈ Icc 1 (N - 1), pushW X π w n * lamR n * a n * primeInd (N - n) :=
  L0_M3 X π w lamR a primeInd N hπ

theorem goldbach_blind_all_iff (N : ℕ) :
    (∀ (κ : Type) (X : Finset κ) (π : κ → ℕ) (w : κ → ℝ), (∀ x ∈ X, π x ∈ Icc 1 (N - 1)) →
        S X π w (M3 lamR primeInd) primeInd N = S X π w primeInd primeInd N) ↔
      ¬ ∃ n ∈ Icc 1 (N - 1), n.Prime ∧ (N - n).Prime := by
  rw [blind_all_iff]
  simp only [not_exists, not_and]
  refine forall₂_congr fun n _ => ?_
  by_cases h1 : n.Prime
  · by_cases h2 : (N - n).Prime <;> simp [primeInd, h1, h2, lamR_prime h1]
  · simp [primeInd, h1]

end GoldbachL0

#print axioms GoldbachL0.sum_pushforward
#print axioms GoldbachL0.L0
#print axioms GoldbachL0.L0_M3
#print axioms GoldbachL0.L0_M3_right
#print axioms GoldbachL0.L0_dichotomy
#print axioms GoldbachL0.blind_all_iff
#print axioms GoldbachL0.L0_product
#print axioms GoldbachL0.L0_event_twist
#print axioms GoldbachL0.L0_twist
#print axioms GoldbachL0.pushW_twist_factor
#print axioms GoldbachL0.goldbach_L0
#print axioms GoldbachL0.goldbach_M3
#print axioms GoldbachL0.goldbach_dichotomy
#print axioms GoldbachL0.goldbach_M3_weighted
#print axioms GoldbachL0.goldbach_blind_all_iff

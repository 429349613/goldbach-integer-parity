import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open Finset ArithmeticFunction

namespace GoldbachG6

noncomputable def primeInd (n : ℕ) : ℝ := if n.Prime then 1 else 0

noncomputable def lamR (n : ℕ) : ℝ := (liouville n : ℝ)

theorem lamR_prime {p : ℕ} (hp : p.Prime) : lamR p = -1 := by
  unfold lamR
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]; simp

variable {ι κ : Type*}

def pushW (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ X.filter (fun x => π x = n), w x

def Sound (X : Finset ι) (π : ι → ℕ) (E : ι → ℝ) (N : ℕ) : Prop :=
  ∀ x ∈ X, E x ≠ 0 → (π x).Prime ∧ (N - π x).Prime

theorem sound_factor {X : Finset ι} {π : ι → ℕ} {E : ι → ℝ} {N : ℕ} (hS : Sound X π E N) :
    ∀ x ∈ X, E x = E x * primeInd (π x) * primeInd (N - π x) := by
  intro x hx
  by_cases h : E x = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hS x hx h
    simp [primeInd, h1, h2]

theorem sum_push (X : Finset ι) (π : ι → ℕ) (w : ι → ℝ) (F : ℕ → ℝ) (T : Finset ℕ)
    (hπ : ∀ x ∈ X, π x ∈ T) :
    ∑ x ∈ X, w x * F (π x) = ∑ n ∈ T, pushW X π w n * F n := by
  rw [← Finset.sum_fiberwise_of_maps_to hπ]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold pushW
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

theorem sound_collapse {X : Finset ι} {π : ι → ℕ} {E : ι → ℝ} {N : ℕ} (T : Finset ℕ)
    (hπ : ∀ x ∈ X, π x ∈ T) (hS : Sound X π E N) :
    ∑ x ∈ X, E x = ∑ n ∈ T, pushW X π E n * (primeInd n * primeInd (N - n)) := by
  rw [Finset.sum_congr rfl (sound_factor hS)]
  have := sum_push X π E (fun n => primeInd n * primeInd (N - n)) T hπ
  simpa [mul_assoc] using this

theorem sound_M3_kill {X : Finset ι} {π : ι → ℕ} {E : ι → ℝ} {N : ℕ} (hS : Sound X π E N) :
    ∑ x ∈ X, E x * (1 + lamR (π x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h : E x = 0
  · simp [h]
  · rw [lamR_prime (hS x hx h).1]; ring

theorem relaxed_gap (X : Finset ι) (π : ι → ℕ) (χ : ι → ℝ) (T : Finset ℕ)
    (hπ : ∀ x ∈ X, π x ∈ T) :
    ∑ x ∈ X, χ x * (1 + lamR (π x)) - ∑ x ∈ X, χ x = ∑ n ∈ T, pushW X π χ n * lamR n := by
  have h : ∑ x ∈ X, χ x * (1 + lamR (π x)) - ∑ x ∈ X, χ x = ∑ x ∈ X, χ x * lamR (π x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]; exact sum_push X π χ lamR T hπ

theorem complete_certificate_kill (X : Finset ι) (π : ι → ℕ) (χ : ι → ℝ)
    (hc : ∀ x ∈ X, χ x ≠ 0 → (π x).Prime) :
    ∑ x ∈ X, χ x * (1 + lamR (π x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h : χ x = 0
  · simp [h]
  · rw [lamR_prime (hc x hx h)]; ring

theorem relaxed_dichotomy (X : Finset ι) (π : ι → ℕ) (χ : ι → ℝ) (T : Finset ℕ)
    (hπ : ∀ x ∈ X, π x ∈ T) :
    ((∀ x ∈ X, χ x ≠ 0 → (π x).Prime) →
        ∑ x ∈ X, χ x * (1 + lamR (π x)) - ∑ x ∈ X, χ x = -∑ x ∈ X, χ x) ∧
      ∑ x ∈ X, χ x * (1 + lamR (π x)) - ∑ x ∈ X, χ x = ∑ n ∈ T, pushW X π χ n * lamR n :=
  ⟨fun hc => by rw [complete_certificate_kill X π χ hc]; ring, relaxed_gap X π χ T hπ⟩

theorem one_add_lamR_nonneg (n : ℕ) : 0 ≤ 1 + lamR n := by
  unfold lamR
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [liouville_apply h.ne']
    rcases neg_one_pow_eq_or ℤ (cardFactors n) with h1 | h1 <;> rw [h1] <;> norm_num

theorem minorant_M3_nonpos (X : Finset ι) (π : ι → ℕ) (E B : ι → ℝ)
    (hE : ∀ x ∈ X, E x ≤ primeInd (π x) * B x) :
    ∑ x ∈ X, E x * (1 + lamR (π x)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro x hx
  by_cases hp : (π x).Prime
  · rw [lamR_prime hp]; simp
  · have h1 : E x ≤ 0 := by
      have := hE x hx; simp only [primeInd, hp, ite_false, zero_mul] at this; exact this
    exact mul_nonpos_of_nonpos_of_nonneg h1 (one_add_lamR_nonneg _)

theorem cs_height (Y : Finset κ) (u : κ → ℕ) (S : Finset ℕ) (hu : ∀ y ∈ Y, u y ∈ S)
    (Φ Φ' : κ → ℝ) (g : ℕ → ℝ) (c c' : ℕ) :
    ∑ y ∈ Y, Φ y * Φ' y * g (u y * c) * g (u y * c')
      = ∑ s ∈ S, (∑ y ∈ Y.filter (fun y => u y = s), Φ y * Φ' y) * g (s * c) * g (s * c') := by
  rw [← Finset.sum_fiberwise_of_maps_to hu]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]

theorem sq_expand {ζ : Type*} (Y : Finset κ) (Z : Finset ζ) (A : κ → ζ → ℝ) :
    ∑ y ∈ Y, (∑ z ∈ Z, A y z) ^ 2 = ∑ z ∈ Z, ∑ z' ∈ Z, ∑ y ∈ Y, A y z * A y z' := by
  have h : ∀ y ∈ Y, (∑ z ∈ Z, A y z) ^ 2 = ∑ z ∈ Z, ∑ z' ∈ Z, A y z * A y z' := by
    intro y _; rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

theorem typeII_cs_bound {ζ : Type*} (Y : Finset κ) (Z : Finset ζ) (u : κ → ℕ) (v : ζ → ℕ)
    (S : Finset ℕ) (hu : ∀ y ∈ Y, u y ∈ S) (α : κ → ℝ) (β : ζ → ℝ) (Φ : κ → ζ → ℝ) (g : ℕ → ℝ) :
    (∑ y ∈ Y, α y * ∑ z ∈ Z, β z * Φ y z * g (u y * v z)) ^ 2
      ≤ (∑ y ∈ Y, α y ^ 2) *
        ∑ z ∈ Z, ∑ z' ∈ Z, β z * β z' *
          ∑ s ∈ S, (∑ y ∈ Y.filter (fun y => u y = s), Φ y z * Φ y z') * g (s * v z) * g (s * v z') := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Y α (fun y => ∑ z ∈ Z, β z * Φ y z * g (u y * v z))
  refine le_trans hcs (le_of_eq ?_)
  congr 1
  rw [sq_expand Y Z (fun y z => β z * Φ y z * g (u y * v z))]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [← cs_height Y u S hu (fun y => Φ y z) (fun y => Φ y z') g (v z) (v z'), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

end GoldbachG6

#print axioms GoldbachG6.sound_collapse
#print axioms GoldbachG6.relaxed_dichotomy
#print axioms GoldbachG6.typeII_cs_bound
#print axioms GoldbachG6.minorant_M3_nonpos

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IP-40, §1. A rank bound for reflection concentration

Use the matrix factorization definition of rank, the least inner dimension of
a product X * Y. All matrices have complex entries. The proof projects the
columns off one generating vector at a time. It needs no singular value or
nuclear norm inequality as an input.
-/

noncomputable section

open scoped ComplexConjugate Classical

namespace IP40.Rank

variable {ι κ : Type*} [Fintype ι]

/-- Every square matrix factors through the size of its index set. -/
theorem factor_exists (A : Matrix ι ι ℂ) :
    ∃ r : ℕ, ∃ (X : Matrix ι (Fin r) ℂ) (Y : Matrix (Fin r) ι ℂ), X * Y = A := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, Matrix.of (fun i j => A i (e.symm j)),
    Matrix.of (fun j k => if j = e k then 1 else 0), ?_⟩
  apply Matrix.ext
  intro i k
  simp [Matrix.mul_apply]

/-- Matrix rank via the smallest inner dimension of a factorization. -/
def factorRank (A : Matrix ι ι ℂ) : ℕ := Nat.find (factor_exists A)

/-- Squared Hilbert-Schmidt norm, with columns on the outside. -/
def hs2 (A : Matrix ι ι ℂ) : ℝ := ∑ j, ∑ i, ‖A i j‖ ^ 2

/-- Hilbert-Schmidt pairing against the permutation matrix of a bijection. -/
def overlap (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) : ℂ := ∑ j, A (σ j) j

def permMatrix (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- The trace shorthand agrees exactly with the entrywise pairing. -/
theorem pairing_formula (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    (∑ j, ∑ i, A i j * conj (permMatrix σ i j)) = overlap σ A := by
  simp [permMatrix, overlap]

theorem permutation_energy (σ : Equiv.Perm ι) :
    hs2 (permMatrix σ) = Fintype.card ι := by
  have he (i j : ι) : ‖permMatrix σ i j‖ ^ 2 = if i = σ j then (1 : ℝ) else 0 := by
    by_cases h : i = σ j <;> simp [permMatrix, h]
  simp [hs2, he]

private def outer (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => u i * v j

private def denom (u : ι → ℂ) : ℂ := ∑ i, u i * conj (u i)

private def coeff (u x : ι → ℂ) : ℂ := (∑ i, x i * conj (u i)) / denom u

private def reject (u x : ι → ℂ) (i : ι) : ℂ := x i - u i * coeff u x

private lemma denom_ne {u : ι → ℂ} (hu : u ≠ 0) : denom u ≠ 0 := by
  have h : (∑ i, ‖u i‖ ^ 2) ≠ 0 := by
    intro hz
    apply hu
    funext i
    have hb : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hz] at hb
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u i)] : ‖u i‖ = 0)
  have hd : denom u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [denom, Complex.ofReal_sum, Complex.sq_norm, Complex.mul_conj]
  rw [hd]
  exact Complex.ofReal_ne_zero.mpr h

private lemma reject_self (u : ι → ℂ) : reject u u = 0 := by
  by_cases hu : u = 0
  · simp [hu, reject, funext_iff]
  · have h : coeff u u = 1 := div_self (denom_ne hu)
    funext i
    simp [reject, h]

private lemma reject_orthogonal (u x : ι → ℂ) :
    ∑ i, reject u x i * conj (u i) = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · calc
      _ = (∑ i, x i * conj (u i)) - coeff u x * denom u := by
        rw [denom, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold reject
        ring
      _ = 0 := by rw [coeff, div_mul_cancel₀ _ (denom_ne hu), sub_self]

private lemma nonneg (A : Matrix ι ι ℂ) : 0 ≤ hs2 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma pythagoras (Q P : Matrix ι ι ℂ)
    (h : ∀ j, ∑ i, Q i j * conj (P i j) = 0) :
    hs2 (Q + P) = hs2 Q + hs2 P := by
  have hz (j : ι) : ∑ i, 2 * (Q i j * conj (P i j)).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, h j]
    simp
  simp only [hs2, Matrix.add_apply, Complex.sq_norm, Complex.normSq_add,
    Finset.sum_add_distrib, hz, add_zero]

private lemma outer_bound (σ : Equiv.Perm ι) (u v : ι → ℂ) :
    ‖overlap σ (outer u v)‖ ^ 2 ≤ hs2 (outer u v) := by
  have ht : ‖overlap σ (outer u v)‖ ≤ ∑ j, ‖u (σ j)‖ * ‖v j‖ := by
    simpa only [overlap, outer, Matrix.of_apply, norm_mul] using
      norm_sum_le Finset.univ (fun j => u (σ j) * v j)
  calc
    _ ≤ (∑ j, ‖u (σ j)‖ * ‖v j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans ht)).mpr ht
    _ ≤ (∑ j, ‖u (σ j)‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖u (σ j)‖) (fun j => ‖v j‖)
    _ = _ := by
      rw [Equiv.sum_comp σ (fun i => ‖u i‖ ^ 2), Finset.mul_sum]
      unfold hs2
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      simp only [outer, Matrix.of_apply, norm_mul, mul_pow]

private lemma join_bound {p q A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hp : p ^ 2 ≤ A) (hq : q ^ 2 ≤ r * B) :
    (q + p) ^ 2 ≤ (r + 1) * (B + A) := by
  have hprod := mul_le_mul hp hq (sq_nonneg q) hA
  have hcross : 2 * p * q ≤ r * A + B := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hr hA) hB)
    nlinarith only [hprod, sq_nonneg (r * A - B)]
  nlinarith only [hp, hq, hcross]

/-- Orthogonal elimination, carried out for every column simultaneously. -/
private lemma split_sum (s : Finset κ) (u : ι → ℂ) (x y : κ → ι → ℂ) :
    ∃ w : ι → ℂ, (∑ k ∈ s, outer (x k) (y k)) =
      (∑ k ∈ s, outer (reject u (x k)) (y k)) + outer u w := by
  refine ⟨fun j => ∑ k ∈ s, coeff u (x k) * y k j, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply, Matrix.add_apply, outer, Matrix.of_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold reject
  ring

private lemma split_orthogonal (s : Finset κ) (u w : ι → ℂ) (x y : κ → ι → ℂ) (j : ι) :
    ∑ i, (∑ k ∈ s, outer (reject u (x k)) (y k)) i j * conj (outer u w i j) = 0 := by
  simp only [Matrix.sum_apply, outer, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  calc
    _ = (∑ i, reject u (x k) i * conj (u i)) * (y k j * conj (w j)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    _ = 0 := by rw [reject_orthogonal, zero_mul]

private lemma family_bound (σ : Equiv.Perm ι) (s : Finset κ) (x y : κ → ι → ℂ) :
    ‖overlap σ (∑ k ∈ s, outer (x k) (y k))‖ ^ 2 ≤
      (s.card : ℝ) * hs2 (∑ k ∈ s, outer (x k) (y k)) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [overlap]
  | @insert k s hk ih =>
    let u := x k
    let Q := ∑ t ∈ s, outer (reject u (x t)) (y t)
    obtain ⟨w, hw⟩ := split_sum (insert k s) u x y
    have hQ : (∑ t ∈ insert k s, outer (reject u (x t)) (y t)) = Q := by
      rw [Finset.sum_insert hk, show x k = u from rfl, reject_self]
      have hz : outer (0 : ι → ℂ) (y k) = 0 := by
        apply Matrix.ext
        intro i j
        simp [outer]
      rw [hz, zero_add]
    rw [hQ] at hw
    have hp : hs2 (Q + outer u w) = hs2 Q + hs2 (outer u w) :=
      pythagoras _ _ (split_orthogonal s u w x y)
    have ho : overlap σ (Q + outer u w) = overlap σ Q + overlap σ (outer u w) := by
      simp only [overlap, Matrix.add_apply, Finset.sum_add_distrib]
    rw [hw, hp, ho, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le _ _) |>.trans ?_
    exact join_bound (nonneg _) (nonneg Q) (Nat.cast_nonneg _) (outer_bound σ u w)
      (ih (fun t => reject u (x t)))

/-- The unnormalized rank bound holds for an arbitrary permutation. -/
theorem overlap_sq_le_rank (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    ‖overlap σ A‖ ^ 2 ≤ (factorRank A : ℝ) * hs2 A := by
  obtain ⟨X, Y, hXY⟩ := Nat.find_spec (factor_exists A)
  have he : (∑ k, outer (fun i => X i k) (fun j => Y k j)) = A := by
    refine Eq.trans ?_ hXY
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, outer, Matrix.of_apply]
  have h := family_bound σ Finset.univ (fun k i => X i k) (fun k j => Y k j)
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Reversal of the zero-based indices models n ↦ N − n on 1,...,N−1. -/
theorem reflection_rank_bound (N : ℕ) (A : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) :
    ‖overlap Fin.revPerm A‖ ^ 2 / (hs2 A * hs2 (permMatrix (@Fin.revPerm (N - 1)))) ≤
      (factorRank A : ℝ) / ((N - 1 : ℕ) : ℝ) := by
  rw [permutation_energy, Fintype.card_fin]
  by_cases hdim : N - 1 = 0
  · rw [show ((N - 1 : ℕ) : ℝ) = 0 by rw [hdim, Nat.cast_zero]]
    simp
  by_cases hA : hs2 A = 0
  · rw [hA, zero_mul, div_zero]
    positivity
  have hd : 0 < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdim
  have ht : 0 < hs2 A := lt_of_le_of_ne (nonneg A) (Ne.symm hA)
  rw [div_le_div_iff₀ (mul_pos ht hd) hd, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (overlap_sq_le_rank Fin.revPerm A) hd.le

end IP40.Rank

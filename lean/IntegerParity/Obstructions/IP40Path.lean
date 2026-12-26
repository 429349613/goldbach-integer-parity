import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# IP-40, §4. Projected reflection paths

Labels are integers so there is no truncated subtraction.  The support can be the
primes in a finite window, a punctured set, or any finite set of integers.  The
matrix result also allows an arbitrary finite restriction of the vertex set.
-/

namespace IP40.Path

/-- The exact path before inserting the vertex masks. -/
theorem reflected_path (N a c n : ℤ) :
    N + 2 * (a + c) - (N + 2 * c - n) = n + 2 * a ∧
    N + 2 * a - (N + 2 * (a + c) - (N + 2 * c - n)) = N - n := by
  constructor <;> ring

/-- Weighted support-free form of the endpoint calculation. -/
theorem endpoints {x y z w N a c : ℤ} (h₁ : x + y = N + 2 * a)
    (h₂ : y + z = N + 2 * (a + c)) (h₃ : z + w = N + 2 * c) :
    x + w = N := by
  calc
    x + w = (x + y) - (y + z) + (z + w) := by ring
    _ = N := by rw [h₁, h₂, h₃]; ring

variable {ι K : Type*} [Semiring K]

/-- The masked reflection matrix on the supplied labels. -/
def masked (S : Finset ℤ) (x : ι → ℤ) (N h : ℤ) : Matrix ι ι K :=
  Matrix.of fun i j =>
    if x i ∈ S ∧ x j ∈ S ∧ x i + x j = N + 2 * h then 1 else 0

/-- An absent central representation kills each summand before any averaging. -/
theorem path_term_zero (S : Finset ℤ) (x : ι → ℤ) (N a c : ℤ)
    (h0 : ∀ n ∈ S, N - n ∉ S) (i j k l : ι) :
    (masked S x N a i j : K) * masked S x N (a + c) j k * masked S x N c k l = 0 := by
  by_cases h₁ : x i ∈ S ∧ x j ∈ S ∧ x i + x j = N + 2 * a
  · by_cases h₂ : x j ∈ S ∧ x k ∈ S ∧ x j + x k = N + 2 * (a + c)
    · by_cases h₃ : x k ∈ S ∧ x l ∈ S ∧ x k + x l = N + 2 * c
      · have he := endpoints h₁.2.2 h₂.2.2 h₃.2.2
        have hw : N - x i = x l := by rw [← he]; ring
        exact (h0 (x i) h₁.1 (hw.symm ▸ h₃.2.1)).elim
      · simp [masked, h₃]
    · simp [masked, h₂]
  · simp [masked, h₁]

/-- The full product vanishes over every semiring and for all integer shifts. -/
theorem three_step_zero [Fintype ι] (S : Finset ℤ) (x : ι → ℤ) (N a c : ℤ)
    (h0 : ∀ n ∈ S, N - n ∉ S) :
    (masked S x N a : Matrix ι ι K) * masked S x N (a + c) * masked S x N c = 0 := by
  apply Matrix.ext
  intro i l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => path_term_zero S x N a c h0 i j k l

end IP40.Path

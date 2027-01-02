import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open Finset ArithmeticFunction Filter

namespace GoldbachSalvage

noncomputable def lam (n : ℕ) : ℝ := (liouville n : ℝ)

theorem lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  unfold lam
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]; simp

theorem lam_cases (n : ℕ) : lam n = 0 ∨ lam n = 1 ∨ lam n = -1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · left; subst h; simp [lam]
  · right
    unfold lam
    rw [liouville_apply h.ne']
    rcases neg_one_pow_eq_or ℤ (cardFactors n) with h1 | h1 <;> simp [h1]

theorem lam_mul_self_add_nonneg (n : ℕ) : 0 ≤ (1 + lam n) * lam n := by
  rcases lam_cases n with h | h | h <;> rw [h] <;> norm_num

theorem m3_rough_nonneg (N : ℕ) (S : Finset ℕ) :
    0 ≤ ∑ p ∈ S, (1 + lam (N - p)) * lam (N - p) :=
  sum_nonneg (fun p _ => lam_mul_self_add_nonneg (N - p))

def roughSet (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ ∀ q ∈ (N - p).primeFactors, N ≤ q ^ 3)

noncomputable def CroughW (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ roughSet N, w p * lam (N - p)

def Pη (η : ℝ) (main : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, Even N → CroughW (fun _ => 1) N ≤ -η * main N

theorem m3_violates_P (N : ℕ) {η m : ℝ} (hη : 0 < η) (hm : 0 < m) :
    ¬ (CroughW (fun p => 1 + lam (N - p)) N ≤ -η * m) := by
  intro h
  have h0 := m3_rough_nonneg N (roughSet N)
  have : 0 < η * m := mul_pos hη hm
  unfold CroughW at h
  linarith

noncomputable def nu (N₀ p : ℕ) : ℝ := 1 + lam (N₀ - p)

noncomputable def repW (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ (N - p).Prime), w p * w (N - p)

theorem global_M3_kills (N₀ : ℕ) : repW (nu N₀) N₀ = 0 := by
  unfold repW
  apply sum_eq_zero
  intro p hp
  simp only [mem_filter] at hp
  have : nu N₀ p = 0 := by
    unfold nu; rw [lam_prime hp.2.2]; ring
  rw [this, zero_mul]

noncomputable def Lam (n : ℕ) : ℝ := (vonMangoldt n : ℝ)

noncomputable def cV (V : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V), ((moebius d : ℤ) : ℝ)

noncomputable def BII (N : ℕ) (U V : ℝ) : ℝ :=
  -∑ m ∈ range N, ∑ k ∈ range N,
    if (U < m ∧ V < k ∧ m * k < N) then Lam m * cV V k * Lam (N - m * k) else 0

def GII_at (Bsharp S : ℕ → ℝ) (ε B : ℝ) (N : ℕ) : Prop :=
  let U : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log N) ^ B
  BII N U U ≥ Bsharp N - (1 - ε) * S N * N

def BV_at (A B : ℝ) (N : ℕ) : Prop :=
  ∑ d ∈ (range (⌊Real.sqrt N / (Real.log N) ^ B⌋₊ + 1)).filter (fun d => 0 < d ∧ Nat.Coprime d N),
    |(((range N).filter (fun p => p.Prime ∧ p % d = N % d)).card : ℝ)
      - (((range N).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ)|
    ≤ (N : ℝ) / (Real.log N) ^ A

def C4_chain (Bsharp S : ℕ → ℝ) (ε B A : ℝ) : Prop :=
  ∀ᶠ N in atTop, Even N → BV_at A B N → GII_at Bsharp S ε B N →
    ∃ p, p.Prime ∧ (N - p).Prime ∧ p < N

def Skew_at (η : ℝ) (main : ℕ → ℝ) (N : ℕ) : Prop :=
  (((roughSet N).filter (fun p => ¬ (N - p).Prime)).card : ℝ)
    ≤ ((roughSet N).card : ℝ) / 2 - η * main N

end GoldbachSalvage

#print axioms GoldbachSalvage.m3_violates_P
#print axioms GoldbachSalvage.global_M3_kills
#print axioms GoldbachSalvage.lam_mul_self_add_nonneg

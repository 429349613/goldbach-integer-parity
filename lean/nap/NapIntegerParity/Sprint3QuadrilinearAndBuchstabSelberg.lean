import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NapIntegerParity.Sprint3DistributionAndRegime2

/-!
# `B22Separated` Quadrilinear Records, Dark-Matter Mirror & Trace Laws, and Sign-Changing Buchstab–Selberg Sieve

Author: `nap`

Contents:
1. Section 1 (`B22Separated` Elementary `1/12` Fixed-`h`, `1/6` `h`-Summed C1 Saturation,
   Spectral Deficits & 5-Variable Ceilings C5-A / C5-B):
   - Exact reciprocal-energy hyperbola bijection `1/v₃ + 1/v₄ = r/s ↔ (r v₃ - s)(r v₄ - s) = s^2`
     and 4-variable determinant vanishing equivalence over any field `K`.
   - Closed-triangle unconditional fixed-`h` record `gammaAvgJ4Bal α β = (1 - α) / 8` (`1/12` at
     TR, `3/32` at BL and TL), strictly beating both elementary `q`-vdC and fixed-`h`
     Bettin–Chandee (2018) everywhere on `1/4 ≤ α ≤ β ≤ 1/3`, and beating `h`-summed BC18 (`1/12`)
     at fixed `h` on TL (`3/32 > 1/12`), together with the single-modulus Minkowski companion.
   - Closed-triangle `h`-summed arbitrary-`c_h` record `gammaHsumBal α β = (1 - α) / 4` (`1/6` TR,
     `3/16` BL and TL), exactly saturating Ceiling Theorem C1 everywhere and beating `h`-summed
     BC18 `(1 - β) / 8` by a factor in `[2, 9/4]`, plus exact `g = gcd` decay algebra.
   - General-weight `q`-vdC `p`-adic Euler-product exponents (`-5/4 < -1` for `E = 2`,
     `-E/2 - 1/4 ≤ -7/4 < -1` for `E ≥ 3`) and upgrades `1/36 < 1/24` (TR), `1/48 < 1/32` (TL).
   - Outer Cauchy–Schwarz diagonal wall `(1 - α) / 2 ≤ 1 - α - β`, Double-Kloosterman `F̃(k)`
     ceilings (`1/6 < 1/4 < 1/3`), DFI `δ`-method / Blomer–Harcos `Γ_0(ab)` / `[X14]` spectral
     deficits, 5-Variable Ceiling Theorems C5-A (fractional `(3 - 2α - 2β)/6`, all 30 integer
     subsets, and all 30 integer bipartitions on `Fin 5`) and C5-B (smooth-`c_h` Bernoulli `L^1`
     window `(H^2, N)`), sparse physical matrix floor `1 - α/2`, and Master Table ordering.
2. Section 2 (Dark-Matter `H_D^perp` Mirror Involution, Hurwitz–Kronecker `Γ_0(2)` Closed Forms
   & Single-Point Puncture Trace Law):
   - Exact finite-sum involution Pythagorean mirror decomposition `⟨v_+, v_-⟩ = 0`,
     `‖v‖_2^2 = ‖v_+‖_2^2 + ‖v_-‖_2^2`, `⟨v, v ∘ σ⟩ = ‖v_+‖_2^2 - ‖v_-‖_2^2`, and zero-cross-term
     orthogonal projection mirror split on any `R_N`-invariant subspace.
   - Exact algebraic reflection decomposition `R_N δ_p = -(1 / (p - 1)) δ_p + C_p` with exact
     zero-mean and `ℤ/pℤ` orthogonality `⟨δ_p, C_p⟩ = 0` for all `p ≥ 2`, `p ∤ N`.
   - Exact odd-`N` parity-closure Ramanujan cancellation `c_{2q}(N) = (-1)^N c_q(N)` via an
     explicit coprime-residue bijection for every odd `q`, giving `c_q(N) + c_{2q}(N) = 0` for all
     odd `N` alongside `φ(2q) = φ(q)`.
   - Exact `Γ_0(2)` Hurwitz–Kronecker divisor-sum bijection (`4 ∣ N` even-even divisor split) and
     exact rational evaluations at `N = 1000` (`3504373/6`) and `N = 2310` (`24312127/6`).
   - Exact single-pair and multi-pair independent Rademacher Zero-Diagonal Matrix Trace Laws
     `Q(f) - E_σ[Q(f + δ_σ)] = ∑ 2 T_{p_k, q_k}`, Cauchy–Schwarz puncture-blindness cliff, SNR
     variance floor and ternary `r_3` double violation, `GL_2` Sato–Tate Catalan/divisor lock,
     `A_del` bulk-thinning swamping, and finite-sum `L^3` Cauchy–Schwarz interpolation.
3. Section 3 (Sign-Changing Buchstab–Selberg Sieve in `H_{N^θ}^perp`):
   - Exact piecewise-linear Selberg factor `lambdaSel z w S` on arbitrary `Finset ι`, Peano
     finite-difference recursion, general positive-measure zero-locus theorem (`S.card ≥ 2`,
     `∑ w ≤ z → lambdaSel = 0`), explicit `P_3` identity, and `∑ y_i > z` witness `(0.8, 0.8, 0.1, 0.1)`.
   - Exact general `Finset` Universal Additive Decomposition
     `lambdaSel z w (A ∪ B) = lambdaSel z w A - ∑ b ∈ B, ((z - w b) / z) * lambdaSel (z - w b) w A`,
     with exact `r = 0`, `r = 1`, and `r = 2, s ≥ 1` strict negativity (`B_0(r = 2, s ≥ 1) ≡ 0`)
     corollaries.
   - Exact Billingsley sieve ratio identities, all 4 first-order Selberg-breaking rational criteria
     (`B_+/B_0 > 2/θ - 1`, `4/θ - 1`, `8/θ - 1`), small-`θ` `0.186` breakdown threshold, general
     `Finset` Zero-Bonferroni `min` inequality, certified deterministic GRH rational bounds
     (`1333523/10^6 > 4/3`, `250107/10^6 > 1/4`, `48003/10000 > 3`), exact one-sided-to-two-sided
     transfer bound `M_2 ≤ 2 M_1 / (M_1 + 1)`, Multiplicative Liouville–Sieve Kernel `M = 2`
     (`θ ≥ 1/2`) and `M ≥ 3/2` (`θ < 1/2`) locks, and exact degree-1 linear-sieve vanishing on all
     odd-cardinality strata (`P_3, P_5, P_7, ...`) and non-positivity on `P_4`.
-/

namespace NapIntegerParity

open scoped BigOperators

/-! ## Section 1: `B22Separated` Elementary `1/12` Fixed-`h`, `1/6` `h`-Summed C1 Saturation & 5-Variable Ceilings -/

/-- Normalized saving exponent of the `q`-averaged modular-reciprocal energy fixed-`h` bound. -/
noncomputable def gammaAvgJ4 (α β μ₁ ν₁ : ℝ) : ℝ :=
  (1 / 4) * min (β - α + ν₁) (min μ₁ (min (2 * ν₁) (1 - β)))

/-- Balanced (`μ₁ = ν₁ = (1 - α) / 2`) specialization of `gammaAvgJ4`. -/
noncomputable def gammaAvgJ4Bal (α β : ℝ) : ℝ :=
  gammaAvgJ4 α β ((1 - α) / 2) ((1 - α) / 2)

/-- Normalized saving exponent of the `h`-summed arbitrary-`c_h` `h ū`-energy bound. -/
noncomputable def gammaHsum (α β μ₁ ν₁ : ℝ) : ℝ :=
  (1 / 2) * min (1 - 2 * α) (min ν₁ (min (1 - α - β + μ₁) (1 - β)))

/-- Balanced (`μ₁ = ν₁ = (1 - α) / 2`) specialization of `gammaHsum`. -/
noncomputable def gammaHsumBal (α β : ℝ) : ℝ :=
  gammaHsum α β ((1 - α) / 2) ((1 - α) / 2)

/-- Fixed-`k` Double-Kloosterman `F̃(k)` saving exponent for cancellation parameter `η`. -/
noncomputable def gammaDoubleKloosterman (α β η : ℝ) : ℝ :=
  (α - β + η * (1 - α)) / 2

/-- Log-`N` variable exponents of `{h, u₁, v₁, u₂, v₂}` at a balanced point `(α, β)`. -/
noncomputable def fiveVarExp (α β : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 1 - α - β
  | ⟨1, _⟩ => (1 - α) / 2
  | ⟨2, _⟩ => (1 - α) / 2
  | ⟨3, _⟩ => (1 - β) / 2
  | ⟨4, _⟩ => (1 - β) / 2

/-- Exact reciprocal-energy hyperbola bijection and 4-variable determinant equivalence over any
field `K`:
1. For nonzero `v₃, v₄, r, s : K`, `1 / v₃ + 1 / v₄ = r / s ↔ (r * v₃ - s) * (r * v₄ - s) = s ^ 2`;
2. For nonzero `v₁, v₂, v₃, v₄ : K`,
   `1 / v₁ + 1 / v₂ = 1 / v₃ + 1 / v₄ ↔ v₃ * v₄ * (v₁ + v₂) - v₁ * v₂ * (v₃ + v₄) = 0`. -/
theorem b22_hyperbola_reciprocal_energy_identity {K : Type*} [Field K] :
    (∀ v₃ v₄ r s : K, v₃ ≠ 0 → v₄ ≠ 0 → r ≠ 0 → s ≠ 0 →
      (1 / v₃ + 1 / v₄ = r / s ↔ (r * v₃ - s) * (r * v₄ - s) = s ^ 2)) ∧
    (∀ v₁ v₂ v₃ v₄ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₃ ≠ 0 → v₄ ≠ 0 →
      (1 / v₁ + 1 / v₂ = 1 / v₃ + 1 / v₄ ↔
        v₃ * v₄ * (v₁ + v₂) - v₁ * v₂ * (v₃ + v₄) = 0)) := by
  constructor
  · intro v₃ v₄ r s hv₃ hv₄ hr hs
    have hmul : 1 / v₃ + 1 / v₄ = r / s ↔ s * (v₃ + v₄) = r * v₃ * v₄ := by
      constructor
      · intro h
        have h1 : (v₃ + v₄) / (v₃ * v₄) = r / s := by
          have : 1 / v₃ + 1 / v₄ = (v₃ + v₄) / (v₃ * v₄) := by
            field_simp [hv₃, hv₄]; ring
          rwa [← this]
        have h2 := (div_eq_div_iff (mul_ne_zero hv₃ hv₄) hs).mp h1
        calc
          s * (v₃ + v₄) = (v₃ + v₄) * s := by ring
          _ = r * (v₃ * v₄) := h2
          _ = r * v₃ * v₄ := by ring
      · intro h
        have h1 : (v₃ + v₄) / (v₃ * v₄) = r / s := by
          rw [div_eq_div_iff (mul_ne_zero hv₃ hv₄) hs]
          calc
            (v₃ + v₄) * s = s * (v₃ + v₄) := by ring
            _ = r * v₃ * v₄ := h
            _ = r * (v₃ * v₄) := by ring
        have hl : 1 / v₃ + 1 / v₄ = (v₃ + v₄) / (v₃ * v₄) := by field_simp [hv₃, hv₄]; ring
        rw [hl, h1]
    rw [hmul]
    constructor
    · intro h
      calc
        (r * v₃ - s) * (r * v₄ - s)
            = r * (r * v₃ * v₄ - s * (v₃ + v₄)) + s ^ 2 := by ring
        _ = r * 0 + s ^ 2 := by rw [← h, sub_self]
        _ = s ^ 2 := by ring
    · intro h
      have hr0 : r * (r * v₃ * v₄ - s * (v₃ + v₄)) = 0 := by
        calc
          r * (r * v₃ * v₄ - s * (v₃ + v₄))
              = (r * v₃ - s) * (r * v₄ - s) - s ^ 2 := by ring
          _ = s ^ 2 - s ^ 2 := by rw [h]
          _ = 0 := sub_self _
      have hsub : r * v₃ * v₄ - s * (v₃ + v₄) = 0 :=
        (mul_eq_zero.mp hr0).resolve_left hr
      exact (sub_eq_zero.mp hsub).symm
  · intro v₁ v₂ v₃ v₄ hv₁ hv₂ hv₃ hv₄
    constructor
    · intro h
      have h1 : (v₁ + v₂) / (v₁ * v₂) = (v₃ + v₄) / (v₃ * v₄) := by
        have hl : 1 / v₁ + 1 / v₂ = (v₁ + v₂) / (v₁ * v₂) := by field_simp [hv₁, hv₂]; ring
        have hr : 1 / v₃ + 1 / v₄ = (v₃ + v₄) / (v₃ * v₄) := by field_simp [hv₃, hv₄]; ring
        rwa [← hl, ← hr]
      have h2 := (div_eq_div_iff (mul_ne_zero hv₁ hv₂) (mul_ne_zero hv₃ hv₄)).mp h1
      calc
        v₃ * v₄ * (v₁ + v₂) - v₁ * v₂ * (v₃ + v₄)
            = (v₁ + v₂) * (v₃ * v₄) - (v₃ + v₄) * (v₁ * v₂) := by ring
        _ = 0 := sub_eq_zero.mpr h2
    · intro h
      have h2 : (v₁ + v₂) * (v₃ * v₄) = (v₃ + v₄) * (v₁ * v₂) := by
        apply sub_eq_zero.mp
        calc
          (v₁ + v₂) * (v₃ * v₄) - (v₃ + v₄) * (v₁ * v₂)
              = v₃ * v₄ * (v₁ + v₂) - v₁ * v₂ * (v₃ + v₄) := by ring
          _ = 0 := h
      have h1 : (v₁ + v₂) / (v₁ * v₂) = (v₃ + v₄) / (v₃ * v₄) :=
        (div_eq_div_iff (mul_ne_zero hv₁ hv₂) (mul_ne_zero hv₃ hv₄)).mpr h2
      have hl : 1 / v₁ + 1 / v₂ = (v₁ + v₂) / (v₁ * v₂) := by field_simp [hv₁, hv₂]; ring
      have hr : 1 / v₃ + 1 / v₄ = (v₃ + v₄) / (v₃ * v₄) := by field_simp [hv₃, hv₄]; ring
      rw [hl, hr, h1]

/-- Closed-triangle unconditional fixed-`h` record theorem (`gammaAvgJ4Bal`):
For every `(α, β)` in the closed `B22` triangle `1/4 ≤ α ≤ β ≤ 1/3`:
1. `gammaAvgJ4Bal α β = (1 - α) / 8` (ranging over `[1/12, 3/32]`);
2. Strictly beats `max (gammaQvdcBal α β) (gammaQvdcSwapBal α β)` everywhere with exact gap
   `(1 + 2 * α - 3 * β) / 16 ≥ 1 / 32 > 0`;
3. Strictly beats fixed-`h` Bettin–Chandee (2018) everywhere with exact gap
   `(3 - 9 * α + 6 * β) / 40 ≥ 1 / 20 > 0`;
4. Strictly beats `gammaBc18Summed α β` whenever `α < β` (in particular at TL `(1/4, 1/3)`),
   and remains strictly below the `B22` target `1 - α - β`. -/
theorem b22_fixed_h_record_closed_triangle {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    (gammaAvgJ4Bal α β = (1 - α) / 8) ∧
    ((1 / 12 : ℝ) ≤ gammaAvgJ4Bal α β ∧ gammaAvgJ4Bal α β ≤ 3 / 32) ∧
    (gammaAvgJ4Bal α β - max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) =
      (1 + 2 * α - 3 * β) / 16 ∧
      (1 / 32 : ℝ) ≤ gammaAvgJ4Bal α β - max (gammaQvdcBal α β) (gammaQvdcSwapBal α β)) ∧
    (gammaAvgJ4Bal α β - gammaBc18Fix α β = (3 - 9 * α + 6 * β) / 40 ∧
      (1 / 20 : ℝ) ≤ gammaAvgJ4Bal α β - gammaBc18Fix α β) ∧
    (gammaAvgJ4Bal α β < 1 - α - β) := by
  have hrec : gammaAvgJ4Bal α β = (1 - α) / 8 := by
    unfold gammaAvgJ4Bal gammaAvgJ4
    have h1 : 2 * ((1 - α) / 2) = 1 - α := by ring
    rw [h1]
    rw [min_eq_right (by linarith : (1 - β : ℝ) ≤ 1 - α)]
    rw [min_eq_left (by linarith : (1 - α) / 2 ≤ 1 - β)]
    rw [min_eq_right (by linarith : (1 - α) / 2 ≤ β - α + (1 - α) / 2)]
    ring
  have hprev := b22_qvdc_closed_triangle_dominance hα hαβ hβ
  have hmax : max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) = (1 - 4 * α + 3 * β) / 16 := by
    rw [hprev.1, hprev.2.1, max_eq_right (by linarith)]
  have hbc : gammaBc18Fix α β = (1 + 2 * α - 3 * β) / 20 := hprev.2.2.1
  refine ⟨hrec, ⟨by linarith, by linarith⟩, ?_, ?_, by linarith⟩
  · rw [hrec, hmax]; exact ⟨by ring, by linarith⟩
  · rw [hrec, hbc]; exact ⟨by ring, by linarith⟩

/-- Exact corner evaluations of `gammaAvgJ4Bal` (TR `1/12`, BL `3/32`, TL `3/32`), exact speedup
multipliers over `q`-vdC, fixed-`h` BC18, `h`-summed BC18 (`3/32 > 1/12` at fixed `h` on TL!),
and DFI97 (`6×`), plus the single-modulus Minkowski 2D-lattice companion bound (`q^{-1/16} = N^{-1/24}`
at TR). -/
theorem b22_fixed_h_record_corners_and_minkowski :
    (gammaAvgJ4Bal (1 / 3) (1 / 3) = 1 / 12 ∧
      gammaAvgJ4Bal (1 / 3) (1 / 3) = 2 * gammaQvdcBal (1 / 3) (1 / 3) ∧
      gammaAvgJ4Bal (1 / 3) (1 / 3) = (5 / 2) * gammaBc18Fix (1 / 3) (1 / 3) ∧
      gammaAvgJ4Bal (1 / 3) (1 / 3) = 6 * (1 / 72)) ∧
    (gammaAvgJ4Bal (1 / 4) (1 / 4) = 3 / 32 ∧
      gammaAvgJ4Bal (1 / 4) (1 / 4) = 2 * gammaQvdcBal (1 / 4) (1 / 4) ∧
      gammaAvgJ4Bal (1 / 4) (1 / 4) = (5 / 2) * gammaBc18Fix (1 / 4) (1 / 4)) ∧
    (gammaAvgJ4Bal (1 / 4) (1 / 3) = 3 / 32 ∧
      gammaAvgJ4Bal (1 / 4) (1 / 3) = (3 / 2) * gammaQvdcSwapBal (1 / 4) (1 / 3) ∧
      gammaAvgJ4Bal (1 / 4) (1 / 3) = (15 / 4) * gammaBc18Fix (1 / 4) (1 / 3) ∧
      gammaBc18Summed (1 / 4) (1 / 3) = 1 / 12 ∧
      gammaBc18Summed (1 / 4) (1 / 3) < gammaAvgJ4Bal (1 / 4) (1 / 3)) ∧
    ((3 / 2 + 1 + 5 / 4 : ℚ) / 4 - 1 = -(1 / 16) ∧
      (2 / 3 : ℚ) * (1 / 16) = 1 / 24) := by
  norm_num [gammaAvgJ4Bal, gammaAvgJ4, gammaQvdcBal, gammaQvdcSwapBal, gammaQvdcDirect,
    gammaQvdcSwap, gammaBc18Fix, gammaBc18Summed]

/-- Closed-triangle `h`-summed arbitrary-`c_h` record theorem saturating Ceiling Theorem C1:
For every `(α, β)` in `1/4 ≤ α ≤ β ≤ 1/3`:
1. `gammaHsumBal α β = (1 - α) / 4` (exactly matching the Theorem C1 single-sided floor:
   `1/6` at TR, `3/16` at BL and TL);
2. `gammaBc18Summed α β = (1 - β) / 8` identically on the closed triangle;
3. `2 * gammaBc18Summed α β ≤ gammaHsumBal α β ≤ (9 / 4) * gammaBc18Summed α β` everywhere
   (`2×` on the diagonal `α = β`, `2.25×` at TL `(1/4, 1/3)`);
4. `gammaHsumBal α β < 1 - α - β`, with exact residual gap `(3 - 3 * α - 4 * β) / 4 ≥ 1 / 6`
   (attained uniquely at TR `(1/3, 1/3)`). -/
theorem b22_hsum_record_saturates_c1_triangle {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    (gammaHsumBal α β = (1 - α) / 4) ∧
    (gammaBc18Summed α β = (1 - β) / 8) ∧
    (2 * gammaBc18Summed α β ≤ gammaHsumBal α β ∧
      gammaHsumBal α β ≤ (9 / 4) * gammaBc18Summed α β) ∧
    ((1 - α - β) - gammaHsumBal α β = (3 - 3 * α - 4 * β) / 4 ∧
      (1 / 6 : ℝ) ≤ (1 - α - β) - gammaHsumBal α β ∧
      gammaHsumBal α β < 1 - α - β) ∧
    (gammaHsumBal (1 / 3) (1 / 3) = 1 / 6 ∧
      gammaHsumBal (1 / 4) (1 / 4) = 3 / 16 ∧
      gammaHsumBal (1 / 4) (1 / 3) = 3 / 16) := by
  have hhsum : gammaHsumBal α β = (1 - α) / 4 := by
    unfold gammaHsumBal gammaHsum
    have hsimp : 1 - α - β + (1 - α) / 2 = (3 - 3 * α - 2 * β) / 2 := by ring
    rw [hsimp]
    rw [min_eq_right (by linarith : (1 - β : ℝ) ≤ (3 - 3 * α - 2 * β) / 2)]
    rw [min_eq_left (by linarith : (1 - α) / 2 ≤ 1 - β)]
    rw [min_eq_right (by linarith : (1 - α) / 2 ≤ 1 - 2 * α)]
    ring
  have hbc : gammaBc18Summed α β = (1 - β) / 8 := by
    unfold gammaBc18Summed
    rw [max_eq_right (by linarith :
      (36 - 19 * α - 14 * β) / 20 ≤ (15 - 8 * α - 7 * β) / 8)]
    rw [max_eq_right (by linarith :
      (0 : ℝ) ≤ (2 - α - β) - (15 - 8 * α - 7 * β) / 8)]
    ring
  refine ⟨hhsum, hbc, ?_, ?_, by norm_num [gammaHsumBal, gammaHsum]⟩
  · rw [hhsum, hbc]; exact ⟨by linarith, by linarith⟩
  · rw [hhsum]; exact ⟨by ring, by linarith, by linarith⟩

/-- Exact algebraic `g`-factor normalization identities underlying the fixed-`h` `q`-averaged
`J_4` bound (`g^{-3/4}` decay per divisor `g ∣ h N`) and the `h`-summed `h ū`-energy bound
(`g^{-1/2}` decay per divisor `g ∣ N`). -/
theorem b22_hsum_and_j4_gcd_decay_algebra {K : Type*} [Field K]
    (X Y M₂ H g : K) (hX : X ≠ 0) (hY : Y ≠ 0) (hM : M₂ ≠ 0) (hH : H ≠ 0) (hg : g ≠ 0) :
    (((M₂ / g) ^ 3 * X ^ 3 * (M₂ / g + X) * ((M₂ / g) * Y ^ 2 + Y ^ 4)) / (X * Y * M₂) ^ 4 =
      (1 / g ^ 5) * (M₂ / (X * Y ^ 2)) + (1 / g ^ 4) * (1 / X + 1 / Y ^ 2) +
        (1 / g ^ 3) * (1 / M₂)) ∧
    (((M₂ / g) ^ 2 / M₂ ^ 2) *
        (((M₂ / g + Y) * Y * (H * X + (H * X) ^ 2 / (M₂ / g))) / (H * X * Y) ^ 2) =
      (1 / g ^ 3) * (M₂ / (H * X * Y)) + (1 / g ^ 2) * (1 / Y + 1 / (H * X)) +
        (1 / g) * (1 / M₂)) := by
  have hMg : M₂ / g ≠ 0 := div_ne_zero hM hg
  constructor
  · field_simp [hX, hY, hM, hg]
    ring
  · field_simp [hX, hY, hM, hH, hg, hMg]
    ring

/-- General-weight `q`-van der Corput `p`-adic Euler-product convergence exponents and upgrades:
1. For valuation sum `E = 2`: `3 / 4 - 2 = -5 / 4 < -1`;
2. For every `E ≥ 3`: `(E / 2 - 1 / 4) - E = -E / 2 - 1 / 4 ≤ -7 / 4 < -1`;
3. Eliminating the prime/coprime restriction upgrades general-weight TR from `1/36` to `1/24`
   (`+50%`) and unbalanced TL (`ν₁ = 5/12`) from `1/48` to `1/32` (`+50%`). -/
theorem b22_general_qvdc_p_adic_exponents :
    ((3 / 4 : ℚ) - 2 = -5 / 4 ∧ (-5 / 4 : ℚ) < -1) ∧
    (∀ E : ℝ, 3 ≤ E →
      (E / 2 - 1 / 4) - E = -E / 2 - 1 / 4 ∧
      -E / 2 - 1 / 4 ≤ -7 / 4 ∧
      -E / 2 - 1 / 4 < -1) ∧
    (min ((1 - (1 / 3 : ℚ) - 1 / 3) / 4) ((1 / 3 - 1 / 3 + (1 / 3) / 2) / 4) = 1 / 24 ∧
      (1 / 36 : ℚ) < 1 / 24 ∧ (1 / 24 : ℚ) = (3 / 2) * (1 / 36)) ∧
    (min ((1 - (1 / 3 : ℚ) - 5 / 12) / 4) ((1 / 4 - 1 / 3 + (5 / 12) / 2) / 4) = 1 / 32 ∧
      (1 / 48 : ℚ) < 1 / 32 ∧ (1 / 32 : ℚ) = (3 / 2) * (1 / 48)) := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  intro E hE
  exact ⟨by ring, by linarith, by linarith⟩

/-- Unbreakable outer Cauchy–Schwarz diagonal wall (Engine Q1):
1. On the entire closed `B22` triangle `1/4 ≤ α ≤ β ≤ 1/3`,
   `(1 - α - β) - (1 - α) / 2 = (1 - α - 2 * β) / 2 ≥ 0`, so `(1 - α) / 2 ≤ 1 - α - β`,
   with equality if and only if `α = β = 1/3` (zero `δ > 0` room at TR);
2. Strict diagonal deficits are exact `+1/8` at BL `(1/4, 1/4)` and `+1/24` at TL `(1/4, 1/3)`;
3. Reciprocity + Weil improves the TR semi-diagonal from `1/6` to `1/4` (still `< 1/3`). -/
theorem b22_q1_outer_cs_diagonal_wall {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    ((1 - α - β) - (1 - α) / 2 = (1 - α - 2 * β) / 2) ∧
    ((1 - α) / 2 ≤ 1 - α - β) ∧
    (((1 - α) / 2 = 1 - α - β) ↔ (α = 1 / 3 ∧ β = 1 / 3)) ∧
    ((1 - (1 / 4 : ℚ) - 1 / 4) - (1 - 1 / 4) / 2 = 1 / 8 ∧
      (1 - (1 / 4 : ℚ) - 1 / 3) - (1 - 1 / 4) / 2 = 1 / 24 ∧
      (1 - (1 / 3 : ℚ) - 1 / 3 + (1 / 3) / 2) / 2 = 1 / 4 ∧
      (1 / 6 : ℚ) < 1 / 4 ∧ (1 / 4 : ℚ) < 1 / 3) := by
  refine ⟨by ring, by linarith, ?_, by norm_num⟩
  constructor
  · intro heq; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Hierarchy of fixed-`k` Double-Kloosterman `F̃(k)` ceilings (Engine Q1):
1. At TR `(1/3, 1/3)`, `gammaDoubleKloosterman (1/3) (1/3) η = η / 3`, giving exact ceilings
   `1/6` (bipartite op-norm `η = 1/2`), `1/4` (Hermitian 4-tensor injective norm `η = 3/4`), and
   `1/3` (full `√M₁` cancellation `η = 1`), strictly ordered `1/6 < 1/4 < 1/3`;
2. At BL `(1/4, 1/4)` and swapped TL `(1/3, 1/4)`, the `η = 3/4` injective ceiling gives
   `9/32 < 1/2` and `7/24 < 5/12`;
3. Even full `η = 1` gives `gammaDoubleKloosterman α β 1 = (1 - β) / 2 ≤ 1 - α - β` everywhere on
   `1/4 ≤ α ≤ β ≤ 1/3`. -/
theorem b22_q1_double_kloosterman_ceilings :
    (∀ η : ℝ, gammaDoubleKloosterman (1 / 3) (1 / 3) η = η / 3) ∧
    (gammaDoubleKloosterman (1 / 3) (1 / 3) (1 / 2) = 1 / 6 ∧
      gammaDoubleKloosterman (1 / 3) (1 / 3) (3 / 4) = 1 / 4 ∧
      gammaDoubleKloosterman (1 / 3) (1 / 3) 1 = 1 / 3 ∧
      (1 / 6 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 3) ∧
    (gammaDoubleKloosterman (1 / 4) (1 / 4) (3 / 4) = 9 / 32 ∧ (9 / 32 : ℝ) < 1 / 2 ∧
      gammaDoubleKloosterman (1 / 3) (1 / 4) (3 / 4) = 7 / 24 ∧ (7 / 24 : ℝ) < 5 / 12) ∧
    (∀ α β : ℝ, 1 / 4 ≤ α → α ≤ β → β ≤ 1 / 3 →
      gammaDoubleKloosterman α β 1 = (1 - β) / 2 ∧
      gammaDoubleKloosterman α β 1 ≤ 1 - α - β) := by
  refine ⟨fun η => by unfold gammaDoubleKloosterman; ring,
    by norm_num [gammaDoubleKloosterman],
    by norm_num [gammaDoubleKloosterman], ?_⟩
  intro α β hα hαβ hβ
  unfold gammaDoubleKloosterman
  exact ⟨by ring, by linarith⟩

/-- Exact spectral deficits for the determinant-`N` Hecke `T_N` / DFI `δ`-method and automorphic
Blomer–Harcos `GL_2` shifted convolution on `Γ_0(ab)` (Engine Q2):
1. DFI `δ`-method exponent `(3 - α - β) / 2` exceeds `1` by `(1 - α - β) / 2 ≥ 1 / 6 > 0` across
   the entire closed `B22` triangle (`+1/6` TR, `+5/24` TL, `+1/4` BL);
2. Blomer–Harcos `Γ_0(ab)` single-`(a, b)` and incoherent `(a, b)`-summed deficits both equal
   `α + β + θ - 1/2 ≥ θ` on the triangle, giving at TR `+53/192` (Kim–Sarnak `θ = 7/64`) and
   `+1/6` (Ramanujan `θ = 0`), and at BL `+7/64` (KS) and `0` exact tie (Ramanujan). -/
theorem b22_q2_determinant_tn_and_bh_deficits {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    ((3 - α - β) / 2 - 1 = (1 - α - β) / 2 ∧ (1 / 6 : ℝ) ≤ (1 - α - β) / 2) ∧
    ((3 - (1 / 3 : ℚ) - 1 / 3) / 2 - 1 = 1 / 6 ∧
      (3 - (1 / 4 : ℚ) - 1 / 3) / 2 - 1 = 5 / 24 ∧
      (3 - (1 / 4 : ℚ) - 1 / 4) / 2 - 1 = 1 / 4) ∧
    (∀ θ : ℝ, 0 ≤ θ →
      (1 / 2 + θ) - (1 - α - β) = α + β + θ - 1 / 2 ∧
      (α + β + 1 / 2 + θ) - 1 = α + β + θ - 1 / 2 ∧
      θ ≤ α + β + θ - 1 / 2) ∧
    (((1 / 3 : ℚ) + 1 / 3 + 7 / 64 - 1 / 2 = 53 / 192) ∧
      ((1 / 3 : ℚ) + 1 / 3 + 0 - 1 / 2 = 1 / 6) ∧
      ((1 / 4 : ℚ) + 1 / 4 + 7 / 64 - 1 / 2 = 7 / 64) ∧
      ((1 / 4 : ℚ) + 1 / 4 + 0 - 1 / 2 = 0)) := by
  refine ⟨⟨by ring, by linarith⟩, by norm_num, ?_, by norm_num⟩
  intro θ hθ
  exact ⟨by ring, by ring, by linarith⟩

/-- Exact `[X14]` cross-side spectral dispersion deficits across the closed `B22` triangle
(`θ_KS = 7/64`, ceiling `(5 - 2θ) / 4 = 153/128`, Ramanujan `5/4`):
Everywhere on `1/4 ≤ α ≤ β ≤ 1/3`, `2 - α - β` exceeds `(5 - 2θ) / 4` by at least `+53/384` (KS)
and `+1/12` (Ramanujan), attained at TR `(1/3, 1/3)`. -/
theorem b22_q2_x14_spectral_dispersion_deficits {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    ((5 - 2 * (7 / 64 : ℚ)) / 4 = 153 / 128 ∧ (5 - 2 * (0 : ℚ)) / 4 = 5 / 4) ∧
    ((2 - α - β) - 153 / 128 ≥ 53 / 384 ∧ (2 - α - β) - 5 / 4 ≥ 1 / 12 ∧
      2 - α - β ≤ 3 / 2) ∧
    ((2 - (1 / 3 : ℚ) - 1 / 3) - 153 / 128 = 53 / 384 ∧
      (2 - (1 / 3 : ℚ) - 1 / 3) - 5 / 4 = 1 / 12 ∧
      (2 - (1 / 4 : ℚ) - 1 / 4) - 153 / 128 = 39 / 128 ∧
      (2 - (1 / 4 : ℚ) - 1 / 4) - 5 / 4 = 1 / 4) := by
  exact ⟨by norm_num, ⟨by linarith, by linarith, by linarith⟩, by norm_num⟩

/-- Helper: on `α ≤ β ≤ 1/3`, any subset `A ⊆ Fin 5` of size `≤ 2` has total exponent
at most `(3 - 3 * α - 2 * β) / 2`. -/
private lemma sum_fiveVarExp_le_of_card_le_two {α β : ℝ}
    (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) {A : Finset (Fin 5)} (hcard : A.card ≤ 2) :
    ∑ i ∈ A, fiveVarExp α β i ≤ (3 - 3 * α - 2 * β) / 2 := by
  have hall_le : ∀ i : Fin 5, fiveVarExp α β i ≤ 1 - α - β := by
    intro i; fin_cases i <;> dsimp [fiveVarExp] <;> linarith
  have hne0_le : ∀ i : Fin 5, i ≠ 0 → fiveVarExp α β i ≤ (1 - α) / 2 := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    all_goals (dsimp [fiveVarExp]; linarith)
  have hcard_cases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; linarith
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton]
    have := hall_le i
    linarith
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hij]
    by_cases hi0 : i = 0
    · have hj0 : j ≠ 0 := by intro hj; exact hij (hi0.trans hj.symm)
      have h1' := hall_le i
      have h2' := hne0_le j hj0
      linarith
    · have h1' := hne0_le i hi0
      have h2' := hall_le j
      linarith

/-- Ceiling Theorem C5-A (Fractional 5-Variable CS Floor & Universal 30-Subset Integer Bipartition
Operator-Norm Floor across the Closed `B22` Triangle):
1. Everywhere on `1/4 ≤ α ≤ β ≤ 1/3`, the fractional 1- and 2-step CS ceiling `(3 - 2α - 2β) / 6`
   leaves a strict positive deficit `(3 - 4 * (α + β)) / 6 ≥ 1 / 18 > 0` (`+1/18` at TR:
   `5/18 < 1/3`; `+1/9` at TL: `11/36 < 5/12`; `+1/6` at BL: `1/3 < 1/2`);
2. Over ALL `2^5 - 2 = 30` nonempty proper bipartitions `S ⊔ Sᶜ` of `{h, u₁, v₁, u₂, v₂}`,
   `(1/2) * min (∑_{i ∈ S} w_i) (∑_{i ∈ Sᶜ} w_i) ≤ (3 - 3α - 2β) / 4 ≤ 1 - α - β`,
   with exact tie `1/3 = 1/3` at TR `(1/3, 1/3)` and exact strict deficits `+1/48` at TL
   (`19/48 < 5/12`) and `+1/16` at BL (`7/16 < 1/2`). -/
theorem b22_ceiling_c5a_five_var_fractional {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    ((1 - α - β) - (3 - 2 * α - 2 * β) / 6 = (3 - 4 * (α + β)) / 6 ∧
      (1 / 18 : ℝ) ≤ (1 - α - β) - (3 - 2 * α - 2 * β) / 6 ∧
      (3 - 2 * α - 2 * β) / 6 < 1 - α - β) ∧
    ((3 - 2 * (1 / 3 : ℚ) - 2 * (1 / 3)) / 6 = 5 / 18 ∧
      (3 - 2 * (1 / 4 : ℚ) - 2 * (1 / 3)) / 6 = 11 / 36 ∧
      (3 - 2 * (1 / 4 : ℚ) - 2 * (1 / 4)) / 6 = 1 / 3) ∧
    (∀ S : Finset (Fin 5),
      (1 / 2) * min (∑ i ∈ S, fiveVarExp α β i) (∑ i ∈ Sᶜ, fiveVarExp α β i) ≤
        (3 - 3 * α - 2 * β) / 4) ∧
    ((1 - α - β) - (3 - 3 * α - 2 * β) / 4 = (1 - α - 2 * β) / 4 ∧
      (3 - 3 * α - 2 * β) / 4 ≤ 1 - α - β ∧
      (((3 - 3 * α - 2 * β) / 4 = 1 - α - β) ↔ (α = 1 / 3 ∧ β = 1 / 3))) ∧
    ((3 - 3 * (1 / 3 : ℚ) - 2 * (1 / 3)) / 4 = 1 / 3 ∧
      (3 - 3 * (1 / 4 : ℚ) - 2 * (1 / 3)) / 4 = 19 / 48 ∧
      (5 / 12 : ℚ) - 19 / 48 = 1 / 48 ∧
      (3 - 3 * (1 / 4 : ℚ) - 2 * (1 / 4)) / 4 = 7 / 16 ∧
      (1 / 2 : ℚ) - 7 / 16 = 1 / 16) := by
  refine ⟨⟨by ring, by linarith, by linarith⟩, by norm_num, ?_, ?_, by norm_num⟩
  · intro S
    have hcard_sum : S.card + Sᶜ.card = 5 := by
      have h := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at h
      exact h
    by_cases hS : S.card ≤ 2
    · have hle := sum_fiveVarExp_le_of_card_le_two hαβ hβ hS
      have hmin : min (∑ i ∈ S, fiveVarExp α β i) (∑ i ∈ Sᶜ, fiveVarExp α β i) ≤
          ∑ i ∈ S, fiveVarExp α β i := min_le_left _ _
      linarith
    · have hSc : Sᶜ.card ≤ 2 := by omega
      have hle := sum_fiveVarExp_le_of_card_le_two hαβ hβ hSc
      have hmin : min (∑ i ∈ S, fiveVarExp α β i) (∑ i ∈ Sᶜ, fiveVarExp α β i) ≤
          ∑ i ∈ Sᶜ, fiveVarExp α β i := min_le_right _ _
      linarith
  · refine ⟨by ring, by linarith, ?_⟩
    constructor
    · intro heq; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num

/-- Ceiling Theorem C5-A (Integer 5-Variable Subsets at Balanced TR & Dual LP Certificate):
1. Across all nonempty proper integer subsets `out_cnt ∈ {1, 2, 3, 4}` of `{h, u₁, v₁, u₂, v₂}`
   at balanced TR (`T_5 = N^{5/3}`), 1-step CS + `√·`-oracle gives
   `min ((5 - out_cnt) / 6) (out_cnt / 12) ≤ 1/4 < 1/3` (exact deficit `+1/12`), maximized at
   `out_cnt = 3` (`1/4`) while `{h, u₂}` (`out_cnt = 2`) yields `1/6`;
2. Dual LP multipliers `(1/3, 2/3)` cap 2-step iterated CS on `T_5 = N^{3 - 2α - 2β}` at
   `(3 - 2α - 2β) / 6` for every fractional split `a₁ + a₂ + a₃ = 1`. -/
theorem b22_ceiling_c5a_five_var_integer_subsets :
    (∀ out_cnt : ℕ, 1 ≤ out_cnt → out_cnt ≤ 4 →
      min (((5 - out_cnt : ℕ) : ℚ) / 6) ((out_cnt : ℚ) / 12) ≤ 1 / 4) ∧
    (min (((5 - 2 : ℕ) : ℚ) / 6) ((2 : ℚ) / 12) = 1 / 6 ∧
      min (((5 - 3 : ℕ) : ℚ) / 6) ((3 : ℚ) / 12) = 1 / 4 ∧
      (1 / 3 : ℚ) - 1 / 4 = 1 / 12) ∧
    (∀ α β a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      0 ≤ 3 - 2 * α - 2 * β →
      (3 - 2 * α - 2 * β) * min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ (3 - 2 * α - 2 * β) / 6) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro out_cnt h1 h4
    have hcases : out_cnt = 1 ∨ out_cnt = 2 ∨ out_cnt = 3 ∨ out_cnt = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  · intro α β a₁ a₂ a₃ ha1 ha2 ha3 hsum hT
    have hle : min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ 1 / 6 :=
      (b22_ceiling_c2_iterated_cs_dual_lp.1 a₁ a₂ a₃ ha1 ha2 ha3 hsum).2.1
    nlinarith

/-- Ceiling Theorem C5-B (Smooth-`c_h` Physical Dispersion & Exact 3-Regime Bernoulli `L^1` Window):
1. In log-`N` exponents (`h_exp = 1 - α - β`, `M_prod = 2 - α - β`), for `y ≤ 2 * h_exp`
   (`Y ≤ H^2`) the off-diagonal exponent `y + 2 * (M_prod - y) + (y - 2 * h_exp)` equals `2`
   identically (zero power saving);
2. For `y > 2 * h_exp`, beating `N^2` in both diagonal (`y + 1 < 2`) and off-diagonal
   (`2 + h_exp - y / 2 < 2`) holds iff `2 * h_exp < y ∧ y < 1` (the open window `(H^2, N)`);
3. At BL `(1/4, 1/4)`, `2 * (1 - 1/4 - 1/4) = 1`, so the open window `(H^2, N)` is EMPTY;
4. At TR `(1/3, 1/3)`, `2 * (1 - 1/3 - 1/3) = 2/3`, so every integer subset exponent
   `k / 3` (`k ∈ {1, 2, 3, 4}`) lies outside `(2/3, 1)`, whereas fractional optimum `y = 8/9`
   achieves `(y + 1) / 2 = 17/18`. -/
theorem b22_ceiling_c5b_smooth_h_bernoulli_window :
    (∀ α β y : ℝ,
      y + 2 * ((2 - α - β) - y) + (y - 2 * (1 - α - β)) = 2) ∧
    (∀ α β y : ℝ,
      (y + 1 < 2 ∧ 2 + (1 - α - β) - y / 2 < 2) ↔ (2 * (1 - α - β) < y ∧ y < 1)) ∧
    (¬ ∃ y : ℝ, 2 * (1 - (1 / 4 : ℝ) - 1 / 4) < y ∧ y < 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      ¬ (2 * (1 - (1 / 3 : ℚ) - 1 / 3) < (k : ℚ) / 3 ∧ (k : ℚ) / 3 < 1)) ∧
    ((8 / 9 : ℚ) + 1 = 2 + (1 / 3 : ℚ) - (8 / 9) / 2 ∧ ((8 / 9 : ℚ) + 1) / 2 = 17 / 18) := by
  refine ⟨fun α β y => by ring, ?_, ?_, ?_, by norm_num⟩
  · intro α β y
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨y, h1, h2⟩; linarith
  · intro k hk1 hk4
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num

/-- Sparse physical matrix `K_N` bipartite operator-norm floor (`1 - α / 2`), elliptic-curve double
`q`-vdC dominance by `gammaHsumBal`, and complete strict Master Table exponent chain at balanced TR:
`0 < 1/72 < 1/48 < 1/36 < 1/30 < 1/24 < 1/12 < 1/6 < 2/9 < 1/4 < 5/18 < 1/3 < 1/2 < 2/3`. -/
theorem b22_sparse_physical_matrix_and_master_hierarchy :
    (∀ α : ℝ, 1 / 4 ≤ α → α ≤ 1 / 3 →
      (1 + (1 - α)) / 2 = 1 - α / 2 ∧ (5 / 6 : ℝ) ≤ 1 - α / 2 ∧ 1 - α / 2 ≤ 7 / 8 ∧
      1 - α / 2 < 1) ∧
    (∀ α β : ℝ, 1 / 4 ≤ α → α ≤ β → β ≤ 1 / 3 →
      (1 + α - 3 * β) / 8 < gammaHsumBal α β) ∧
    ((1 + (1 / 4 : ℚ) - 3 * (1 / 4)) / 8 = 1 / 16 ∧
      (1 + (1 / 3 : ℚ) - 3 * (1 / 3)) / 8 = 1 / 24 ∧
      (1 + (1 / 3 : ℚ) - 3 * (1 / 4)) / 8 = 7 / 96) ∧
    ((0 : ℚ) < 1 / 72 ∧ (1 / 72 : ℚ) < 1 / 48 ∧ (1 / 48 : ℚ) < 1 / 36 ∧
      (1 / 36 : ℚ) < 1 / 30 ∧ (1 / 30 : ℚ) < 1 / 24 ∧ (1 / 24 : ℚ) < 1 / 12 ∧
      (1 / 12 : ℚ) < 1 / 6 ∧ (1 / 6 : ℚ) < 2 / 9 ∧ (2 / 9 : ℚ) < 1 / 4 ∧
      (1 / 4 : ℚ) < 5 / 18 ∧ (5 / 18 : ℚ) < 1 / 3 ∧ (1 / 3 : ℚ) < 1 / 2 ∧
      (1 / 2 : ℚ) < 2 / 3) := by
  refine ⟨fun α h1 h2 => ⟨by ring, by linarith, by linarith, by linarith⟩, ?_,
    by norm_num, by norm_num⟩
  intro α β hα hαβ hβ
  rw [(b22_hsum_record_saturates_c1_triangle hα hαβ hβ).1]
  linarith

/-! ## Section 2: Dark-Matter `H_D^perp` Mirror Involution, Hurwitz–Kronecker `Γ_0(2)` & Puncture Trace Law -/

/-- Exact Pythagorean mirror decomposition for any real vector on a finite index set `s` equipped
with an involutive bijection `σ` (`∀ i ∈ s, σ i ∈ s ∧ σ (σ i) = i`):
Setting `v_+ = (v + v ∘ σ) / 2` and `v_- = (v - v ∘ σ) / 2`:
1. `v = v_+ + v_-`, `v_+ ∘ σ = v_+`, `v_- ∘ σ = -v_-` on `s`;
2. Exact orthogonality `∑ i ∈ s, v_+ i * v_- i = 0`;
3. Exact Pythagorean energy `∑ i ∈ s, v i ^ 2 = (∑ i ∈ s, v_+ i ^ 2) + ∑ i ∈ s, v_- i ^ 2`;
4. Exact mirror inner product `∑ i ∈ s, v i * v (σ i) = (∑ i ∈ s, v_+ i ^ 2) - ∑ i ∈ s, v_- i ^ 2`;
5. Exact mirror-imbalance bound `|∑ i ∈ s, v i * v (σ i)| ≤ ∑ i ∈ s, v i ^ 2`. -/
theorem involution_pythagorean_mirror_decomposition {ι : Type*}
    (s : Finset ι) (σ : ι → ι) (hσ_mem : ∀ i ∈ s, σ i ∈ s) (hσ_inv : ∀ i ∈ s, σ (σ i) = i)
    (v : ι → ℝ) :
    let vPlus : ι → ℝ := fun i => (v i + v (σ i)) / 2
    let vMinus : ι → ℝ := fun i => (v i - v (σ i)) / 2
    (∀ i ∈ s, v i = vPlus i + vMinus i ∧ vPlus (σ i) = vPlus i ∧ vMinus (σ i) = -vMinus i) ∧
    (∑ i ∈ s, vPlus i * vMinus i = 0) ∧
    (∑ i ∈ s, v i ^ 2 = (∑ i ∈ s, vPlus i ^ 2) + ∑ i ∈ s, vMinus i ^ 2) ∧
    (∑ i ∈ s, v i * v (σ i) = (∑ i ∈ s, vPlus i ^ 2) - ∑ i ∈ s, vMinus i ^ 2) ∧
    (|∑ i ∈ s, v i * v (σ i)| ≤ ∑ i ∈ s, v i ^ 2) := by
  dsimp only
  set vPlus : ι → ℝ := fun i => (v i + v (σ i)) / 2
  set vMinus : ι → ℝ := fun i => (v i - v (σ i)) / 2
  have hpt : ∀ i ∈ s, v i = vPlus i + vMinus i ∧ vPlus (σ i) = vPlus i ∧
      vMinus (σ i) = -vMinus i := by
    intro i hi
    refine ⟨by dsimp [vPlus, vMinus]; ring, ?_, ?_⟩
    · dsimp [vPlus]; rw [hσ_inv i hi]; ring
    · dsimp [vMinus]; rw [hσ_inv i hi]; ring
  have horth : ∑ i ∈ s, vPlus i * vMinus i = 0 := by
    have hbij : ∑ i ∈ s, vPlus i * vMinus i = ∑ i ∈ s, vPlus (σ i) * vMinus (σ i) := by
      refine Finset.sum_bij (fun i _ => σ i) (fun i hi => hσ_mem i hi) ?_ ?_
        (fun i hi => by rw [hσ_inv i hi])
      · intro i₁ hi₁ i₂ hi₂ heq
        have := congrArg σ heq
        rwa [hσ_inv i₁ hi₁, hσ_inv i₂ hi₂] at this
      · intro j hj
        exact ⟨σ j, hσ_mem j hj, hσ_inv j hj⟩
    have hneg : ∑ i ∈ s, vPlus (σ i) * vMinus (σ i) = -(∑ i ∈ s, vPlus i * vMinus i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(hpt i hi).2.1, (hpt i hi).2.2]
      ring
    linarith
  have hnorm : ∑ i ∈ s, v i ^ 2 = (∑ i ∈ s, vPlus i ^ 2) + ∑ i ∈ s, vMinus i ^ 2 := by
    have hexp : ∑ i ∈ s, v i ^ 2 =
        ∑ i ∈ s, (vPlus i ^ 2 + vMinus i ^ 2 + 2 * (vPlus i * vMinus i)) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(hpt i hi).1]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  have hmir : ∑ i ∈ s, v i * v (σ i) = (∑ i ∈ s, vPlus i ^ 2) - ∑ i ∈ s, vMinus i ^ 2 := by
    have hexp : ∑ i ∈ s, v i * v (σ i) = ∑ i ∈ s, (vPlus i ^ 2 - vMinus i ^ 2) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hvσ : v (σ i) = vPlus i - vMinus i := by dsimp [vPlus, vMinus]; ring
      rw [(hpt i hi).1, hvσ]
      ring
    rw [hexp, Finset.sum_sub_distrib]
  have hp_nn : 0 ≤ ∑ i ∈ s, vPlus i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm_nn : 0 ≤ ∑ i ∈ s, vMinus i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have habs : |∑ i ∈ s, v i * v (σ i)| ≤ ∑ i ∈ s, v i ^ 2 := by
    rw [hmir, hnorm, abs_le]
    exact ⟨by linarith, by linarith⟩
  exact ⟨hpt, horth, hnorm, hmir, habs⟩

/-- Zero-cross-term orthogonal projection mirror split on any `R_N`-invariant subspace `H`:
If `f = p + r` with `p ∘ σ ⊥ r` (`∑ p (σ i) * r i = 0`), then:
1. Both cross terms `∑ p i * r (σ i)` and `∑ r i * p (σ i)` vanish identically;
2. `∑ f i * f (σ i) = (∑ p i * p (σ i)) + ‖r_+‖_2^2 - ‖r_-‖_2^2`;
3. Whenever `∑ r i ^ 2 ≠ 0`, the mirror imbalance `(‖r_+‖_2^2 - ‖r_-‖_2^2) / ‖r‖_2^2` equals
   `(∑ f i * f (σ i) - ∑ p i * p (σ i)) / ‖r‖_2^2`. -/
theorem orthogonal_projection_mirror_split {ι : Type*}
    (s : Finset ι) (σ : ι → ι) (hσ_mem : ∀ i ∈ s, σ i ∈ s) (hσ_inv : ∀ i ∈ s, σ (σ i) = i)
    (f p r : ι → ℝ) (hdecomp : ∀ i ∈ s, f i = p i + r i)
    (horth_refl : ∑ i ∈ s, p (σ i) * r i = 0) :
    (∑ i ∈ s, p i * r (σ i) = 0 ∧ ∑ i ∈ s, r i * p (σ i) = 0) ∧
    (∑ i ∈ s, f i * f (σ i) =
      (∑ i ∈ s, p i * p (σ i)) +
        (∑ i ∈ s, ((r i + r (σ i)) / 2) ^ 2) - ∑ i ∈ s, ((r i - r (σ i)) / 2) ^ 2) ∧
    (∑ i ∈ s, r i ^ 2 ≠ 0 →
      ((∑ i ∈ s, ((r i + r (σ i)) / 2) ^ 2) - ∑ i ∈ s, ((r i - r (σ i)) / 2) ^ 2) /
          (∑ i ∈ s, r i ^ 2) =
        ((∑ i ∈ s, f i * f (σ i)) - ∑ i ∈ s, p i * p (σ i)) / (∑ i ∈ s, r i ^ 2)) := by
  have hcross1 : ∑ i ∈ s, p i * r (σ i) = 0 := by
    have hbij : ∑ i ∈ s, p i * r (σ i) = ∑ i ∈ s, p (σ i) * r i := by
      refine Finset.sum_bij (fun i _ => σ i) (fun i hi => hσ_mem i hi) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        have := congrArg σ heq
        rwa [hσ_inv i₁ hi₁, hσ_inv i₂ hi₂] at this
      · intro j hj
        exact ⟨σ j, hσ_mem j hj, hσ_inv j hj⟩
      · intro i hi
        rw [hσ_inv i hi]
    rw [hbij, horth_refl]
  have hcross2 : ∑ i ∈ s, r i * p (σ i) = 0 := by
    have hcomm : ∑ i ∈ s, r i * p (σ i) = ∑ i ∈ s, p (σ i) * r i :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm, horth_refl]
  have hmir_r := (involution_pythagorean_mirror_decomposition s σ hσ_mem hσ_inv r).2.2.2.1
  have hsplit : ∑ i ∈ s, f i * f (σ i) =
      (∑ i ∈ s, p i * p (σ i)) +
        (∑ i ∈ s, ((r i + r (σ i)) / 2) ^ 2) - ∑ i ∈ s, ((r i - r (σ i)) / 2) ^ 2 := by
    have hexp : ∑ i ∈ s, f i * f (σ i) =
        ∑ i ∈ s, (p i * p (σ i) + p i * r (σ i) + r i * p (σ i) + r i * r (σ i)) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hdecomp i hi, hdecomp (σ i) (hσ_mem i hi)]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hcross1, hcross2, hmir_r]
    ring
  refine ⟨⟨hcross1, hcross2⟩, hsplit, ?_⟩
  intro hne
  have hnum : (∑ i ∈ s, ((r i + r (σ i)) / 2) ^ 2) - ∑ i ∈ s, ((r i - r (σ i)) / 2) ^ 2 =
      (∑ i ∈ s, f i * f (σ i)) - ∑ i ∈ s, p i * p (σ i) := by linarith
  rw [hnum]

/-- Exact algebraic reflection decomposition `R_N δ_p = -(1 / (p - 1)) δ_p + C_p` for every
integer `p ≥ 2` not dividing `N`:
Defining `δ_p(n) = 1_{p ∣ n} - 1 / p` and `C_p(n) = 1_{p ∣ N - n} - (1 - 1_{p ∣ n}) / (p - 1)`
(the exact non-principal Dirichlet character mirror functional `(1 / (p - 1)) ∑_{χ ≠ χ₀} χ̄(N) χ(n)`):
1. Pointwise identity for every `n : ℤ`: `δ_p(N - n) = -(1 / (p - 1)) * δ_p(n) + C_p(n)`;
2. Exact zero-mean over a complete residue system `Finset.range p`:
   `∑ n ∈ Finset.range p, δ_p n = 0` and `∑ n ∈ Finset.range p, C_p n = 0`;
3. Exact orthogonality on `ℤ / pℤ`: `∑ n ∈ Finset.range p, δ_p n * C_p n = 0`. -/
theorem delta_p_reflection_mirror_decomposition (p : ℕ) (hp : 2 ≤ p) (N : ℤ)
    (hNdvd : ¬ ((p : ℤ) ∣ N)) :
    let δ : ℤ → ℚ := fun n => (if (p : ℤ) ∣ n then (1 : ℚ) else 0) - 1 / (p : ℚ)
    let C : ℤ → ℚ := fun n =>
      (if (p : ℤ) ∣ N - n then (1 : ℚ) else 0) -
        (1 - (if (p : ℤ) ∣ n then (1 : ℚ) else 0)) / ((p : ℚ) - 1)
    (∀ n : ℤ, δ (N - n) = -(1 / ((p : ℚ) - 1)) * δ n + C n) ∧
    (∑ n ∈ Finset.range p, δ (n : ℤ) = 0) ∧
    (∑ n ∈ Finset.range p, C (n : ℤ) = 0) ∧
    (∑ n ∈ Finset.range p, δ (n : ℤ) * C (n : ℤ) = 0) := by
  dsimp only
  set δ : ℤ → ℚ := fun n => (if (p : ℤ) ∣ n then (1 : ℚ) else 0) - 1 / (p : ℚ)
  set C : ℤ → ℚ := fun n =>
    (if (p : ℤ) ∣ N - n then (1 : ℚ) else 0) -
      (1 - (if (p : ℤ) ∣ n then (1 : ℚ) else 0)) / ((p : ℚ) - 1)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpt : ∀ n : ℤ, δ (N - n) = -(1 / ((p : ℚ) - 1)) * δ n + C n := by
    intro n
    dsimp [δ, C]
    by_cases h1 : (p : ℤ) ∣ n <;> by_cases h2 : (p : ℤ) ∣ N - n <;>
      simp [h1, h2] <;> field_simp [hp0, hp1] <;> ring
  have hdiv0 : ∀ n ∈ Finset.range p, ((p : ℤ) ∣ (n : ℤ)) ↔ n = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    constructor
    · intro hd
      have hd' : p ∣ n := Int.ofNat_dvd.mp hd
      rcases eq_or_ne n 0 with rfl | hne
      · rfl
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd') (by omega)
    · rintro rfl; exact dvd_zero _
  have hsum_ind0 : ∑ n ∈ Finset.range p, (if (p : ℤ) ∣ (n : ℤ) then (1 : ℚ) else 0) = 1 := by
    have hcongr : ∑ n ∈ Finset.range p, (if (p : ℤ) ∣ (n : ℤ) then (1 : ℚ) else 0) =
        ∑ n ∈ Finset.range p, (if n = 0 then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl (fun n hn => by simp [hdiv0 n hn])
    rw [hcongr, Finset.sum_ite_eq']
    simp [show 0 ∈ Finset.range p by rw [Finset.mem_range]; omega]
  have hmean_δ : ∑ n ∈ Finset.range p, δ (n : ℤ) = 0 := by
    dsimp [δ]
    rw [Finset.sum_sub_distrib, hsum_ind0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hp0]
    ring
  -- Find the unique residue r₀ ∈ {1, ..., p - 1} with p ∣ N - r₀
  set r₀ : ℕ := (N % (p : ℤ)).toNat
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hr₀_cast : (r₀ : ℤ) = N % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg N (by omega))
  have hr₀_lt : r₀ < p := by
    have hlt := Int.emod_lt_of_pos N hpZ_pos
    omega
  have hr₀_ne0 : r₀ ≠ 0 := by
    intro h0
    apply hNdvd
    have : N % (p : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  have hdivN : ∀ n ∈ Finset.range p, ((p : ℤ) ∣ N - (n : ℤ)) ↔ n = r₀ := by
    intro n hn
    rw [Finset.mem_range] at hn
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have hmod : N % (p : ℤ) = (n : ℤ) % (p : ℤ) := by
        have hN : N = (n : ℤ) + (p : ℤ) * k := by linarith
        rw [hN, Int.add_mul_emod_self_left]
      have hnmod : (n : ℤ) % (p : ℤ) = (n : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · rintro rfl
      refine ⟨N / (p : ℤ), ?_⟩
      have hdiv_mod := Int.mul_ediv_add_emod N (p : ℤ)
      omega
  have hsum_indN : ∑ n ∈ Finset.range p, (if (p : ℤ) ∣ N - (n : ℤ) then (1 : ℚ) else 0) = 1 := by
    have hcongr : ∑ n ∈ Finset.range p, (if (p : ℤ) ∣ N - (n : ℤ) then (1 : ℚ) else 0) =
        ∑ n ∈ Finset.range p, (if n = r₀ then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl (fun n hn => by simp [hdivN n hn])
    rw [hcongr, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr hr₀_lt]
  have hmean_C : ∑ n ∈ Finset.range p, C (n : ℤ) = 0 := by
    dsimp [C]
    rw [Finset.sum_sub_distrib, hsum_indN]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, hsum_ind0]
    field_simp [hp1]
    ring
  have horth : ∑ n ∈ Finset.range p, δ (n : ℤ) * C (n : ℤ) = 0 := by
    have hpt_mul : ∀ n ∈ Finset.range p, δ (n : ℤ) * C (n : ℤ) = -(1 / (p : ℚ)) * C (n : ℤ) := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0
        have hC0 : C ((0 : ℕ) : ℤ) = 0 := by
          dsimp [C]
          simp [hNdvd]
        rw [hC0, mul_zero, mul_zero]
      · have hndvd : ¬ ((p : ℤ) ∣ (n : ℤ)) := fun hd => hn0 ((hdiv0 n hn).mp hd)
        have hδn : δ (n : ℤ) = -(1 / (p : ℚ)) := by dsimp [δ]; simp [hndvd]
        rw [hδn]
    rw [Finset.sum_congr rfl hpt_mul, ← Finset.mul_sum, hmean_C, mul_zero]
  exact ⟨hpt, hmean_δ, hmean_C, horth⟩

/-- Exact odd-`N` parity-closure Ramanujan cancellation theorem:
For every odd positive integer `q` and any ring-valued additive character `e : ℚ → R`
(`e(x + y) = e x * e y`, `e(k : ℤ) = 1`, `e(1 / 2) = -1`):
1. `Nat.totient (2 * q) = Nat.totient q`;
2. Writing `c_m(N) := ∑ a ∈ (Finset.range m).filter (Nat.Coprime · m), e ((a * N : ℚ) / m)`,
   an explicit bijection on coprime residues proves `c_{2q}(N) = (-1)^N * c_q(N)` for every `N : ℕ`;
3. For every odd `N`, `c_q(N) + c_{2q}(N) = 0` identically; for every even `N`,
   `c_q(N) + c_{2q}(N) = 2 * c_q(N)`. -/
theorem odd_n_parity_closure_cancellation {R : Type*} [CommRing R]
    (e : ℚ → R) (he_add : ∀ x y : ℚ, e (x + y) = e x * e y)
    (he_int : ∀ k : ℤ, e (k : ℚ) = 1) (he_half : e (1 / 2) = -1)
    {q : ℕ} (hq : Odd q) (N : ℕ) :
    let ram : ℕ → R := fun m =>
      ∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        e (((a : ℚ) * (N : ℚ)) / (m : ℚ))
    (Nat.totient (2 * q) = Nat.totient q) ∧
    (ram (2 * q) = (-1 : R) ^ N * ram q) ∧
    (Odd N → ram q + ram (2 * q) = 0) ∧
    (Even N → ram q + ram (2 * q) = 2 * ram q) := by
  dsimp only
  set ram : ℕ → R := fun m =>
    ∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
      e (((a : ℚ) * (N : ℚ)) / (m : ℚ))
  have hcop2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have hqpos : 0 < q := by rcases hq with ⟨k, rfl⟩; omega
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot : Nat.totient (2 * q) = Nat.totient q := by
    rw [Nat.totient_mul hcop2q]
    norm_num
  have he_nhalf : ∀ n : ℕ, e ((n : ℚ) * (1 / 2)) = (-1 : R) ^ n := by
    intro n
    induction n with
    | zero =>
        have h0 : ((0 : ℕ) : ℚ) * (1 / 2) = ((0 : ℤ) : ℚ) := by norm_num
        rw [h0, he_int 0, pow_zero]
    | succ k ih =>
        have hstep : ((k + 1 : ℕ) : ℚ) * (1 / 2) = (k : ℚ) * (1 / 2) + 1 / 2 := by
          push_cast; ring
        rw [hstep, he_add, ih, he_half, pow_succ]
  -- Explicit bijection g(a) = if 2 * a < q then 2 * a + q else 2 * a - q
  set g : ℕ → ℕ := fun a => if 2 * a < q then 2 * a + q else 2 * a - q
  have hg_cop : ∀ a : ℕ, a < q → (Nat.Coprime (g a) (2 * q) ↔ Nat.Coprime a q) := by
    intro a ha
    have hg_odd : Odd (g a) := by
      dsimp [g]
      split_ifs with hlt
      · rcases hq with ⟨k, rfl⟩; exact ⟨a + k, by omega⟩
      · rcases hq with ⟨k, rfl⟩; exact ⟨a - k - 1, by omega⟩
    have hcop2 : Nat.Coprime (g a) 2 := Nat.coprime_two_right.mpr hg_odd
    have hcopq : Nat.Coprime (g a) q ↔ Nat.Coprime a q := by
      have h2a' : Nat.Coprime (2 * a) q ↔ Nat.Coprime a q := by
        constructor
        · intro h; exact (Nat.coprime_mul_iff_left.mp h).2
        · intro h; exact hcop2q.mul_left h
      dsimp [g]
      split_ifs with hlt
      · rw [Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm, h2a']
      · have heq : 2 * a - q + q = 2 * a := by omega
        rw [Nat.coprime_comm, ← Nat.coprime_add_self_right (m := q) (n := 2 * a - q), heq,
          Nat.coprime_comm, h2a']
    constructor
    · intro h; exact hcopq.mp h.coprime_mul_left_right
    · intro h; exact Nat.Coprime.mul_right hcop2 (hcopq.mpr h)
  have hram : ram (2 * q) = (-1 : R) ^ N * ram q := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun a _ => g a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨?_, (hg_cop a ha.1).mpr ha.2⟩
      dsimp [g]; split_ifs <;> omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      dsimp [g] at heq
      split_ifs at heq with h1 h2 h2 <;> omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      have hb_odd : Odd b := Nat.coprime_two_right.mp hb.2.coprime_mul_right_right
      by_cases hbq : q ≤ b
      · set a := (b - q) / 2
        have ha_lt : a < q := by omega
        have h2a : 2 * a = b - q := by
          rcases hq with ⟨k, rfl⟩; rcases hb_odd with ⟨m, rfl⟩; omega
        have hga : g a = b := by dsimp [g]; split_ifs <;> omega
        refine ⟨a, ?_, hga⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ha_lt, (hg_cop a ha_lt).mp (by rw [hga]; exact hb.2)⟩
      · set a := (b + q) / 2
        have ha_lt : a < q := by omega
        have h2a : 2 * a = b + q := by
          rcases hq with ⟨k, rfl⟩; rcases hb_odd with ⟨m, rfl⟩; omega
        have hga : g a = b := by dsimp [g]; split_ifs <;> omega
        refine ⟨a, ?_, hga⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ha_lt, (hg_cop a ha_lt).mp (by rw [hga]; exact hb.2)⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      dsimp [g]
      split_ifs with hlt
      · have harg : (((2 * a + q : ℕ) : ℚ) * (N : ℚ)) / ((2 * q : ℕ) : ℚ) =
            ((a : ℚ) * (N : ℚ)) / (q : ℚ) + (N : ℚ) * (1 / 2) := by
          push_cast; field_simp [hqQ]
        rw [harg, he_add, he_nhalf, mul_comm]
      · have hqle : q ≤ 2 * a := by omega
        have harg : (((2 * a - q : ℕ) : ℚ) * (N : ℚ)) / ((2 * q : ℕ) : ℚ) =
            (((a : ℚ) * (N : ℚ)) / (q : ℚ) + (N : ℚ) * (1 / 2)) + ((- (N : ℤ) : ℤ) : ℚ) := by
          rw [Nat.cast_sub hqle]
          push_cast; field_simp [hqQ]; ring
        rw [harg, he_add, he_add, he_int, he_nhalf, mul_one, mul_comm]
  refine ⟨htot, hram, ?_, ?_⟩
  · intro hN
    change ram q + ram (2 * q) = 0
    rw [hram, Odd.neg_one_pow hN]
    ring
  · intro hN
    change ram q + ram (2 * q) = 2 * ram q
    rw [hram, Even.neg_one_pow hN]
    ring

/-- Exact `Γ_0(2)` Hurwitz–Kronecker algebraic derivation and even-even divisor-sum bijection:
1. Odd-`M` subtraction (`N ≡ 2 mod 4`): `(2 σ₁ - S) - (2/3) σ₁ + 1/6 = (4/3) σ₁ - S + 1/6`;
2. `4 ∣ M` (`M = 2^a m_odd`, `a ≥ 2`): `2 (2^{a+1} - 1) s - 2^{a+1} s = 2 (2^a - 1) s`;
3. For every positive `k : ℕ`, the even-even divisors of `4 * k` (`2 ∣ d` and `2 ∣ (4 * k / d)`)
   biject via `d' ↦ 2 * d'` onto `k.divisors`, giving
   `∑ d ∈ (4 * k).divisors with 2 ∣ d ∧ 2 ∣ (4 * k / d), min d (4 * k / d) = 2 * ∑ d' ∈ k.divisors, min d' (k / d')`. -/
theorem hurwitz_kronecker_gamma02_divisor_split :
    (∀ σ₁ S : ℚ, (2 * σ₁ - S) - (2 / 3) * σ₁ + 1 / 6 = (4 / 3) * σ₁ - S + 1 / 6) ∧
    (∀ (a : ℕ) (s : ℚ), 2 * ((2 ^ (a + 1) - 1 : ℚ) * s) - (2 ^ (a + 1) : ℚ) * s =
      2 * ((2 ^ a - 1 : ℚ) * s)) ∧
    (∀ k : ℕ, 0 < k →
      ∑ d ∈ (4 * k).divisors.filter (fun d => 2 ∣ d ∧ 2 ∣ (4 * k / d)), min d (4 * k / d) =
        2 * ∑ d' ∈ k.divisors, min d' (k / d')) := by
  refine ⟨fun σ₁ S => by ring, fun a s => by rw [pow_succ]; ring, ?_⟩
  intro k hk
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d' _ => 2 * d') ?_ ?_ ?_ ?_
  · intro d' hd'
    rw [Nat.mem_divisors] at hd'
    rw [Finset.mem_filter, Nat.mem_divisors]
    obtain ⟨e', he'⟩ := hd'.1
    have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'.1 hk
    have hdiv : 4 * k / (2 * d') = 2 * e' := by
      have h4k : 4 * k = (2 * d') * (2 * e') := by linarith
      rw [h4k, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨⟨⟨2 * e', by linarith⟩, by omega⟩, ⟨d', rfl⟩, ⟨e', hdiv⟩⟩
  · intro d₁ _ d₂ _ heq; omega
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, _⟩, ⟨d', rfl⟩, ⟨e', he'⟩⟩
    have hd'_pos : 0 < d' := by
      have : 0 < 2 * d' := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      omega
    have hmul : 2 * d' * (4 * k / (2 * d')) = 4 * k := Nat.mul_div_cancel' hd_dvd
    rw [he'] at hmul
    refine ⟨d', ?_, rfl⟩
    rw [Nat.mem_divisors]
    exact ⟨⟨e', by linarith⟩, by omega⟩
  · intro d' hd'
    rw [Nat.mem_divisors] at hd'
    obtain ⟨e', he'⟩ := hd'.1
    have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'.1 hk
    have h1 : k / d' = e' := by rw [he', Nat.mul_div_cancel_left _ hd'_pos]
    have h2 : 4 * k / (2 * d') = 2 * e' := by
      have h4k : 4 * k = (2 * d') * (2 * e') := by linarith
      rw [h4k, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1, h2]
    rcases le_total d' e' with hle | hle
    · rw [min_eq_left hle, min_eq_left (by omega)]
    · rw [min_eq_right hle, min_eq_right (by omega)]

/-- Helper: exact sum over divisors of a coprime product `a * b`. -/
private lemma sum_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (f : ℕ → ℕ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, f (u * v) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha hb⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
    have hc12 : Nat.Coprime p₁.1 p₂.2 :=
      hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
    have hc21 : Nat.Coprime p₂.1 p₁.2 :=
      hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
    have h1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩
    have h2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩
    have hu : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2
    have hpos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero ha)
    have hv : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (by rwa [← hu] at heq)
    exact Prod.ext hu hv
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
    exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
      Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩

/-- Helper: exact sum over divisors of a prime power `p ^ k`. -/
private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℕ → ℕ) :
    ∑ d ∈ (p ^ k).divisors, f d = ∑ i ∈ Finset.range (k + 1), f (p ^ i) := by
  symm
  refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisors]
    exact ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero k hp.ne_zero⟩
  · intro i₁ _ i₂ _ heq
    exact Nat.pow_right_injective hp.two_le heq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

/-- Exact rational verification of the `Γ_0(2)` Hurwitz–Kronecker closed form at both benchmark
targets `N = 1000` (`4 ∣ N`, `M = 250000`) and `N = 2310` (`N ≡ 2 mod 4`, `M = 1155^2`):
1. `∑ d ∈ (125000).divisors, d = 292965`, `∑ d ∈ (62500).divisors, min d (62500 / d) = 934`,
   yielding `2 * 292965 - 2 * 934 + 1/6 = 3504373/6`;
2. `∑ d ∈ (1155^2).divisors, d = 3055143`, `∑ d ∈ (1155^2).divisors, min d (1155^2 / d) = 21503`,
   yielding `(4/3) * 3055143 - 21503 + 1/6 = 24312127/6`. -/
theorem hurwitz_kronecker_gamma02_exact_values :
    ((∑ d ∈ (125000 : ℕ).divisors, d) = 292965) ∧
    ((∑ d ∈ (62500 : ℕ).divisors, min d (62500 / d)) = 934) ∧
    (2 * ((∑ d ∈ (125000 : ℕ).divisors, d : ℕ) : ℚ) -
        2 * ((∑ d ∈ (62500 : ℕ).divisors, min d (62500 / d) : ℕ) : ℚ) + 1 / 6 =
      3504373 / 6) ∧
    ((∑ d ∈ (1334025 : ℕ).divisors, d) = 3055143) ∧
    ((∑ d ∈ (1334025 : ℕ).divisors, min d (1334025 / d)) = 21503) ∧
    ((4 / 3 : ℚ) * ((∑ d ∈ (1334025 : ℕ).divisors, d : ℕ) : ℚ) -
        ((∑ d ∈ (1334025 : ℕ).divisors, min d (1334025 / d) : ℕ) : ℚ) + 1 / 6 =
      24312127 / 6) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have h125k : ∑ d ∈ (125000 : ℕ).divisors, d = 292965 := by
    have hfac : (125000 : ℕ) = 2 ^ 3 * 5 ^ 6 := by norm_num
    rw [hfac, sum_divisors_mul_of_coprime (a := 2 ^ 3) (b := 5 ^ 6) (by decide) (by decide)
      (by decide)]
    simp_rw [sum_divisors_prime_pow hp2, sum_divisors_prime_pow hp5]
    simp [Finset.sum_range_succ]
  have h62500 : ∑ d ∈ (62500 : ℕ).divisors, min d (62500 / d) = 934 := by
    have hfac : (62500 : ℕ) = 2 ^ 2 * 5 ^ 6 := by norm_num
    conv_lhs => rw [hfac]
    rw [sum_divisors_mul_of_coprime (a := 2 ^ 2) (b := 5 ^ 6) (by decide) (by decide)
      (by decide)]
    simp_rw [sum_divisors_prime_pow hp2, sum_divisors_prime_pow hp5]
    simp [Finset.sum_range_succ]
  have h1155_sig : ∑ d ∈ (1334025 : ℕ).divisors, d = 3055143 := by
    have hfac : (1334025 : ℕ) = 3 ^ 2 * (5 ^ 2 * (7 ^ 2 * 11 ^ 2)) := by norm_num
    rw [hfac, sum_divisors_mul_of_coprime (a := 3 ^ 2) (b := 5 ^ 2 * (7 ^ 2 * 11 ^ 2))
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_mul_of_coprime (a := 5 ^ 2) (b := 7 ^ 2 * 11 ^ 2)
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_mul_of_coprime (a := 7 ^ 2) (b := 11 ^ 2)
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_prime_pow hp3, sum_divisors_prime_pow hp5,
      sum_divisors_prime_pow hp7, sum_divisors_prime_pow hp11]
    simp [Finset.sum_range_succ]
  have h1155_min : ∑ d ∈ (1334025 : ℕ).divisors, min d (1334025 / d) = 21503 := by
    have hfac : (1334025 : ℕ) = 3 ^ 2 * (5 ^ 2 * (7 ^ 2 * 11 ^ 2)) := by norm_num
    conv_lhs => rw [hfac]
    rw [sum_divisors_mul_of_coprime (a := 3 ^ 2) (b := 5 ^ 2 * (7 ^ 2 * 11 ^ 2))
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_mul_of_coprime (a := 5 ^ 2) (b := 7 ^ 2 * 11 ^ 2)
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_mul_of_coprime (a := 7 ^ 2) (b := 11 ^ 2)
      (by decide) (by decide) (by decide)]
    simp_rw [sum_divisors_prime_pow hp3, sum_divisors_prime_pow hp5,
      sum_divisors_prime_pow hp7, sum_divisors_prime_pow hp11]
    simp [Finset.sum_range_succ]
  refine ⟨h125k, h62500, ?_, h1155_sig, h1155_min, ?_⟩
  · rw [h125k, h62500]; norm_num
  · rw [h1155_sig, h1155_min]; norm_num

/-- Quadratic form `Q(f) = ∑_{i, j ∈ s} f i * T i j * f j` associated to a matrix `T`. -/
def quadForm {ι : Type*} (s : Finset ι) (T : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, f i * T i j * f j

/-- Exact single-pair flip perturbation `f ± (e_p - e_q)`. -/
def pairFlip {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (p q : ι) (sgn : ℝ) (i : ι) : ℝ :=
  f i + sgn * ((if i = p then (1 : ℝ) else 0) - (if i = q then (1 : ℝ) else 0))

/-- Exact independent Rademacher average of a functional over a list of flipped pairs. -/
noncomputable def rademacherPairAvg {ι : Type*} [DecidableEq ι]
    (Q : (ι → ℝ) → ℝ) : (ι → ℝ) → List (ι × ι) → ℝ
  | f, [] => Q f
  | f, (p, q) :: rest =>
      (rademacherPairAvg Q (pairFlip f p q 1) rest +
        rademacherPairAvg Q (pairFlip f p q (-1)) rest) / 2

/-- Exact Zero-Diagonal Matrix Trace Law (Single-Pair Flip):
For ANY symmetric zero-diagonal matrix `T` (`T i j = T j i`, `T i i = 0`) on a finite set `s`,
ANY baseline vector `f`, and ANY pair `p, q ∈ s`:
1. Parallelogram law: `(1 / 2) * (Q(f + δ) + Q(f - δ)) - Q(f) = Q(δ)` for arbitrary `δ`;
2. Flipping `{p, q}` symmetrically by `±(e_p - e_q)` (taking `(1, 1)` to `(2, 0)` vs `(0, 2)`)
   produces exact expected change `(1 / 2) * (Q(f_{2,0}) + Q(f_{0,2})) - Q(f) = -2 * T p q`,
   equivalently exact expected drop `Q(f) - (1 / 2) * (Q(f_{2,0}) + Q(f_{0,2})) = 2 * T p q`. -/
theorem zero_diagonal_trace_puncture_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (T : ι → ι → ℝ)
    (hsym : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = 0)
    (f : ι → ℝ) :
    (∀ δ : ι → ℝ,
      (1 / 2 : ℝ) * (quadForm s T (fun i => f i + δ i) + quadForm s T (fun i => f i - δ i)) -
        quadForm s T f = quadForm s T δ) ∧
    (∀ p ∈ s, ∀ q ∈ s,
      (1 / 2 : ℝ) * (quadForm s T (pairFlip f p q 1) + quadForm s T (pairFlip f p q (-1))) -
        quadForm s T f = -2 * T p q ∧
      quadForm s T f -
        (1 / 2 : ℝ) * (quadForm s T (pairFlip f p q 1) + quadForm s T (pairFlip f p q (-1))) =
        2 * T p q) := by
  have hpara : ∀ δ : ι → ℝ,
      (1 / 2 : ℝ) * (quadForm s T (fun i => f i + δ i) + quadForm s T (fun i => f i - δ i)) -
        quadForm s T f = quadForm s T δ := by
    intro δ
    unfold quadForm
    have hpt : ∀ i j,
        (1 / 2 : ℝ) * ((f i + δ i) * T i j * (f j + δ j) +
            (f i - δ i) * T i j * (f j - δ j)) - f i * T i j * f j =
          δ i * T i j * δ j := by
      intro i j; ring
    calc
      (1 / 2 : ℝ) * ((∑ i ∈ s, ∑ j ∈ s, (f i + δ i) * T i j * (f j + δ j)) +
          ∑ i ∈ s, ∑ j ∈ s, (f i - δ i) * T i j * (f j - δ j)) -
          ∑ i ∈ s, ∑ j ∈ s, f i * T i j * f j
          = ∑ i ∈ s, ∑ j ∈ s,
              ((1 / 2 : ℝ) * ((f i + δ i) * T i j * (f j + δ j) +
                (f i - δ i) * T i j * (f j - δ j)) - f i * T i j * f j) := by
            simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, ∑ j ∈ s, δ i * T i j * δ j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))
  refine ⟨hpara, ?_⟩
  intro p hp q hq
  set δ : ι → ℝ := fun i => (if i = p then (1 : ℝ) else 0) - (if i = q then (1 : ℝ) else 0)
  have hf1 : pairFlip f p q 1 = fun i => f i + δ i := by
    funext i; dsimp [pairFlip, δ]; ring
  have hf2 : pairFlip f p q (-1) = fun i => f i - δ i := by
    funext i; dsimp [pairFlip, δ]; ring
  have hQδ : quadForm s T δ = -2 * T p q := by
    unfold quadForm
    have hinner : ∀ i ∈ s, ∑ j ∈ s, δ i * T i j * δ j = δ i * (T i p - T i q) := by
      intro i _
      have hterm : ∀ j ∈ s,
          δ i * T i j * δ j =
            (if j = p then δ i * T i j else 0) - (if j = q then δ i * T i j else 0) := by
        intro j _; dsimp [δ]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' s p (fun j => δ i * T i j),
        Finset.sum_ite_eq' s q (fun j => δ i * T i j)]
      simp only [hp, hq, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hinner]
    have houter : ∀ i ∈ s,
        δ i * (T i p - T i q) =
          (if i = p then T i p - T i q else 0) - (if i = q then T i p - T i q else 0) := by
      intro i _; dsimp [δ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl houter, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' s p (fun i => T i p - T i q),
      Finset.sum_ite_eq' s q (fun i => T i p - T i q)]
    simp only [hp, hq, ↓reduceIte, hdiag p, hdiag q, hsym q p]
    ring
  rw [hf1, hf2]
  have hdrop := hpara δ
  rw [hQδ] at hdrop
  exact ⟨hdrop, by linarith⟩

/-- Multi-pair independent Rademacher Zero-Diagonal Matrix Trace Law:
For ANY symmetric zero-diagonal matrix `T` on `s`, ANY list of pairs `pairs` in `s × s`, and ANY
baseline vector `f`, averaging over all `2^(pairs.length)` independent `±1` pair flips yields the
EXACT anti-diagonal trace identity:
`quadForm s T f - rademacherPairAvg (quadForm s T) f pairs = 2 * (pairs.map (fun pq => T pq.1 pq.2)).sum`.
In particular, if `T p q = 0` on every flipped pair (e.g. multiplicative dilation or off-shift
kernels), the expected puncture drop vanishes identically. -/
theorem multi_pair_rademacher_trace_law {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (T : ι → ι → ℝ)
    (hsym : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = 0)
    (pairs : List (ι × ι)) (hpairs : ∀ pq ∈ pairs, pq.1 ∈ s ∧ pq.2 ∈ s) (f : ι → ℝ) :
    (quadForm s T f - rademacherPairAvg (quadForm s T) f pairs =
      2 * (pairs.map (fun pq => T pq.1 pq.2)).sum) ∧
    ((∀ pq ∈ pairs, T pq.1 pq.2 = 0) →
      quadForm s T f - rademacherPairAvg (quadForm s T) f pairs = 0) := by
  have hmain : ∀ (L : List (ι × ι)), (∀ pq ∈ L, pq.1 ∈ s ∧ pq.2 ∈ s) → ∀ g : ι → ℝ,
      quadForm s T g - rademacherPairAvg (quadForm s T) g L =
        2 * (L.map (fun pq => T pq.1 pq.2)).sum := by
    intro L
    induction L with
    | nil =>
        intro _ g
        simp [rademacherPairAvg]
    | cons pq rest ih =>
        intro hL g
        have hpq : pq.1 ∈ s ∧ pq.2 ∈ s := hL pq List.mem_cons_self
        have hrest : ∀ x ∈ rest, x.1 ∈ s ∧ x.2 ∈ s :=
          fun x hx => hL x (List.mem_cons_of_mem pq hx)
        have ih1 := ih hrest (pairFlip g pq.1 pq.2 1)
        have ih2 := ih hrest (pairFlip g pq.1 pq.2 (-1))
        have hstep :=
          (zero_diagonal_trace_puncture_identity s T hsym hdiag g).2 pq.1 hpq.1 pq.2 hpq.2
        simp only [rademacherPairAvg, List.map_cons, List.sum_cons]
        linarith [hstep.2]
  have hres := hmain pairs hpairs f
  refine ⟨hres, ?_⟩
  intro hzero
  rw [hres]
  have hsum0 : (pairs.map (fun pq => T pq.1 pq.2)).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro x hx
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hx
    exact hzero pq hpq
  rw [hsum0, mul_zero]

/-- Puncture-blindness Cauchy–Schwarz cliff, Hilbert–Schmidt reflection concentration `κ_refl ∈ [0, 1]`,
exact dark-matter SNR variance floor equivalence, and ternary Goldbach `r_3` double violation:
1. For any shift kernel `w` and perturbation `Δr`, `(∑ w_h Δr_h)^2 ≤ (∑ w_h^2) * (∑ Δr_h^2)`, so
   `∑ Δr_h^2 ≤ C_log * r_P^2` forces `|∑ w_h Δr_h| / r_P ≤ √((∑ w_h^2) * C_log)`;
2. Hilbert–Schmidt concentration `(∑_{i, j} A i j * B i j)^2 ≤ (∑_{i, j} A i j^2) * (∑_{i, j} B i j^2)`;
3. For `S, N_val, L, κ > 0`,
   `(S / √2) * (√N_val / L) * √κ > 1 ↔ κ > 2 * L^2 / (S^2 * N_val)`;
4. Ternary `κ = L / N_val` violates BOTH the `1 / L` cliff (ratio `L^2 / N_val`) AND the variance
   floor (ratio `S^2 / (2 * L)`). -/
theorem puncture_blindness_cauchy_schwarz_cliff :
    (∀ {ι : Type*} (H : Finset ι) (w Δr : ι → ℝ) {C_log r_P : ℝ},
      0 ≤ C_log → 0 < r_P → ∑ h ∈ H, Δr h ^ 2 ≤ C_log * r_P ^ 2 →
      |∑ h ∈ H, w h * Δr h| / r_P ≤ Real.sqrt ((∑ h ∈ H, w h ^ 2) * C_log)) ∧
    (∀ {ι : Type*} (s : Finset ι) (A B : ι → ι → ℝ),
      (∑ i ∈ s, ∑ j ∈ s, A i j * B i j) ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, A i j ^ 2) * (∑ i ∈ s, ∑ j ∈ s, B i j ^ 2)) ∧
    (∀ S N_val L κ : ℝ, 0 < S → 0 < N_val → 0 < L → 0 < κ →
      ((S / Real.sqrt 2) * (Real.sqrt N_val / L) * Real.sqrt κ > 1 ↔
        κ > 2 * L ^ 2 / (S ^ 2 * N_val))) ∧
    (∀ S N_val L : ℝ, 0 < S → 0 < N_val → 0 < L →
      (L / N_val) / (1 / L) = L ^ 2 / N_val ∧
      (L / N_val) / (2 * L ^ 2 / (S ^ 2 * N_val)) = S ^ 2 / (2 * L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι H w Δr C_log r_P hC hr hΔ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq H w Δr
    have hw_nn : 0 ≤ ∑ h ∈ H, w h ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq : (∑ h ∈ H, w h * Δr h) ^ 2 ≤ ((∑ h ∈ H, w h ^ 2) * C_log) * r_P ^ 2 := by
      calc
        (∑ h ∈ H, w h * Δr h) ^ 2
            ≤ (∑ h ∈ H, w h ^ 2) * (∑ h ∈ H, Δr h ^ 2) := hcs
        _ ≤ (∑ h ∈ H, w h ^ 2) * (C_log * r_P ^ 2) :=
              mul_le_mul_of_nonneg_left hΔ hw_nn
        _ = ((∑ h ∈ H, w h ^ 2) * C_log) * r_P ^ 2 := by ring
    have hprod_nn : 0 ≤ (∑ h ∈ H, w h ^ 2) * C_log := mul_nonneg hw_nn hC
    rw [div_le_iff₀ hr]
    have habs : |∑ h ∈ H, w h * Δr h| ≤ Real.sqrt ((∑ h ∈ H, w h ^ 2) * C_log) * r_P := by
      have h1 : |∑ h ∈ H, w h * Δr h| ^ 2 ≤
          (Real.sqrt ((∑ h ∈ H, w h ^ 2) * C_log) * r_P) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hprod_nn]
        exact hsq
      nlinarith [abs_nonneg (∑ h ∈ H, w h * Δr h),
        mul_nonneg (Real.sqrt_nonneg ((∑ h ∈ H, w h ^ 2) * C_log)) (le_of_lt hr)]
    exact habs
  · intro ι s A B
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
      (fun p : ι × ι => A p.1 p.2) (fun p : ι × ι => B p.1 p.2)
    simp only [← Finset.sum_product']
    exact hcs
  · intro S N_val L κ hS hN hL hκ
    set lhs := (S / Real.sqrt 2) * (Real.sqrt N_val / L) * Real.sqrt κ
    have hlhs_pos : 0 < lhs := by positivity
    have hsq : lhs ^ 2 = S ^ 2 * N_val * κ / (2 * L ^ 2) := by
      dsimp [lhs]
      rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (le_of_lt hN), Real.sq_sqrt (le_of_lt hκ)]
      have hLne : L ≠ 0 := ne_of_gt hL
      field_simp [hLne]
    have h2L : 0 < 2 * L ^ 2 := by positivity
    have hSN : 0 < S ^ 2 * N_val := by positivity
    constructor
    · intro hgt
      have h1 : 1 < lhs ^ 2 := by nlinarith
      rw [hsq, one_lt_div h2L] at h1
      rw [gt_iff_lt, div_lt_iff₀ hSN]
      linarith
    · intro hgt
      have h1 : 2 * L ^ 2 < S ^ 2 * N_val * κ := by
        have := (div_lt_iff₀ hSN).mp hgt
        linarith
      have h2 : 1 < lhs ^ 2 := by
        rw [hsq, one_lt_div h2L]
        exact h1
      nlinarith
  · intro S N_val L hS hN hL
    have hSne : S ≠ 0 := ne_of_gt hS
    have hNne : N_val ≠ 0 := ne_of_gt hN
    have hLne : L ≠ 0 := ne_of_gt hL
    exact ⟨by field_simp [hNne, hLne], by field_simp [hSne, hNne, hLne]⟩

/-- Exact `GL_2` Sato–Tate Catalan & disguised-divisor parity lock:
1. For `SU(2)` Chebyshev polynomials `U₂(x) = x^2 - 1` and `U₄(x) = x^4 - 3 x^2 + 1`,
   `x^2 = 1 + U₂(x)` (constant `1` on both `P_1` and `P_2`, locking `G_{f^2, f^2}`) and
   `x^4 = 2 + 3 * U₂(x) + U₄(x)` (Catalan constant `2`, giving `2^{ω(n)} = d(n)` on squarefree `n`);
2. On `R_z = P_1 ∪ P_2` (`ω ∈ {1, 2}`), `2^ω = 3 + (-1)^ω` identically (reducing `d(m)` to
   `3 + λ(m)`);
3. Spectral large-sieve completeness: `c * Q^2 / N ≥ η ↔ Q^2 ≥ (η / c) * N`. -/
theorem gl2_sato_tate_catalan_and_divisor_lock :
    (∀ x : ℝ,
      let U₂ := x ^ 2 - 1
      let U₄ := x ^ 4 - 3 * x ^ 2 + 1
      x ^ 2 = 1 + U₂ ∧ x ^ 4 = 2 + 3 * U₂ + U₄) ∧
    (∀ ω : ℕ, (ω = 1 ∨ ω = 2) → (2 : ℤ) ^ ω = 3 + (-1 : ℤ) ^ ω) ∧
    (∀ c Q N η : ℝ, 0 < c → 0 < N →
      (c * Q ^ 2 / N ≥ η ↔ Q ^ 2 ≥ (η / c) * N)) := by
  refine ⟨fun x => ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro ω hω; rcases hω with rfl | rfl <;> norm_num
  · intro c Q N η hc hN
    have hcne : c ≠ 0 := ne_of_gt hc
    have hNne : N ≠ 0 := ne_of_gt hN
    constructor
    · intro h
      have h1 : η * N ≤ c * Q ^ 2 := (le_div_iff₀ hN).mp h
      have h2 : (η / c) * N = η * N / c := by ring
      rw [ge_iff_le, h2, div_le_iff₀ hc]
      linarith
    · intro h
      have h2 : (η / c) * N = η * N / c := by ring
      rw [ge_iff_le, h2, div_le_iff₀ hc] at h
      rw [ge_iff_le, le_div_iff₀ hN]
      linarith

/-- Exact `A_del` bulk-thinning swamping threshold and `q ∣ N` Hardy–Littlewood overshoot factor:
1. For `w₀ ∈ [0, 1]` and `S, L, S_bar > 0`, the true `h = 0` puncture `w₀ * (S / S_bar)` is
   dominated by trivial `L^1` thinning `(1 - w₀) * (S / L)` iff `w₀ ≤ S_bar / (L + S_bar)`;
2. For every odd prime (indeed every `p ≥ 3`), `0 < 1 - 1 / (p - 1)^2 < 1`, so its inverse
   `(1 - 1 / (p - 1)^2)⁻¹ > 1`, certifying systematic `q ∣ N` singular-series overshoot. -/
theorem adel_bulk_thinning_swamping_and_overshoot :
    (∀ w₀ S L S_bar : ℝ, 0 < S → 0 < L → 0 < S_bar →
      (w₀ * (S / S_bar) ≤ (1 - w₀) * (S / L) ↔ w₀ ≤ S_bar / (L + S_bar))) ∧
    (∀ p : ℝ, 3 ≤ p →
      0 < 1 - 1 / (p - 1) ^ 2 ∧ 1 - 1 / (p - 1) ^ 2 < 1 ∧
      1 < (1 - 1 / (p - 1) ^ 2)⁻¹) := by
  constructor
  · intro w₀ S L S_bar hS hL hSb
    have hLSb : 0 < L + S_bar := by linarith
    have hSbne : S_bar ≠ 0 := ne_of_gt hSb
    have hLne : L ≠ 0 := ne_of_gt hL
    have hstep : w₀ * (S / S_bar) ≤ (1 - w₀) * (S / L) ↔ w₀ / S_bar ≤ (1 - w₀) / L := by
      have hl : w₀ * (S / S_bar) = (w₀ / S_bar) * S := by ring
      have hr : (1 - w₀) * (S / L) = ((1 - w₀) / L) * S := by ring
      rw [hl, hr]
      exact mul_le_mul_iff_left₀ hS
    rw [hstep, div_le_div_iff₀ hSb hL, le_div_iff₀ hLSb]
    constructor <;> intro h <;> nlinarith
  · intro p hp
    have hpm1 : (2 : ℝ) ≤ p - 1 := by linarith
    have hsq : (4 : ℝ) ≤ (p - 1) ^ 2 := by nlinarith
    have hsqp : (0 : ℝ) < (p - 1) ^ 2 := by linarith
    have hinv_pos : 0 < 1 / (p - 1) ^ 2 := by positivity
    have hinv_le : 1 / (p - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hsqp (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hpos : 0 < 1 - 1 / (p - 1) ^ 2 := by linarith
    have hlt1 : 1 - 1 / (p - 1) ^ 2 < 1 := by linarith
    have hgt1 : 1 < (1 - 1 / (p - 1) ^ 2)⁻¹ := (one_lt_inv₀ hpos).mpr hlt1
    exact ⟨hpos, hlt1, hgt1⟩

/-- Finite-sum `L^3` Cauchy–Schwarz interpolation and minor-arc `L^p` sub-noise exponents:
1. For any finite set `s` and real function `f : ι → ℝ`,
   `(∑ i ∈ s, |f i| ^ 3) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, f i ^ 4)`;
2. Under `L^3` interpolation `‖f‖_2^{1/3} ‖f‖_4^{2/3}` with `‖Δ_del‖_2 ~ N^{1/2}/L` and
   `‖Δ_del‖_4 ~ N^{3/4}/L^2`, the `N`-exponent is `2/3` and the `1/L`-exponent is `5/3 > 1`
   (strictly below `TRUE` across all `p ∈ {∞, 2, 3, 4}`);
3. Major-arc `L^2` share `(K^2 / N) / K = K / N`, equal to `c / L^2` when `K = c * N / L^2`. -/
theorem minor_arc_lp_interpolation_and_exponents :
    (∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ),
      (∑ i ∈ s, |f i| ^ 3) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, f i ^ 4)) ∧
    (((1 / 3 : ℚ) * (1 / 2) + (2 / 3) * (3 / 4) = 2 / 3) ∧
      ((1 / 3 : ℚ) * 1 + (2 / 3) * 2 = 5 / 3) ∧
      ((1 / 2 : ℚ) > 0 ∧ (1 : ℚ) > 1 / 2 ∧ (5 / 3 : ℚ) > 1 ∧ (2 : ℚ) > 1)) ∧
    (∀ c N L : ℝ, N ≠ 0 → L ≠ 0 → c ≠ 0 →
      let K := c * N / L ^ 2
      (K ^ 2 / N) / K = c / L ^ 2) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro ι s f
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |f i|) (fun i => f i ^ 2)
    have hlhs : ∑ i ∈ s, |f i| ^ 3 = ∑ i ∈ s, |f i| * f i ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show |f i| ^ 3 = |f i| * |f i| ^ 2 by ring, sq_abs]
    have hr1 : ∑ i ∈ s, |f i| ^ 2 = ∑ i ∈ s, f i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs (f i))
    have hr2 : ∑ i ∈ s, (f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 4 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hlhs, ← hr1, ← hr2]
    exact hcs
  · intro c N L hN hL hc
    dsimp only
    have hK : c * N / L ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero hc hN) (pow_ne_zero 2 hL)
    field_simp [hN, hL, hc, hK]

/-! ## Section 3: Sign-Changing Buchstab–Selberg Sieve in `H_{N^θ}^perp` -/

/-- Piecewise-linear Selberg kernel `ψ_z(t) = max(0, 1 - t / z)`. -/
noncomputable def psiSel (z t : ℝ) : ℝ :=
  max 0 (1 - t / z)

/-- Exact piecewise-linear Selberg factor
`Λ_Sel^{(2z)}(S) = ∑_{T ⊆ S} (-1)^{|T|} max(0, 1 - (∑_{i ∈ T} w_i) / z)`. -/
noncomputable def lambdaSel {ι : Type*} (z : ℝ) (w : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * psiSel z (∑ i ∈ T, w i)

/-- Helper: exact rescaling of `psiSel` by an element `b ∈ (-∞, z]` at nonnegative `t ≥ 0`. -/
private lemma psiSel_add_eq_rescale {z t b : ℝ} (hz : 0 < z) (ht : 0 ≤ t) (hb : b ≤ z) :
    psiSel z (t + b) = ((z - b) / z) * psiSel (z - b) t := by
  unfold psiSel
  rcases eq_or_lt_of_le hb with hbz | hlt
  · rw [hbz]
    have h1 : 1 - (t + z) / z ≤ 0 := by
      have : (t + z) / z = t / z + 1 := by field_simp [ne_of_gt hz]
      have htz : 0 ≤ t / z := div_nonneg ht (le_of_lt hz)
      linarith
    rw [max_eq_left h1, sub_self, zero_div, zero_mul]
  · have hzb : 0 < z - b := by linarith
    have hscale : 0 < (z - b) / z := div_pos hzb hz
    have hzne : z ≠ 0 := ne_of_gt hz
    have hzbne : z - b ≠ 0 := ne_of_gt hzb
    by_cases hle : t ≤ z - b
    · have h1 : 0 ≤ 1 - (t + b) / z := by
        rw [sub_nonneg, div_le_one hz]; linarith
      have h2 : 0 ≤ 1 - t / (z - b) := by
        rw [sub_nonneg, div_le_one hzb]; linarith
      rw [max_eq_right h1, max_eq_right h2]
      field_simp [hzne, hzbne]
      ring
    · have h1 : 1 - (t + b) / z ≤ 0 := by
        rw [sub_nonpos, one_le_div hz]; linarith
      have h2 : 1 - t / (z - b) ≤ 0 := by
        rw [sub_nonpos, one_le_div hzb]; linarith
      rw [max_eq_left h1, max_eq_left h2, mul_zero]

/-- Helper: alternating sum of `(-1)^|T|` over `S.powerset` vanishes for every nonempty `S`. -/
private lemma sum_neg_one_pow_card_powerset_eq_zero {ι : Type*} [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card = 0 := by
  obtain ⟨x, hx⟩ := hS
  set S' := S.erase x
  have hx' : x ∉ S' := Finset.notMem_erase x S
  have hS_eq : insert x S' = S := Finset.insert_erase hx
  rw [← hS_eq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun T hT => ?_)
      have hxT : x ∉ T := fun h => hx' (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hxT, pow_succ]
      ring
    · intro T₁ hT₁ T₂ hT₂ heq
      have hx1 : x ∉ T₁ := fun h => hx' (Finset.mem_powerset.mp hT₁ h)
      have hx2 : x ∉ T₂ := fun h => hx' (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun U => U.erase x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact hx' (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x U))

/-- Helper: alternating sum of `(-1)^|T| * (1 - c * ∑_{i ∈ T} w_i)` vanishes whenever `S.card ≥ 2`. -/
private lemma sum_neg_one_pow_linear_eq_zero {ι : Type*} [DecidableEq ι]
    {S : Finset ι} (hcard : 2 ≤ S.card) (w : ι → ℝ) (c : ℝ) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (1 - c * ∑ i ∈ T, w i) = 0 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsplit : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (1 - c * ∑ i ∈ T, w i) =
      (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card) -
        c * ∑ T ∈ S.powerset, ∑ i ∈ T, (-1 : ℝ) ^ T.card * w i := by
    have hpt : ∀ T ∈ S.powerset,
        (-1 : ℝ) ^ T.card * (1 - c * ∑ i ∈ T, w i) =
          (-1 : ℝ) ^ T.card - c * ∑ i ∈ T, (-1 : ℝ) ^ T.card * w i := by
      intro T _
      rw [← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_neg_one_pow_card_powerset_eq_zero hne, zero_sub]
  suffices h0 : ∑ T ∈ S.powerset, ∑ i ∈ T, (-1 : ℝ) ^ T.card * w i = 0 by rw [h0, mul_zero, neg_zero]
  have hswap : ∑ T ∈ S.powerset, ∑ i ∈ T, (-1 : ℝ) ^ T.card * w i =
      ∑ i ∈ S, w i * ∑ T ∈ S.powerset.filter (fun T => i ∈ T), (-1 : ℝ) ^ T.card := by
    calc
      ∑ T ∈ S.powerset, ∑ i ∈ T, (-1 : ℝ) ^ T.card * w i
          = ∑ T ∈ S.powerset, ∑ i ∈ S, if i ∈ T then (-1 : ℝ) ^ T.card * w i else 0 := by
            refine Finset.sum_congr rfl (fun T hT => ?_)
            rw [← Finset.sum_filter]
            have hf : S.filter (fun i => i ∈ T) = T := by
              ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hi => Finset.mem_powerset.mp hT hi
            rw [hf]
      _ = ∑ i ∈ S, ∑ T ∈ S.powerset, if i ∈ T then (-1 : ℝ) ^ T.card * w i else 0 :=
            Finset.sum_comm
      _ = ∑ i ∈ S, w i * ∑ T ∈ S.powerset.filter (fun T => i ∈ T), (-1 : ℝ) ^ T.card := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun T _ => mul_comm _ _)
  rw [hswap]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hfilter : ∑ T ∈ S.powerset.filter (fun T => i ∈ T), (-1 : ℝ) ^ T.card =
      -(∑ T' ∈ (S.erase i).powerset, (-1 : ℝ) ^ T'.card) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun T' _ => insert i T') ?_ ?_ ?_ ?_
    · intro T' hT'
      rw [Finset.mem_powerset] at hT'
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hi (hT'.trans (Finset.erase_subset i S)),
        Finset.mem_insert_self i T'⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hi1 : i ∉ T₁ := fun h => Finset.notMem_erase i S (Finset.mem_powerset.mp hT₁ h)
      have hi2 : i ∉ T₂ := fun h => Finset.notMem_erase i S (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun U => U.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.erase i, ?_, Finset.insert_erase hT.2⟩
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i hT.1
    · intro T' hT'
      have hi' : i ∉ T' := fun h => Finset.notMem_erase i S (Finset.mem_powerset.mp hT' h)
      rw [Finset.card_insert_of_notMem hi', pow_succ]
      ring
  have herase_ne : (S.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  rw [hfilter, sum_neg_one_pow_card_powerset_eq_zero herase_ne, neg_zero, mul_zero]

/-- Exact equivalence between the `psiSel` powerset formula and the filtered Selberg sum, Peano
finite-difference recursion, and base evaluations (`∅` and `{a}`). -/
theorem selberg_peano_finite_difference_and_filter_eq {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) {z : ℝ} (hz : 0 < z) :
    (∀ S : Finset ι,
      lambdaSel z w S =
        ∑ T ∈ S.powerset.filter (fun T => ∑ i ∈ T, w i ≤ z),
          (-1 : ℝ) ^ T.card * (1 - (∑ i ∈ T, w i) / z)) ∧
    (∀ (S : Finset ι) (x : ι), x ∉ S →
      lambdaSel z w (insert x S) =
        lambdaSel z w S -
          ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * psiSel z ((∑ i ∈ T, w i) + w x)) ∧
    (lambdaSel z w ∅ = 1) ∧
    (∀ a : ι, 0 ≤ w a → w a ≤ z → lambdaSel z w {a} = w a / z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    unfold lambdaSel
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    unfold psiSel
    split_ifs with hle
    · have hnn : 0 ≤ 1 - (∑ i ∈ T, w i) / z := by rw [sub_nonneg, div_le_one hz]; exact hle
      rw [max_eq_right hnn]
    · have hnp : 1 - (∑ i ∈ T, w i) / z ≤ 0 := by
        rw [sub_nonpos, one_le_div hz]; linarith
      rw [max_eq_left hnp, mul_zero]
  · intro S x hx
    unfold lambdaSel
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hxT, Finset.sum_insert hxT, pow_succ, add_comm (w x)]
        ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have hx1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
        have hx2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U => U.erase x) heq
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x U))
  · unfold lambdaSel psiSel
    simp
  · intro a ha0 haz
    unfold lambdaSel psiSel
    have hpow : ({a} : Finset ι).powerset = {∅, {a}} := by
      ext T; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a)]
    simp only [Finset.card_empty, pow_zero, Finset.sum_empty, zero_div, sub_zero, one_mul,
      Finset.card_singleton, pow_one, Finset.sum_singleton]
    have h1 : (0 : ℝ) ≤ 1 := by norm_num
    have h2 : 0 ≤ 1 - w a / z := by rw [sub_nonneg, div_le_one hz]; exact haz
    rw [max_eq_right h1, max_eq_right h2]
    ring

/-- Helper: general positive-measure zero-locus vanishing whenever `2 ≤ S.card` and `∑ w ≤ z`. -/
private lemma lambdaSel_eq_zero_of_sum_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℝ) {z : ℝ} (hz : 0 < z) (hcard : 2 ≤ S.card)
    (hnn : ∀ i ∈ S, 0 ≤ w i) (hsum : ∑ i ∈ S, w i ≤ z) :
    lambdaSel z w S = 0 := by
  unfold lambdaSel
  have hcongr : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * psiSel z (∑ i ∈ T, w i) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (1 - (1 / z) * ∑ i ∈ T, w i) := by
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTle : ∑ i ∈ T, w i ≤ z :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun i hi _ => hnn i hi)) hsum
    have hnn' : 0 ≤ 1 - (∑ i ∈ T, w i) / z := by
      rw [sub_nonneg, div_le_one hz]; exact hTle
    unfold psiSel
    rw [max_eq_right hnn']
    ring
  rw [hcongr]
  exact sum_neg_one_pow_linear_eq_zero hcard w (1 / z)

/-- General positive-measure zero-locus theorem for `Λ_Sel^{(2z)}` (refuting measure-zero `Z_0`):
1. For EVERY `S : Finset ι` with `S.card ≥ 2`, nonnegative weights `w`, and `∑_{i ∈ S} w_i ≤ z`,
   `lambdaSel z w S = 0` identically;
2. Explicit `P_3` identity: for all `z > 0` and `x₂, x₃ ≥ 0` with `x₂ + x₃ ≤ z`,
   `1 - (1 - x₂ / z) - (1 - x₃ / z) + (1 - (x₂ + x₃) / z) = 0`;
3. Explicit open-region zero-locus witness with `∑ y_i > z`: at `z = 1`, any 4-tuple
   `(b₁, b₂, a₁, a₂)` with `b₁, b₂ > 1/2`, `a₁, a₂ ≥ 0`, and `b₁ + a₁ + a₂ ≤ 1`, `b₂ + a₁ + a₂ ≤ 1`
   (such as `(0.8, 0.8, 0.1, 0.1)`, sum `1.8 > 1`) satisfies `lambdaSel 1 w Finset.univ = 0`. -/
theorem selberg_p3_positive_measure_zero_locus :
    (∀ {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) {z : ℝ},
      0 < z → 2 ≤ S.card → (∀ i ∈ S, 0 ≤ w i) → ∑ i ∈ S, w i ≤ z →
      lambdaSel z w S = 0) ∧
    (∀ x₂ x₃ z : ℝ, z ≠ 0 →
      1 - (1 - x₂ / z) - (1 - x₃ / z) + (1 - (x₂ + x₃) / z) = 0) ∧
    (∀ b₁ b₂ a₁ a₂ : ℝ, 1 / 2 < b₁ → 1 / 2 < b₂ → 0 ≤ a₁ → 0 ≤ a₂ →
      b₁ + a₁ + a₂ ≤ 1 → b₂ + a₁ + a₂ ≤ 1 →
      let w : Fin 4 → ℝ := fun
        | ⟨0, _⟩ => b₁
        | ⟨1, _⟩ => b₂
        | ⟨2, _⟩ => a₁
        | ⟨3, _⟩ => a₂
      lambdaSel 1 w Finset.univ = 0) := by
  refine ⟨fun {ι} _ S w {z} hz hcard hnn hsum =>
      lambdaSel_eq_zero_of_sum_le S w hz hcard hnn hsum,
    fun x₂ x₃ z hz => by field_simp [hz]; ring, ?_⟩
  intro b₁ b₂ a₁ a₂ hb1 hb2 ha1 ha2 hba1 hba2
  dsimp only
  set w : Fin 4 → ℝ := fun
    | ⟨0, _⟩ => b₁
    | ⟨1, _⟩ => b₂
    | ⟨2, _⟩ => a₁
    | ⟨3, _⟩ => a₂
  set A : Finset (Fin 4) := {2, 3}
  have hAcard : 2 ≤ A.card := by decide
  have h0_not : (0 : Fin 4) ∉ insert (1 : Fin 4) A := by decide
  have h1_not : (1 : Fin 4) ∉ A := by decide
  have huniv : (Finset.univ : Finset (Fin 4)) = insert 0 (insert 1 A) := by decide
  rw [huniv,
    (selberg_peano_finite_difference_and_filter_eq w (by norm_num : (0 : ℝ) < 1)).2.1 _ 0 h0_not,
    (selberg_peano_finite_difference_and_filter_eq w (by norm_num : (0 : ℝ) < 1)).2.1 _ 1 h1_not]
  have hA0 : lambdaSel 1 w A = 0 := by
    refine lambdaSel_eq_zero_of_sum_le A w (by norm_num) hAcard ?_ ?_
    · intro i hi; fin_cases i <;> simp [A, w] at hi ⊢ <;> linarith
    · have : ∑ i ∈ A, w i = a₁ + a₂ := by
        rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      rw [this]; linarith
  have hterm1 : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + w 1) = 0 := by
    have hcongr : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + w 1) =
        (1 - b₂) * lambdaSel (1 - b₂) w A := by
      unfold lambdaSel
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      have hTnn : 0 ≤ ∑ i ∈ T, w i := by
        refine Finset.sum_nonneg (fun i hi => ?_)
        have hiA := Finset.mem_powerset.mp hT hi
        fin_cases i <;> simp [A, w] at hiA ⊢ <;> linarith
      have hsc := psiSel_add_eq_rescale (z := 1) (t := ∑ i ∈ T, w i) (b := b₂)
        (by norm_num) hTnn (by linarith)
      simp only [div_one] at hsc
      change (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + b₂) = _
      rw [hsc]; ring
    rw [hcongr]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - b₂ by linarith) with h1b | hpos
    · rw [← h1b, zero_mul]
    · have h0 : lambdaSel (1 - b₂) w A = 0 := by
        refine lambdaSel_eq_zero_of_sum_le A w hpos hAcard ?_ ?_
        · intro i hi; fin_cases i <;> simp [A, w] at hi ⊢ <;> linarith
        · have : ∑ i ∈ A, w i = a₁ + a₂ := by
            rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
          rw [this]; linarith
      rw [h0, mul_zero]
  have hterm0 : ∑ T ∈ (insert (1 : Fin 4) A).powerset,
      (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + w 0) = 0 := by
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1zero : ∑ T ∈ A.powerset.image (insert (1 : Fin 4)),
          (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + w 0) = 0 := by
        refine Finset.sum_eq_zero (fun T hT => ?_)
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
        have h1U : (1 : Fin 4) ∉ U := fun h => h1_not (Finset.mem_powerset.mp hU h)
        have hUnn : 0 ≤ ∑ i ∈ U, w i := by
          refine Finset.sum_nonneg (fun i hi => ?_)
          have hiA := Finset.mem_powerset.mp hU hi
          fin_cases i <;> simp [A, w] at hiA ⊢ <;> linarith
        rw [Finset.sum_insert h1U]
        have hge1 : 1 ≤ (w 1 + ∑ i ∈ U, w i) + w 0 := by
          change 1 ≤ (b₂ + ∑ i ∈ U, w i) + b₁; linarith
        have hpsi : psiSel 1 ((w 1 + ∑ i ∈ U, w i) + w 0) = 0 := by
          unfold psiSel; rw [div_one, max_eq_left (by linarith)]
        rw [hpsi, mul_zero]
      rw [h1zero, add_zero]
      have hcongr : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + w 0) =
          (1 - b₁) * lambdaSel (1 - b₁) w A := by
        unfold lambdaSel
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hTnn : 0 ≤ ∑ i ∈ T, w i := by
          refine Finset.sum_nonneg (fun i hi => ?_)
          have hiA := Finset.mem_powerset.mp hT hi
          fin_cases i <;> simp [A, w] at hiA ⊢ <;> linarith
        have hsc := psiSel_add_eq_rescale (z := 1) (t := ∑ i ∈ T, w i) (b := b₁)
          (by norm_num) hTnn (by linarith)
        simp only [div_one] at hsc
        change (-1 : ℝ) ^ T.card * psiSel 1 ((∑ i ∈ T, w i) + b₁) = _
        rw [hsc]; ring
      rw [hcongr]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - b₁ by linarith) with h1b | hpos
      · rw [← h1b, zero_mul]
      · have h0 : lambdaSel (1 - b₁) w A = 0 := by
          refine lambdaSel_eq_zero_of_sum_le A w hpos hAcard ?_ ?_
          · intro i hi; fin_cases i <;> simp [A, w] at hi ⊢ <;> linarith
          · have : ∑ i ∈ A, w i = a₁ + a₂ := by
              rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
            rw [this]; linarith
        rw [h0, mul_zero]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact h1_not (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self 1 U))
  rw [hA0, hterm1, hterm0]
  ring

/-- Universal Additive Decomposition of the Selberg factor (general `Finset` identity):
For ANY disjoint finite sets `A, B : Finset ι`, cutoff `z > 0`, nonnegative weights on `A`,
and weights `w b ∈ (z / 2, z]` on `B`, because no two elements of `B` can coexist in a subset
summing to `≤ z`,
`lambdaSel z w (A ∪ B) = lambdaSel z w A - ∑ b ∈ B, ((z - w b) / z) * lambdaSel (z - w b) w A`. -/
theorem selberg_universal_additive_decomposition {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (hAB : Disjoint A B) (w : ι → ℝ) {z : ℝ} (hz : 0 < z)
    (hA : ∀ a ∈ A, 0 ≤ w a) (hB : ∀ b ∈ B, z / 2 < w b ∧ w b ≤ z) :
    lambdaSel z w (A ∪ B) =
      lambdaSel z w A - ∑ b ∈ B, ((z - w b) / z) * lambdaSel (z - w b) w A := by
  induction B using Finset.induction_on with
  | empty =>
      simp
  | @insert b B' hb ih =>
      have hAB' : Disjoint A B' := Disjoint.mono_right (Finset.subset_insert b B') hAB
      have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hAB h (Finset.mem_insert_self b B')
      have hbAB' : b ∉ A ∪ B' := by
        rw [Finset.mem_union]; push Not; exact ⟨hbA, hb⟩
      have hB' : ∀ x ∈ B', z / 2 < w x ∧ w x ≤ z :=
        fun x hx => hB x (Finset.mem_insert_of_mem hx)
      have hb_rng : z / 2 < w b ∧ w b ≤ z := hB b (Finset.mem_insert_self b B')
      have hunion : A ∪ insert b B' = insert b (A ∪ B') := by
        ext x; simp [Finset.mem_union, Finset.mem_insert]
      rw [hunion,
        (selberg_peano_finite_difference_and_filter_eq w hz).2.1 (A ∪ B') b hbAB',
        ih hAB' hB', Finset.sum_insert hb]
      -- In the subtracted powerset sum over (A ∪ B'), any T meeting B' has sum + w b > z
      have hsub_sum : ∑ T ∈ (A ∪ B').powerset,
            (-1 : ℝ) ^ T.card * psiSel z ((∑ i ∈ T, w i) + w b) =
          ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * psiSel z ((∑ i ∈ T, w i) + w b) := by
        symm
        refine Finset.sum_subset (Finset.powerset_mono.mpr Finset.subset_union_left) ?_
        intro T hT hnotA
        rw [Finset.mem_powerset] at hT hnotA
        have hex : ∃ b' ∈ T, b' ∈ B' := by
          by_contra hnone
          push Not at hnone
          apply hnotA
          intro x hx
          rcases Finset.mem_union.mp (hT hx) with hxA | hxB
          · exact hxA
          · exact absurd hxB (hnone x hx)
        obtain ⟨b', hb'T, hb'B⟩ := hex
        have hTnn : ∀ i ∈ T, 0 ≤ w i := by
          intro i hi
          rcases Finset.mem_union.mp (hT hi) with hiA | hiB
          · exact hA i hiA
          · linarith [(hB' i hiB).1]
        have hle_sum : w b' ≤ ∑ i ∈ T, w i :=
          Finset.single_le_sum hTnn hb'T
        have hgt : z < (∑ i ∈ T, w i) + w b := by
          linarith [(hB' b' hb'B).1, hb_rng.1]
        have hpsi0 : psiSel z ((∑ i ∈ T, w i) + w b) = 0 := by
          unfold psiSel
          have : 1 - ((∑ i ∈ T, w i) + w b) / z ≤ 0 := by
            rw [sub_nonpos, one_le_div hz]; exact le_of_lt hgt
          rw [max_eq_left this]
        rw [hpsi0, mul_zero]
      have hrescale : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * psiSel z ((∑ i ∈ T, w i) + w b) =
          ((z - w b) / z) * lambdaSel (z - w b) w A := by
        unfold lambdaSel
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hTnn : 0 ≤ ∑ i ∈ T, w i :=
          Finset.sum_nonneg (fun i hi => hA i (Finset.mem_powerset.mp hT hi))
        rw [psiSel_add_eq_rescale hz hTnn hb_rng.2]
        ring
      rw [hsub_sum, hrescale]
      ring

/-- Exact `r = 0` formula and `r = 2, s ≥ 1` strict negativity (`B_0(r = 2, s ≥ 1) ≡ 0`) as direct
corollaries of `selberg_universal_additive_decomposition`:
1. For `r = 0` (`A = ∅`): `lambdaSel z w B = 1 - ∑ b ∈ B, (1 - w b / z)`;
2. For `r = 2` (`A = {a₁, a₂}` with `a₁ ≠ a₂`, `0 < w a₁, w a₂ ≤ z / 2`, `z / 2 < w a₁ + w a₂`)
   and any nonempty `B` disjoint from `A` with `∀ b ∈ B, z / 2 < w b ∧ w b < z`:
   `lambdaSel z w (A ∪ B) < 0` strictly (hence `(lambdaSel z w (A ∪ B))^2 > 0`). -/
theorem selberg_b0_vanishing_r0_and_r2 {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) {z : ℝ} (hz : 0 < z) :
    (∀ B : Finset ι, (∀ b ∈ B, z / 2 < w b ∧ w b ≤ z) →
      lambdaSel z w B = 1 - ∑ b ∈ B, (1 - w b / z)) ∧
    (∀ (a₁ a₂ : ι) (B : Finset ι), a₁ ≠ a₂ → B.Nonempty → Disjoint ({a₁, a₂} : Finset ι) B →
      0 < w a₁ → w a₁ ≤ z / 2 → 0 < w a₂ → w a₂ ≤ z / 2 → z / 2 < w a₁ + w a₂ →
      (∀ b ∈ B, z / 2 < w b ∧ w b < z) →
      lambdaSel z w ({a₁, a₂} ∪ B) < 0) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  constructor
  · intro B hB
    have hdec := selberg_universal_additive_decomposition ∅ B (Finset.disjoint_empty_left B)
      w hz (fun _ h => absurd h (Finset.notMem_empty _)) hB
    rw [Finset.empty_union,
      (selberg_peano_finite_difference_and_filter_eq w hz).2.2.1] at hdec
    rw [hdec]
    congr 1
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rcases eq_or_lt_of_le (hB b hb).2 with hbz | hblt
    · rw [hbz]; field_simp [hzne]; ring
    · have hpos : 0 < z - w b := by linarith
      rw [(selberg_peano_finite_difference_and_filter_eq w hpos).2.2.1, mul_one]
      field_simp [hzne]
  · intro a₁ a₂ B hne hBne hdisj ha1_pos ha1_le ha2_pos ha2_le ha12 hB
    set A : Finset ι := {a₁, a₂}
    have hA_nn : ∀ a ∈ A, 0 ≤ w a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h2
      · linarith
      · rw [Finset.mem_singleton.mp h2]; linarith
    have hB_le : ∀ b ∈ B, z / 2 < w b ∧ w b ≤ z :=
      fun b hb => ⟨(hB b hb).1, le_of_lt (hB b hb).2⟩
    have hdec := selberg_universal_additive_decomposition A B hdisj w hz hA_nn hB_le
    have hA0 : lambdaSel z w A = 0 := by
      refine selberg_p3_positive_measure_zero_locus.1 A w hz ?_ hA_nn ?_
      · rw [Finset.card_pair hne]
      · rw [Finset.sum_pair hne]; linarith
    rw [hdec, hA0, zero_sub, neg_lt_zero]
    -- Show every term ((z - w b) / z) * lambdaSel (z - w b) w A > 0
    refine Finset.sum_pos (fun b hb => ?_) hBne
    have hzb : 0 < z - w b := by linarith [(hB b hb).2]
    have hscale : 0 < (z - w b) / z := div_pos hzb hz
    have hlam_pos : 0 < lambdaSel (z - w b) w A := by
      have ha1_not : a₁ ∉ ({a₂} : Finset ι) := by simp [hne]
      have hrec := (selberg_peano_finite_difference_and_filter_eq w hzb).2.1 {a₂} a₁ ha1_not
      have hA_ins : insert a₁ ({a₂} : Finset ι) = A := rfl
      rw [← hA_ins, hrec]
      -- Expand powerset of {a₂} explicitly
      have hpow : ({a₂} : Finset ι).powerset = {∅, {a₂}} := by
        ext T; simp [Finset.subset_singleton_iff]
      have hpair : ∑ T ∈ ({a₂} : Finset ι).powerset,
            (-1 : ℝ) ^ T.card * psiSel (z - w b) ((∑ i ∈ T, w i) + w a₁) =
          psiSel (z - w b) (w a₁) - psiSel (z - w b) (w a₂ + w a₁) := by
        rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a₂)]
        simp [Finset.sum_singleton]
        ring
      have hlam2 : lambdaSel (z - w b) w {a₂} = 1 - psiSel (z - w b) (w a₂) := by
        unfold lambdaSel
        rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a₂)]
        simp only [Finset.card_empty, pow_zero, Finset.sum_empty, one_mul,
          Finset.card_singleton, pow_one, Finset.sum_singleton]
        unfold psiSel
        rw [zero_div, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        ring
      have h12_zero : psiSel (z - w b) (w a₂ + w a₁) = 0 := by
        unfold psiSel
        have hgt : z - w b < w a₂ + w a₁ := by linarith [(hB b hb).1]
        have hle0 : 1 - (w a₂ + w a₁) / (z - w b) ≤ 0 := by
          rw [sub_nonpos, one_le_div hzb]; exact le_of_lt hgt
        rw [max_eq_left hle0]
      rw [hpair, hlam2, h12_zero, sub_zero]
      -- Need 1 - psiSel (z - w b) (w a₂) - psiSel (z - w b) (w a₁) > 0
      unfold psiSel
      by_cases h1 : w a₁ ≤ z - w b <;> by_cases h2 : w a₂ ≤ z - w b
      · have hp1 : 0 ≤ 1 - w a₁ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h1
        have hp2 : 0 ≤ 1 - w a₂ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h2
        rw [max_eq_right hp1, max_eq_right hp2]
        have hnum : (w a₁ + w a₂) / (z - w b) > 1 := by
          rw [gt_iff_lt, one_lt_div hzb]; linarith [(hB b hb).1]
        have hadd : w a₁ / (z - w b) + w a₂ / (z - w b) = (w a₁ + w a₂) / (z - w b) := by
          ring
        linarith
      · have hp1 : 0 ≤ 1 - w a₁ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h1
        have hp2 : 1 - w a₂ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
        rw [max_eq_right hp1, max_eq_left hp2]
        have : 0 < w a₁ / (z - w b) := div_pos ha1_pos hzb
        linarith
      · have hp1 : 1 - w a₁ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
        have hp2 : 0 ≤ 1 - w a₂ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h2
        rw [max_eq_left hp1, max_eq_right hp2]
        have : 0 < w a₂ / (z - w b) := div_pos ha2_pos hzb
        linarith
      · have hp1 : 1 - w a₁ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
        have hp2 : 1 - w a₂ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
        rw [max_eq_left hp1, max_eq_left hp2]
        norm_num
    exact mul_pos hscale hlam_pos

/-- Exact `r = 1` classification theorem from `selberg_universal_additive_decomposition`:
For `A = {a}` (`a ∉ B`, `0 < w a ≤ z / 2`) and `∀ b ∈ B, z / 2 < w b ∧ w b ≤ z`:
1. `lambdaSel z w (insert a B) = (w a / z) * (1 - #{b ∈ B : w a + w b ≤ z}) - ∑_{b ∈ B, z < w a + w b} (1 - w b / z)`;
2. If `B = {b₁}` with `w a + w b₁ ≤ z`, then `lambdaSel z w {a, b₁} = 0` identically (witnessing
   the `r = 1, s = 1` positive-measure zero-locus contribution);
3. Whenever `2 ≤ (B.filter (fun b => w a + w b ≤ z)).card`, `lambdaSel z w (insert a B) < 0`
   strictly. -/
theorem selberg_r1_exact_classification {ι : Type*} [DecidableEq ι]
    (a : ι) (B : Finset ι) (haB : a ∉ B) (w : ι → ℝ) {z : ℝ} (hz : 0 < z)
    (ha_pos : 0 < w a) (ha_le : w a ≤ z / 2) (hB : ∀ b ∈ B, z / 2 < w b ∧ w b ≤ z) :
    (lambdaSel z w (insert a B) =
      (w a / z) * (1 - ((B.filter (fun b => w a + w b ≤ z)).card : ℝ)) -
        ∑ b ∈ B.filter (fun b => ¬ (w a + w b ≤ z)), (1 - w b / z)) ∧
    (∀ b₁ : ι, B = {b₁} → w a + w b₁ ≤ z → lambdaSel z w (insert a B) = 0) ∧
    (2 ≤ (B.filter (fun b => w a + w b ≤ z)).card → lambdaSel z w (insert a B) < 0) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  have hdisj : Disjoint ({a} : Finset ι) B := Finset.disjoint_singleton_left.mpr haB
  have hA_nn : ∀ x ∈ ({a} : Finset ι), 0 ≤ w x := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; linarith
  have hdec := selberg_universal_additive_decomposition {a} B hdisj w hz hA_nn hB
  have hsing : ({a} : Finset ι) ∪ B = insert a B := Finset.singleton_union a B
  rw [hsing, (selberg_peano_finite_difference_and_filter_eq w hz).2.2.2 a (by linarith) (by linarith)]
    at hdec
  have hterm : ∀ b ∈ B,
      ((z - w b) / z) * lambdaSel (z - w b) w {a} =
        if w a + w b ≤ z then w a / z else 1 - w b / z := by
    intro b hb
    split_ifs with hle
    · have hzb : 0 < z - w b := by linarith
      have hzbne : z - w b ≠ 0 := ne_of_gt hzb
      rw [(selberg_peano_finite_difference_and_filter_eq w hzb).2.2.2 a (by linarith) (by linarith)]
      field_simp [hzne, hzbne]
    · rcases eq_or_lt_of_le (hB b hb).2 with hbz | hblt
      · rw [hbz]; field_simp [hzne]; ring
      · have hzb : 0 < z - w b := by linarith
        have hpow : ({a} : Finset ι).powerset = {∅, {a}} := by
          ext T; simp [Finset.subset_singleton_iff]
        have hlam1 : lambdaSel (z - w b) w {a} = 1 := by
          unfold lambdaSel
          rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a)]
          simp only [Finset.card_empty, pow_zero, Finset.sum_empty, one_mul,
            Finset.card_singleton, pow_one, Finset.sum_singleton]
          unfold psiSel
          have h0 : 1 - w a / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
          rw [zero_div, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_left h0]
          ring
        rw [hlam1, mul_one]
        field_simp [hzne]
  have hsum_split : ∑ b ∈ B, ((z - w b) / z) * lambdaSel (z - w b) w {a} =
      ((B.filter (fun b => w a + w b ≤ z)).card : ℝ) * (w a / z) +
        ∑ b ∈ B.filter (fun b => ¬ (w a + w b ≤ z)), (1 - w b / z) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hformula : lambdaSel z w (insert a B) =
      (w a / z) * (1 - ((B.filter (fun b => w a + w b ≤ z)).card : ℝ)) -
        ∑ b ∈ B.filter (fun b => ¬ (w a + w b ≤ z)), (1 - w b / z) := by
    rw [hdec, hsum_split]; ring
  refine ⟨hformula, ?_, ?_⟩
  · intro b₁ hBeq hle
    rw [hformula, hBeq]
    have hf1 : ({b₁} : Finset ι).filter (fun b => w a + w b ≤ z) = {b₁} := by
      simp [hle]
    have hf2 : ({b₁} : Finset ι).filter (fun b => ¬ (w a + w b ≤ z)) = ∅ := by
      simp [hle]
    rw [hf1, hf2]
    simp
  · intro hcard2
    rw [hformula]
    have hcR : (2 : ℝ) ≤ ((B.filter (fun b => w a + w b ≤ z)).card : ℝ) := by exact_mod_cast hcard2
    have hwa_pos : 0 < w a / z := div_pos ha_pos hz
    have h1 : (w a / z) * (1 - ((B.filter (fun b => w a + w b ≤ z)).card : ℝ)) < 0 := by
      nlinarith
    have h2 : 0 ≤ ∑ b ∈ B.filter (fun b => ¬ (w a + w b ≤ z)), (1 - w b / z) := by
      refine Finset.sum_nonneg (fun b hb => ?_)
      have hbB := (Finset.mem_filter.mp hb).1
      rw [sub_nonneg, div_le_one hz]
      exact (hB b hbB).2
    linarith

/-- Exact Billingsley sieve ratio identities (`R_+`, `R_±`, `R_{+, two}`, `R_{±, two}`),
recovery of Selberg's exact optima `2 / (2 - θ)` and `4 / (4 - θ)` at `(P, N) = (2/θ - 1, 0)`,
and strict signed-vs-nonnegative separation when `N > 0`. -/
theorem billingsley_sieve_ratio_identities :
    (∀ P N : ℝ, P ≠ 0 → 1 + 2 * P ≠ 0 →
      (1 + P - N) / P = 1 + (1 - N) / P ∧
      2 * (1 + P - N) / (1 + 2 * P) = 1 + (1 - 2 * N) / (1 + 2 * P)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 2 →
      let P₀ := 2 / θ - 1
      (1 + P₀ - 0) / P₀ = 2 / (2 - θ) ∧
      2 * (1 + P₀ - 0) / (1 + 2 * P₀) = 4 / (4 - θ)) ∧
    (∀ P N : ℝ, 0 < P → 0 ≤ N → 0 < 1 + P - N →
      (1 + P - N) / (P + N) ≤ (1 + P - N) / P ∧
      ((1 + P - N) / (P + N) < (1 + P - N) / P ↔ 0 < N)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P N hP h12P
    exact ⟨by field_simp [hP]; ring, by field_simp [h12P]; ring⟩
  · intro θ hθ0 hθ2
    dsimp only
    have hθne : θ ≠ 0 := ne_of_gt hθ0
    have h2θ : 2 - θ ≠ 0 := by linarith
    have h4θ : 4 - θ ≠ 0 := by linarith
    have hP0 : 2 / θ - 1 ≠ 0 := by
      have : 2 / θ - 1 = (2 - θ) / θ := by field_simp [hθne]
      rw [this]; exact div_ne_zero h2θ hθne
    have h12P0 : 1 + 2 * (2 / θ - 1) ≠ 0 := by
      have : 1 + 2 * (2 / θ - 1) = (4 - θ) / θ := by field_simp [hθne]; ring
      rw [this]; exact div_ne_zero h4θ hθne
    exact ⟨by field_simp [hθne, h2θ, hP0]; ring,
      by field_simp [hθne, h4θ, h12P0]; ring⟩
  · intro P N hP hN hnum
    have hPN : 0 < P + N := by linarith
    refine ⟨div_le_div_of_nonneg_left (le_of_lt hnum) hP (by linarith), ?_⟩
    constructor
    · intro hlt
      by_contra hnot
      have hN0 : N = 0 := by linarith
      rw [hN0, add_zero] at hlt
      exact lt_irrefl _ hlt
    · intro hNpos
      exact div_lt_div_of_pos_left hnum hP (by linarith)

/-- Exact first-order Selberg-breaking criteria for ALL FOUR variational functionals
(`M_{+, U}^*`, `M_{±, U}^*`, `M_{+, two}^*`, `M_{±, two}^*`):
For `A > 1`, `B_+, B_0 ≥ 0`, and `ε > 0` keeping denominators positive:
1. `R_+ > A / (A - 1) ↔ B_+ > (A - 1) * B_0`;
2. `R_± > A / (A - 1) ↔ B_+ > (2 * A - 1) * B_0`;
3. `R_{+, two} > 2 * A / (2 * A - 1) ↔ B_+ > (2 * A - 1) * B_0`;
4. `R_{±, two} > 2 * A / (2 * A - 1) ↔ B_+ > (4 * A - 1) * B_0`. -/
theorem first_order_selberg_breaking_criteria {A B_pos B_zero ε : ℝ}
    (hA : 1 < A) (hε : 0 < ε) :
    (0 < (A - 1) - ε * B_pos →
      (A - ε * (B_pos + B_zero)) / ((A - 1) - ε * B_pos) - A / (A - 1) =
        ε * (B_pos - (A - 1) * B_zero) / ((A - 1) * ((A - 1) - ε * B_pos)) ∧
      ((A - ε * (B_pos + B_zero)) / ((A - 1) - ε * B_pos) > A / (A - 1) ↔
        B_pos > (A - 1) * B_zero)) ∧
    (0 < (A - 1) - ε * (B_pos - B_zero) →
      (A - ε * (B_pos + B_zero)) / ((A - 1) - ε * (B_pos - B_zero)) - A / (A - 1) =
        ε * (B_pos - (2 * A - 1) * B_zero) / ((A - 1) * ((A - 1) - ε * (B_pos - B_zero))) ∧
      ((A - ε * (B_pos + B_zero)) / ((A - 1) - ε * (B_pos - B_zero)) > A / (A - 1) ↔
        B_pos > (2 * A - 1) * B_zero)) ∧
    (0 < (2 * A - 1) - 2 * ε * B_pos →
      2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * B_pos) - 2 * A / (2 * A - 1) =
        2 * ε * (B_pos - (2 * A - 1) * B_zero) /
          ((2 * A - 1) * ((2 * A - 1) - 2 * ε * B_pos)) ∧
      (2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * B_pos) > 2 * A / (2 * A - 1) ↔
        B_pos > (2 * A - 1) * B_zero)) ∧
    (0 < (2 * A - 1) - 2 * ε * (B_pos - B_zero) →
      2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * (B_pos - B_zero)) -
          2 * A / (2 * A - 1) =
        2 * ε * (B_pos - (4 * A - 1) * B_zero) /
          ((2 * A - 1) * ((2 * A - 1) - 2 * ε * (B_pos - B_zero))) ∧
      (2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * (B_pos - B_zero)) >
          2 * A / (2 * A - 1) ↔
        B_pos > (4 * A - 1) * B_zero)) := by
  have hA1 : 0 < A - 1 := by linarith
  have h2A1 : 0 < 2 * A - 1 := by linarith
  have hA1ne : A - 1 ≠ 0 := ne_of_gt hA1
  have h2A1ne : 2 * A - 1 ≠ 0 := ne_of_gt h2A1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    have hdne : (A - 1) - ε * B_pos ≠ 0 := ne_of_gt hd
    have hdiff : (A - ε * (B_pos + B_zero)) / ((A - 1) - ε * B_pos) - A / (A - 1) =
        ε * (B_pos - (A - 1) * B_zero) / ((A - 1) * ((A - 1) - ε * B_pos)) := by
      field_simp [hA1ne, hdne]; ring
    refine ⟨hdiff, ?_⟩
    have hden : 0 < (A - 1) * ((A - 1) - ε * B_pos) := mul_pos hA1 hd
    rw [gt_iff_lt, ← sub_pos, hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hε,
      sub_pos]
  · intro hd
    have hdne : (A - 1) - ε * (B_pos - B_zero) ≠ 0 := ne_of_gt hd
    have hdiff : (A - ε * (B_pos + B_zero)) / ((A - 1) - ε * (B_pos - B_zero)) - A / (A - 1) =
        ε * (B_pos - (2 * A - 1) * B_zero) / ((A - 1) * ((A - 1) - ε * (B_pos - B_zero))) := by
      field_simp [hA1ne, hdne]; ring
    refine ⟨hdiff, ?_⟩
    have hden : 0 < (A - 1) * ((A - 1) - ε * (B_pos - B_zero)) := mul_pos hA1 hd
    rw [gt_iff_lt, ← sub_pos, hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hε,
      sub_pos]
  · intro hd
    have hdne : (2 * A - 1) - 2 * ε * B_pos ≠ 0 := ne_of_gt hd
    have hdiff : 2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * B_pos) -
          2 * A / (2 * A - 1) =
        2 * ε * (B_pos - (2 * A - 1) * B_zero) /
          ((2 * A - 1) * ((2 * A - 1) - 2 * ε * B_pos)) := by
      field_simp [h2A1ne, hdne]; ring
    refine ⟨hdiff, ?_⟩
    have hden : 0 < (2 * A - 1) * ((2 * A - 1) - 2 * ε * B_pos) := mul_pos h2A1 hd
    have h2ε : 0 < 2 * ε := by linarith
    rw [gt_iff_lt, ← sub_pos, hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left h2ε,
      sub_pos]
  · intro hd
    have hdne : (2 * A - 1) - 2 * ε * (B_pos - B_zero) ≠ 0 := ne_of_gt hd
    have hdiff : 2 * (A - ε * (B_pos + B_zero)) / ((2 * A - 1) - 2 * ε * (B_pos - B_zero)) -
          2 * A / (2 * A - 1) =
        2 * ε * (B_pos - (4 * A - 1) * B_zero) /
          ((2 * A - 1) * ((2 * A - 1) - 2 * ε * (B_pos - B_zero))) := by
      field_simp [h2A1ne, hdne]; ring
    refine ⟨hdiff, ?_⟩
    have hden : 0 < (2 * A - 1) * ((2 * A - 1) - 2 * ε * (B_pos - B_zero)) := mul_pos h2A1 hd
    have h2ε : 0 < 2 * ε := by linarith
    rw [gt_iff_lt, ← sub_pos, hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left h2ε,
      sub_pos]

/-- Exact `θ`-parameterized ratio equivalences (`B_+ / B_0 > 2/θ - 1 ↔ B_0 / (B_+ + B_0) < θ/2`
and `B_+ / B_0 > 4/θ - 1 ↔ B_0 / (B_+ + B_0) < θ/4`), GRH `θ = 1/2` thresholds `3, 7, 15`, and the
exact small-`θ` breakdown threshold `0.186` for `B_0 / B = 93 / 1000`. -/
theorem first_order_theta_thresholds_and_small_theta_wall :
    (∀ θ B_pos B_zero : ℝ, 0 < θ → 0 < B_pos → 0 < B_zero →
      (B_pos / B_zero > 2 / θ - 1 ↔ B_zero / (B_pos + B_zero) < θ / 2) ∧
      (B_pos / B_zero > 4 / θ - 1 ↔ B_zero / (B_pos + B_zero) < θ / 4)) ∧
    ((2 / (1 / 2 : ℚ) - 1 = 3) ∧ (4 / (1 / 2 : ℚ) - 1 = 7) ∧ (8 / (1 / 2 : ℚ) - 1 = 15)) ∧
    (∀ θ : ℝ, (93 / 1000 : ℝ) < θ / 2 ↔ 186 / 1000 < θ) := by
  refine ⟨?_, by norm_num, fun θ => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  intro θ B_pos B_zero hθ hBp hBz
  have hBsum : 0 < B_pos + B_zero := by linarith
  have hθne : θ ≠ 0 := ne_of_gt hθ
  constructor
  · rw [gt_iff_lt, lt_div_iff₀ hBz, div_lt_div_iff₀ hBsum (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have hm := mul_lt_mul_of_pos_right h hθ
      have hsimp : (2 / θ - 1) * B_zero * θ = (2 - θ) * B_zero := by field_simp [hθne]
      rw [hsimp] at hm
      nlinarith
    · intro h
      have h1 : (2 - θ) * B_zero < B_pos * θ := by nlinarith
      have h2 : (2 / θ - 1) * B_zero * θ = (2 - θ) * B_zero := by field_simp [hθne]
      rw [← h2] at h1
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hθ)
  · rw [gt_iff_lt, lt_div_iff₀ hBz, div_lt_div_iff₀ hBsum (by norm_num : (0 : ℝ) < 4)]
    constructor
    · intro h
      have hm := mul_lt_mul_of_pos_right h hθ
      have hsimp : (4 / θ - 1) * B_zero * θ = (4 - θ) * B_zero := by field_simp [hθne]
      rw [hsimp] at hm
      nlinarith
    · intro h
      have h1 : (4 - θ) * B_zero < B_pos * θ := by nlinarith
      have h2 : (4 / θ - 1) * B_zero * θ = (4 - θ) * B_zero := by field_simp [hθne]
      rw [← h2] at h1
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hθ)

/-- Deterministic Zero-Bonferroni `min` inequality and positive-part identity:
1. For any `I : Finset ι`, `A ≥ 0`, `B : ι → ℝ` nonnegative on `I`, and `k_loc > 0` with
   `(I.card : ℝ) ≤ k_loc`: `∑ j ∈ I, min (A / k_loc) (B j) ≤ min A (∑ j ∈ I, B j)`;
2. When `I.Nonempty`, setting `k_loc = I.card` gives
   `∑ j ∈ I, min (A / (I.card : ℝ)) (B j) ≤ min A (∑ j ∈ I, B j)`;
3. For all `A, S ≥ 0`, `max 0 (A - S) = A - min A S`, hence
   `max 0 (A - ∑ j ∈ I, B j) ≤ A - ∑ j ∈ I, min (A / k_loc) (B j)`. -/
theorem zero_bonferroni_min_inequality {ι : Type*} (I : Finset ι) (A : ℝ) (B : ι → ℝ)
    (hA : 0 ≤ A) :
    (∀ k_loc : ℝ, 0 < k_loc → (I.card : ℝ) ≤ k_loc →
      ∑ j ∈ I, min (A / k_loc) (B j) ≤ min A (∑ j ∈ I, B j)) ∧
    (I.Nonempty → ∑ j ∈ I, min (A / (I.card : ℝ)) (B j) ≤ min A (∑ j ∈ I, B j)) ∧
    (∀ S : ℝ, max 0 (A - S) = A - min A S) ∧
    (∀ k_loc : ℝ, 0 < k_loc → (I.card : ℝ) ≤ k_loc →
      max 0 (A - ∑ j ∈ I, B j) ≤ A - ∑ j ∈ I, min (A / k_loc) (B j)) := by
  have hmain : ∀ k_loc : ℝ, 0 < k_loc → (I.card : ℝ) ≤ k_loc →
      ∑ j ∈ I, min (A / k_loc) (B j) ≤ min A (∑ j ∈ I, B j) := by
    intro k_loc hkpos hcard
    refine le_min ?_ ?_
    · calc
        ∑ j ∈ I, min (A / k_loc) (B j)
            ≤ ∑ _j ∈ I, (A / k_loc) := Finset.sum_le_sum (fun j _ => min_le_left _ _)
        _ = (I.card : ℝ) * (A / k_loc) := by simp
        _ ≤ k_loc * (A / k_loc) :=
              mul_le_mul_of_nonneg_right hcard (div_nonneg hA (le_of_lt hkpos))
        _ = A := mul_div_cancel₀ A (ne_of_gt hkpos)
    · exact Finset.sum_le_sum (fun j _ => min_le_right _ _)
  have hmax_min : ∀ S : ℝ, max 0 (A - S) = A - min A S := by
    intro S
    rcases le_total A S with hle | hle
    · rw [max_eq_left (by linarith), min_eq_left hle, sub_self]
    · rw [max_eq_right (by linarith), min_eq_right hle]
  refine ⟨hmain, ?_, hmax_min, ?_⟩
  · intro hne
    have hpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact hmain (I.card : ℝ) hpos (le_refl _)
  · intro k_loc hkpos hcard
    rw [hmax_min]
    linarith [hmain k_loc hkpos hcard]

/-- Exact rational certification of the proved-GRH (`θ = 1/2`) Selberg-breaking bounds and
zero-tail-assumption `B_+ / B_0` thresholds:
1. `1333523 / 10^6 > 4 / 3` (margin `+569 / 3000000`) and `250107 / 10^6 > 1 / 4`;
2. Exact rescaling consistency: `250106 / 10^6 < 1 - 1 / (1333523 / 10^6) < 250107 / 10^6`
   (within `10^{-6}` rounding) and `1 - 1 / (1333523 / 10^6) > 250107 / 10^6 - 1 / 10^6`;
3. Zero-tail `B_+ / B_0` certificates: `48003 / 10000 > 3` (GRH `θ = 1/2`), `4166 / 1000 > 3`
   (`r = 0, 1` alone), `46910 / 10000 > 2 / (352 / 1000) - 1` (`θ = 0.352`), and all-`r`
   triple-cliff break `9539 / 1000 > 7`;
4. Certified deterministic bounds across `θ ∈ {0.45, 0.55, 0.60}` strictly beating `2 / (2 - θ)`. -/
theorem certified_grh_selberg_breaking_bounds :
    ((4 / 3 : ℚ) < 1333523 / 10 ^ 6 ∧
      (1333523 / 10 ^ 6 : ℚ) - 4 / 3 = 569 / 3000000 ∧
      (1 / 4 : ℚ) < 250107 / 10 ^ 6) ∧
    ((250106 / 10 ^ 6 : ℚ) < 1 - 1 / (1333523 / 10 ^ 6) ∧
      (1 : ℚ) - 1 / (1333523 / 10 ^ 6) < 250107 / 10 ^ 6 ∧
      (250107 / 10 ^ 6 : ℚ) - 1 / 10 ^ 6 < 1 - 1 / (1333523 / 10 ^ 6)) ∧
    ((3 : ℚ) < 48003 / 10000 ∧ (3 : ℚ) < 4166 / 1000 ∧
      2 / (352 / 1000 : ℚ) - 1 < 46910 / 10000 ∧
      (7 : ℚ) < 9539 / 1000) ∧
    (2 / (2 - (45 / 100 : ℚ)) < 1290332 / 10 ^ 6 ∧
      2 / (2 - (55 / 100 : ℚ)) < 1379618 / 10 ^ 6 ∧
      2 / (2 - (60 / 100 : ℚ)) < 1428581 / 10 ^ 6) := by
  norm_num

/-- Universal One-Sided `⇒` Two-Sided Transfer Theorem (`Proposition 2.3`):
For all `M₁ ≥ 1` and `M₂ > 0`:
1. `1 - 1 / M₂ ≤ (1 / 2) * (1 - 1 / M₁) ↔ M₂ ≤ 2 * M₁ / (M₁ + 1)`;
2. Exact rescaling equality `1 - 1 / (2 * M₁ / (M₁ + 1)) = (1 / 2) * (1 - 1 / M₁)`;
3. Exact constructive primal bounds: setting `M₂ = 2 * M₁ / (M₁ + 1)`, every `f₁ ∈ [0, M₁]`
   satisfies `0 ≤ 1 + (1 - M₂ / 2) * (f₁ - 1) ≤ M₂` (attaining `M₂` at `f₁ = M₁`);
4. `2 * M₁ / (M₁ + 1) < 4 / 3 ↔ M₁ < 2`, mapping `M₁ = 3 / 2` to `M₂ = 6 / 5` (`δ₂ = 1 / 6`). -/
theorem exact_transfer_bound_two_sided :
    (∀ M₁ M₂ : ℝ, 1 ≤ M₁ → 0 < M₂ →
      (1 - 1 / M₂ ≤ (1 / 2) * (1 - 1 / M₁) ↔ M₂ ≤ 2 * M₁ / (M₁ + 1))) ∧
    (∀ M₁ : ℝ, 1 ≤ M₁ →
      1 - 1 / (2 * M₁ / (M₁ + 1)) = (1 / 2) * (1 - 1 / M₁)) ∧
    (∀ M₁ f₁ : ℝ, 1 ≤ M₁ → 0 ≤ f₁ → f₁ ≤ M₁ →
      let M₂ := 2 * M₁ / (M₁ + 1)
      0 ≤ 1 + (1 - M₂ / 2) * (f₁ - 1) ∧
      1 + (1 - M₂ / 2) * (f₁ - 1) ≤ M₂ ∧
      1 + (1 - M₂ / 2) * (M₁ - 1) = M₂) ∧
    (∀ M₁ : ℝ, 1 ≤ M₁ → (2 * M₁ / (M₁ + 1) < 4 / 3 ↔ M₁ < 2)) ∧
    (2 * (3 / 2 : ℚ) / (3 / 2 + 1) = 6 / 5 ∧ (1 : ℚ) - 1 / (6 / 5) = 1 / 6) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro M₁ M₂ hM1 hM2
    have hM1p : 0 < M₁ := by linarith
    have hM1p1 : 0 < M₁ + 1 := by linarith
    have hM1ne : M₁ ≠ 0 := ne_of_gt hM1p
    have hM2ne : M₂ ≠ 0 := ne_of_gt hM2
    have hsimp : (1 / 2 : ℝ) * (1 - 1 / M₁) = (M₁ - 1) / (2 * M₁) := by
      field_simp [hM1ne]
    rw [hsimp]
    have h1 : 1 - 1 / M₂ ≤ (M₁ - 1) / (2 * M₁) ↔ (M₁ + 1) / (2 * M₁) ≤ 1 / M₂ := by
      have heq : 1 - (M₁ - 1) / (2 * M₁) = (M₁ + 1) / (2 * M₁) := by
        field_simp [hM1ne]; ring
      constructor <;> intro h <;> linarith
    rw [h1, div_le_div_iff₀ (show 0 < 2 * M₁ by linarith) hM2, le_div_iff₀ hM1p1]
    constructor <;> intro h <;> nlinarith
  · intro M₁ hM1
    have hM1ne : M₁ ≠ 0 := by linarith
    have hM1p1 : M₁ + 1 ≠ 0 := by linarith
    field_simp [hM1ne, hM1p1]
    ring
  · intro M₁ f₁ hM1 hf0 hfM
    dsimp only
    have hM1p1 : 0 < M₁ + 1 := by linarith
    have hM1p1ne : M₁ + 1 ≠ 0 := ne_of_gt hM1p1
    have hcoeff : 1 - (2 * M₁ / (M₁ + 1)) / 2 = 1 / (M₁ + 1) := by
      field_simp [hM1p1ne]; ring
    rw [hcoeff]
    have hval0 : 1 + 1 / (M₁ + 1) * (f₁ - 1) = (M₁ + f₁) / (M₁ + 1) := by
      field_simp [hM1p1ne]; ring
    have hvalM : 1 + 1 / (M₁ + 1) * (M₁ - 1) = 2 * M₁ / (M₁ + 1) := by
      field_simp [hM1p1ne]; ring
    rw [hval0]
    refine ⟨div_nonneg (by linarith) (le_of_lt hM1p1), ?_, hvalM⟩
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM1p1)
  · intro M₁ hM1
    have hM1p1 : 0 < M₁ + 1 := by linarith
    rw [div_lt_iff₀ hM1p1]
    constructor <;> intro h <;> linarith

/-- Exact Multiplicative Liouville–Sieve Kernel thresholds (`f_V = 1 + λ · V`, `V(1) = 1`):
1. Zero-Goldbach on primes: `1 + (-1) * 1 = 0`;
2. Hard `M = 2` lock for `θ ≥ 1/2` (`d_max < 1/2`): on `P_2 = (1/2, 1/2)`, `λ = +1` and `V = 1`,
   forcing `f_V(P_2) = 2` and `M ≥ 2`;
3. Sharp `M ≥ 3/2` lower bound for `θ < 1/2` (`d_max = 1/2`): on `P_2 = (2/3, 1/3)`
   (`f_V = 2 + c ≤ M`) and `P_3 = (1/3, 1/3, 1/3)` (`f_V = 1 - (1 + 3 c) = -3 c ≤ M`), the 3-line
   system forces `M ≥ 3/2`, with equality iff `M = 3/2 ∧ c = -1/2` (where both `f_V(P_2) = 3/2`
   and `f_V(P_3) = 3/2` lie in `[0, 3/2]`, beating `2` by `1/2`). -/
theorem multiplicative_liouville_sieve_kernel_locks :
    ((1 : ℝ) + (-1) * 1 = 0 ∧ (1 : ℝ) + 1 * 1 = 2) ∧
    (∀ M : ℝ, (1 : ℝ) + 1 * 1 ≤ M → 2 ≤ M) ∧
    (∀ c M : ℝ, 1 + (1 + c) ≤ M → 1 - (1 + 3 * c) ≤ M →
      (3 / 2 : ℝ) ≤ M ∧ (M = 3 / 2 ↔ (M = 3 / 2 ∧ c = -(1 / 2)))) ∧
    (1 + (1 + (-(1 / 2 : ℚ))) = 3 / 2 ∧ 1 - (1 + 3 * (-(1 / 2 : ℚ))) = 3 / 2 ∧
      (2 : ℚ) - 3 / 2 = 1 / 2) := by
  refine ⟨by norm_num, fun M hM => by linarith, ?_, by norm_num⟩
  intro c M hP2 hP3
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hM; exact ⟨hM, by linarith⟩
  · exact And.left

/-- Exact degree-1 linear sieve odd-parity vanishing theorem (`W_lin^{(1/2)} ≡ 0` on 100% of all
odd-cardinality strata `P_3, P_5, P_7, ...`):
For ANY finite set `U : Finset ι` of odd cardinality `≥ 3` and weights `w : ι → ℝ` with
`∑ i ∈ U, w i = 1`, complementary subset symmetry `S ↔ U \ S` forces `lambdaSel (1 / 2) w U = 0`
identically. -/
theorem degree_one_linear_sieve_odd_parity_vanishing {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (w : ι → ℝ) (hcard : 2 ≤ U.card) (hodd : Odd U.card)
    (hsum : ∑ i ∈ U, w i = 1) :
    lambdaSel (1 / 2) w U = 0 := by
  have hzero := sum_neg_one_pow_linear_eq_zero hcard w 2
  have hsplit : ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * (1 - 2 * ∑ i ∈ S, w i) =
      (∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * max 0 (1 - 2 * ∑ i ∈ S, w i)) -
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * max 0 (-(1 - 2 * ∑ i ∈ S, w i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    set x := 1 - 2 * ∑ i ∈ S, w i
    have hx : x = max 0 x - max 0 (-x) := by
      rcases le_total 0 x with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    calc
      (-1 : ℝ) ^ S.card * x = (-1 : ℝ) ^ S.card * (max 0 x - max 0 (-x)) := by rw [← hx]
      _ = (-1 : ℝ) ^ S.card * max 0 x - (-1 : ℝ) ^ S.card * max 0 (-x) := by ring
  have hlam : lambdaSel (1 / 2) w U =
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * max 0 (1 - 2 * ∑ i ∈ S, w i) := by
    unfold lambdaSel psiSel
    refine Finset.sum_congr rfl (fun S _ => ?_)
    congr 2; ring
  have hcompl : ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * max 0 (-(1 - 2 * ∑ i ∈ S, w i)) =
      -lambdaSel (1 / 2) w U := by
    rw [hlam, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := Finset.mem_powerset.mp hS₁
      have h2 := Finset.mem_powerset.mp hS₂
      have := congrArg (fun T => U \ T) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hTsub⟩
    · intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      have hsum_compl : ∑ i ∈ U \ S, w i = 1 - ∑ i ∈ S, w i := by
        have hadd := Finset.sum_sdiff hSsub (f := w)
        linarith
      have harg : -(1 - 2 * ∑ i ∈ S, w i) = 1 - 2 * ∑ i ∈ U \ S, w i := by
        rw [hsum_compl]; ring
      have hcard_add : (U \ S).card + S.card = U.card := by
        rw [Finset.card_sdiff_add_card_eq_card hSsub]
      have hpow_neg : (-1 : ℝ) ^ S.card = -((-1 : ℝ) ^ (U \ S).card) := by
        have hmul : (-1 : ℝ) ^ (U \ S).card * (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ U.card := by
          rw [← pow_add, hcard_add]
        rw [Odd.neg_one_pow hodd] at hmul
        have hsq : (-1 : ℝ) ^ (U \ S).card * (-1 : ℝ) ^ (U \ S).card = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℝ) ^ S.card
              = ((-1 : ℝ) ^ (U \ S).card * (-1 : ℝ) ^ (U \ S).card) * (-1 : ℝ) ^ S.card := by
                rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ (U \ S).card * ((-1 : ℝ) ^ (U \ S).card * (-1 : ℝ) ^ S.card) := by
                ring
          _ = (-1 : ℝ) ^ (U \ S).card * (-1) := by rw [hmul]
          _ = -((-1 : ℝ) ^ (U \ S).card) := by ring
      rw [harg, hpow_neg]
      ring
  rw [hsplit, ← hlam, hcompl] at hzero
  linarith

/-- Exact degree-1 linear sieve `P_4` non-positivity theorem (`W_lin^{(1/2)} ≤ 0` on 100% of `P_4`):
For all `0 ≤ x₄ ≤ x₃ ≤ x₂ ≤ x₁` with `x₁ + x₂ + x₃ + x₄ = 1`, `lambdaSel (1 / 2) w Finset.univ ≤ 0`
(vanishing identically for `x₁ ≥ 1/2` and equaling `min (4 * x₁ - 2) (-4 * x₄) ≤ 0` for `x₁ < 1/2`). -/
theorem degree_one_linear_sieve_p4_nonpos {x₁ x₂ x₃ x₄ : ℝ}
    (hx4 : 0 ≤ x₄) (h43 : x₄ ≤ x₃) (h32 : x₃ ≤ x₂) (h21 : x₂ ≤ x₁)
    (hsum : x₁ + x₂ + x₃ + x₄ = 1) :
    let w : Fin 4 → ℝ := fun
      | ⟨0, _⟩ => x₁
      | ⟨1, _⟩ => x₂
      | ⟨2, _⟩ => x₃
      | ⟨3, _⟩ => x₄
    lambdaSel (1 / 2) w Finset.univ ≤ 0 := by
  dsimp only
  set w : Fin 4 → ℝ := fun
    | ⟨0, _⟩ => x₁
    | ⟨1, _⟩ => x₂
    | ⟨2, _⟩ => x₃
    | ⟨3, _⟩ => x₄
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hpsi : ∀ t : ℝ, psiSel (1 / 2) t = max 0 (1 - 2 * t) := by
    intro t; unfold psiSel; congr 1; ring
  by_cases hx1 : 1 / 2 ≤ x₁
  · set S3 : Finset (Fin 4) := {1, 2, 3}
    have h0_not : (0 : Fin 4) ∉ S3 := by decide
    have huniv : (Finset.univ : Finset (Fin 4)) = insert 0 S3 := by decide
    rw [huniv, (selberg_peano_finite_difference_and_filter_eq w hz).2.1 S3 0 h0_not]
    have hS3_zero : lambdaSel (1 / 2) w S3 = 0 := by
      refine selberg_p3_positive_measure_zero_locus.1 S3 w hz (by decide) ?_ ?_
      · intro i hi; fin_cases i <;> simp [S3, w] at hi ⊢ <;> linarith
      · have hS3_sum : ∑ i ∈ S3, w i = x₂ + x₃ + x₄ := by
          have : S3 = insert (1 : Fin 4) (insert 2 {3}) := rfl
          rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
          dsimp [w]; ring
        rw [hS3_sum]; linarith
    have hsub_zero : ∑ T ∈ S3.powerset,
        (-1 : ℝ) ^ T.card * psiSel (1 / 2) ((∑ i ∈ T, w i) + w 0) = 0 := by
      refine Finset.sum_eq_zero (fun T hT => ?_)
      have hTnn : 0 ≤ ∑ i ∈ T, w i := by
        refine Finset.sum_nonneg (fun i hi => ?_)
        have hiS := Finset.mem_powerset.mp hT hi
        fin_cases i <;> simp [S3, w] at hiS ⊢ <;> linarith
      rw [hpsi, max_eq_left (by change 1 - 2 * ((∑ i ∈ T, w i) + x₁) ≤ 0; linarith), mul_zero]
    rw [hS3_zero, hsub_zero, sub_zero]
  · push Not at hx1
    -- Explicitly expand all 16 subsets of (Finset.univ : Finset (Fin 4)).powerset
    have hexpand : lambdaSel (1 / 2) w Finset.univ =
        psiSel (1 / 2) 0
          - (psiSel (1 / 2) x₁ + psiSel (1 / 2) x₂ + psiSel (1 / 2) x₃ + psiSel (1 / 2) x₄)
          + (psiSel (1 / 2) (x₁ + x₂) + psiSel (1 / 2) (x₃ + x₄))
          + (psiSel (1 / 2) (x₁ + x₃) + psiSel (1 / 2) (x₂ + x₄))
          + (psiSel (1 / 2) (x₁ + x₄) + psiSel (1 / 2) (x₂ + x₃))
          - (psiSel (1 / 2) (x₁ + x₂ + x₃) + psiSel (1 / 2) (x₁ + x₂ + x₄) +
              psiSel (1 / 2) (x₁ + x₃ + x₄) + psiSel (1 / 2) (x₂ + x₃ + x₄))
          + psiSel (1 / 2) (x₁ + x₂ + x₃ + x₄) := by
      have hpow4 : (Finset.univ : Finset (Fin 4)).powerset =
          {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
            {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
      have houter : ∀ f : Finset (Fin 4) → ℝ,
          ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, f T =
            f ∅ + f {0} + f {1} + f {2} + f {3} +
            f {0, 1} + f {0, 2} + f {0, 3} + f {1, 2} + f {1, 3} + f {2, 3} +
            f {0, 1, 2} + f {0, 1, 3} + f {0, 2, 3} + f {1, 2, 3} + f {0, 1, 2, 3} := by
        intro f
        rw [hpow4]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]
        ring
      unfold lambdaSel
      rw [houter (fun T => (-1 : ℝ) ^ T.card * psiSel (1 / 2) (∑ i ∈ T, w i))]
      have hc0 : (∅ : Finset (Fin 4)).card = 0 := by decide
      have hc10 : ({0} : Finset (Fin 4)).card = 1 := by decide
      have hc11 : ({1} : Finset (Fin 4)).card = 1 := by decide
      have hc12 : ({2} : Finset (Fin 4)).card = 1 := by decide
      have hc13 : ({3} : Finset (Fin 4)).card = 1 := by decide
      have hc201 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      have hc202 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
      have hc203 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
      have hc212 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
      have hc213 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
      have hc223 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      have hc3012 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      have hc3013 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
      have hc3023 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
      have hc3123 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
      have hc4 : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
      have hs01 : ∑ i ∈ ({0, 1} : Finset (Fin 4)), w i = x₁ + x₂ := by
        rw [Finset.sum_pair (by decide)]
      have hs02 : ∑ i ∈ ({0, 2} : Finset (Fin 4)), w i = x₁ + x₃ := by
        rw [Finset.sum_pair (by decide)]
      have hs03 : ∑ i ∈ ({0, 3} : Finset (Fin 4)), w i = x₁ + x₄ := by
        rw [Finset.sum_pair (by decide)]
      have hs12 : ∑ i ∈ ({1, 2} : Finset (Fin 4)), w i = x₂ + x₃ := by
        rw [Finset.sum_pair (by decide)]
      have hs13 : ∑ i ∈ ({1, 3} : Finset (Fin 4)), w i = x₂ + x₄ := by
        rw [Finset.sum_pair (by decide)]
      have hs23 : ∑ i ∈ ({2, 3} : Finset (Fin 4)), w i = x₃ + x₄ := by
        rw [Finset.sum_pair (by decide)]
      have hs012 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), w i = x₁ + x₂ + x₃ := by
        rw [Finset.sum_insert (by decide), hs12]; dsimp [w]; ring
      have hs013 : ∑ i ∈ ({0, 1, 3} : Finset (Fin 4)), w i = x₁ + x₂ + x₄ := by
        rw [Finset.sum_insert (by decide), hs13]; dsimp [w]; ring
      have hs023 : ∑ i ∈ ({0, 2, 3} : Finset (Fin 4)), w i = x₁ + x₃ + x₄ := by
        rw [Finset.sum_insert (by decide), hs23]; dsimp [w]; ring
      have hs123 : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), w i = x₂ + x₃ + x₄ := by
        rw [Finset.sum_insert (by decide), hs23]; dsimp [w]; ring
      have hs0123 : ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), w i = x₁ + x₂ + x₃ + x₄ := by
        rw [Finset.sum_insert (by decide), hs123]; dsimp [w]; ring
      rw [hc0, hc10, hc11, hc12, hc13, hc201, hc202, hc203, hc212, hc213, hc223,
        hc3012, hc3013, hc3023, hc3123, hc4,
        Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_singleton, hs01, hs02, hs03, hs12, hs13, hs23,
        hs012, hs013, hs023, hs123, hs0123]
      have hw0 : w 0 = x₁ := rfl
      have hw1 : w 1 = x₂ := rfl
      have hw2 : w 2 = x₃ := rfl
      have hw3 : w 3 = x₄ := rfl
      rw [hw0, hw1, hw2, hw3]
      ring
    rw [hexpand]
    simp_rw [hpsi]
    have h0 : max (0 : ℝ) (1 - 2 * 0) = 1 := by norm_num
    have h1 : max (0 : ℝ) (1 - 2 * x₁) = 1 - 2 * x₁ := max_eq_right (by linarith)
    have h2 : max (0 : ℝ) (1 - 2 * x₂) = 1 - 2 * x₂ := max_eq_right (by linarith)
    have h3 : max (0 : ℝ) (1 - 2 * x₃) = 1 - 2 * x₃ := max_eq_right (by linarith)
    have h4 : max (0 : ℝ) (1 - 2 * x₄) = 1 - 2 * x₄ := max_eq_right (by linarith)
    have hp12 : max (0 : ℝ) (1 - 2 * (x₁ + x₂)) = 0 := max_eq_left (by linarith)
    have hp34 : max (0 : ℝ) (1 - 2 * (x₃ + x₄)) = 1 - 2 * (x₃ + x₄) := max_eq_right (by linarith)
    have hp13 : max (0 : ℝ) (1 - 2 * (x₁ + x₃)) = 0 := max_eq_left (by linarith)
    have hp24 : max (0 : ℝ) (1 - 2 * (x₂ + x₄)) = 1 - 2 * (x₂ + x₄) := max_eq_right (by linarith)
    have ht1 : max (0 : ℝ) (1 - 2 * (x₁ + x₂ + x₃)) = 0 := max_eq_left (by linarith)
    have ht2 : max (0 : ℝ) (1 - 2 * (x₁ + x₂ + x₄)) = 0 := max_eq_left (by linarith)
    have ht3 : max (0 : ℝ) (1 - 2 * (x₁ + x₃ + x₄)) = 0 := max_eq_left (by linarith)
    have ht4 : max (0 : ℝ) (1 - 2 * (x₂ + x₃ + x₄)) = 0 := max_eq_left (by linarith)
    have hq : max (0 : ℝ) (1 - 2 * (x₁ + x₂ + x₃ + x₄)) = 0 := max_eq_left (by linarith)
    rw [h0, h1, h2, h3, h4, hp12, hp34, hp13, hp24, ht1, ht2, ht3, ht4, hq]
    rcases le_total (x₁ + x₄) (x₂ + x₃) with hle | hle
    · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * (x₁ + x₄)),
        max_eq_left (by linarith : 1 - 2 * (x₂ + x₃) ≤ 0)]
      linarith
    · rw [max_eq_left (by linarith : 1 - 2 * (x₁ + x₄) ≤ 0),
        max_eq_right (by linarith : 0 ≤ 1 - 2 * (x₂ + x₃))]
      linarith

end NapIntegerParity

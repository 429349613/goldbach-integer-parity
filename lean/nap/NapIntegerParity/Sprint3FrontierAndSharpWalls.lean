import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NapIntegerParity.ZZExhaustionAndParityLoc
import NapIntegerParity.Sprint2Sp33AndSieveBounds

/-!
# Deep Analytic Frontier, Post-RH/GRH Spectral Obstructions, and `H_D^perp` Sharpenings

Author: `nap`

Contents:
1. Section 1 (`SP-33` Analytic Frontier & Higher-Rank `GL_3` / `GL_4` Voronoi Walls):
   - Unconditional zero-Kim–Sarnak dual window `W_HDI4_AFE_dual`: Voronoi `L^2`-norm
     preservation, exact threshold `(2*(u + v) - 1) / 3 > 1/4 ↔ u + v > 7/8` (reaching `1/3`
     at `(1/2, 1/2)`), strict containment of `{u + v > 7/8}` inside `OmegaHdi4AfeHalf`, and
     exact conductor ordering showing it misses `100%` of the `37/49280` sliver `Δ`
     (`u + v ≤ 17/20 < 7/8`) and `(3/7, 3/7)` (`6/7 < 7/8`).
   - Exact `37/49280` sliver shoelace area (`13/924 - 179/13440 = 37/49280`), conditional
     `L^5` (`82417/6106380`, `> 2375/10000` of `Δ`) and `L^6` (`431/31668`, `> 3881/10000`
     of `Δ`) polygons, subconvexity / moment thresholds (`3/20 > 1/12`, `1/10 < 7/64`,
     `1/5 < 1/3`, `(4, 2, 4)` miss `1/1344 > 0`), Vaughan `U_V + V_V = L_2`, and the exact
     `3 * (1 - v) + (3 * v - 1) = 2` collision identity linking `GL_3` Voronoi to `W_4`.
   - Exact `GL_3` Voronoi fixed-shift `τ_3` ceilings (`12/23`, `8/15`), diagonal `(3/7, 3/7)`
     deficits (`8/161`, `4/105`, `5/119`, and triple `+1/7` wall), shifted `τ_3 ⋆ τ_3` DFI
     `δ`-method optimization (`3 - 7*α/2 ≥ 5/4`, `+1/4` deficit, `GL_3 × GL_2` deficits
     `+2/7` and `+1/7`), complete 5-dimension Wing `(1/3, 1/2)` fixed-shift `τ_4` deficits
     (`k = 0..4`, including KMS `2r`-th moment `1/(12*r) + (1 + 1/(2*r)) * η > η`), and
     finite-field KMS zero-collision multiplicity `r(u, v) ≤ 2`.
2. Section 2 (Post-RH/GRH Explicit-Formula & `Δ = 1/4` Beurling–Selberg / Nyquist Walls):
   - Exact Hermitian mod-`N` Parseval algebra (`G = E_0 + E_even - E_odd ↔ E_odd - E_even = E_0 - G`,
     universal odd-over-even excess when `G < E_0`), finite-family signed-energy split,
     Hadamard diagonal/off-diagonal balance, and GUE `|α| ≥ 1` form-factor vanishing.
   - Exact `Δ = 1/4` Nyquist / Poisson alternating-sum collapse (`E + O = 2 * O ≤ 0` for
     point-minorants) and nonnegative kernel `≥ 50%` neighbor leakage, in both finite
     `Finset ℤ` and general real-algebraic forms, plus exact Plancherel `L^2` perturbation
     identities for `A_del` and `neg-tilt-prime`.
3. Section 3 (Exact `H_D^perp` Fourier, Bilinear & `IP-30` / `IP-31` Sharpenings):
   - Exact 6-term circle cancellation budget and pointwise Pythagorean orthogonality on `ℂ`
     (`‖z_1 + z_2‖^2 = x^2 + y^2`, `Re(z_1 * conj z_2) = 0`, `z_2^2 = -y^2 ≤ 0`, unimodular
     twist invariance), plus exact `neg-tilt-prime` Fourier decomposition.
   - Exact shifted-composite bilinear zero-error identity on `A_del ⊆ P` for arbitrary weights
     on `m, n > 1`, unshifted prime bilinear vanishing, and exact `(1 + ε)` upper-half
     shifted-composite scaling for uniform `neg-tilt-prime`.
   - Exact `A_del` mirror-character pigeonhole lower bound over `ℓ - 2` non-principal
     characters, upper-half Selberg–Hölder phase transition (`2 / (2 - θ) > 4 / (4 - θ)` for
     all `0 < θ < 2`; `4/3 > 8/7` at GRH `θ = 1/2`, `2 > 4/3` at EH `θ = 1`), general
     weighted `L^∞` Hölder bound without nonnegativity, Boolean sub-prime density cliff
     (`D_del ≥ (θ / 4) * π_N`, `≥ π_N / 8` at `θ = 1/2`), exact reflection-graph edge-noise
     and Dirichlet energy tautologies, and the minimal `H_D^perp` anti-coherence threshold.
-/

namespace NapIntegerParity

open scoped BigOperators

/-! ## Section 1: `W_HDI4_AFE_dual`, `37/49280` Sliver Sharpness & Higher-Rank Voronoi Walls -/

/-- Dual `(2, 4, 4)` zero-Kim–Sarnak exponent `Exp_{HDI4}^{AFE, dual}(u, v, r₂)` obtained via
`GL_2` Voronoi summation at cusp `1 / c₂'` on `A_g(c₂')`. -/
def expHdi4AfeDual (u v r₂ : ℚ) : ℚ :=
  (-(u + v) / 2 + 3 / 2 * r₂) + max 0 (1 / 4 - r₂) + (1 - u - v) / 2

/-- Half-square (`u ≤ v`) remaining sliver `Δ = Ω_ceil \ Ω_AFE` of symmetrized area `37/49280`. -/
def SliverDeltaHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧
    3 * u + 2 * v > 2 ∧ 2 * u + 5 * v > 3 ∧ u + 3 * v ≤ 7 / 4 ∧ 2 * u + v ≤ 5 / 4

/-- Exact 4 vertices of the half-square sliver `Δ` (`u ≤ v`, counter-clockwise). -/
def vertsSliverHalf : List (ℚ × ℚ) :=
  [(5 / 14, 13 / 28), (4 / 11, 5 / 11), (13 / 32, 7 / 16), (2 / 5, 9 / 20)]

/-- Exact 6 half-square (`u ≤ v`) vertices of the conditional `L^5` Lindelöf polygon
(`U₁ = min((u + v + 4) / 19, u)`). -/
def vertsCondL5Half : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (24 / 67, 31 / 67),
   (39 / 98, 22 / 49), (25 / 62, 68 / 155), (3 / 7, 3 / 7)]

/-- Exact 6 half-square (`u ≤ v`) vertices of the conditional `L^6` Lindelöf polygon
(`U₁ = min((u + v + 2) / 11, u)`). -/
def vertsCondL6Half : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (14 / 39, 6 / 13),
   (23 / 58, 13 / 29), (73 / 182, 40 / 91), (3 / 7, 3 / 7)]

/-- Exact `W_HDI4_AFE_dual` characterization: `GL_2` Voronoi `L^2`-norm preservation in `log_X`,
dual exponent simplification `3/2 * (r₂ - (2*(u + v) - 1)/3)` for `r₂ ≥ 1/4`, exact threshold
`(2*(u + v) - 1) / 3 > 1/4 ↔ u + v > 7/8` (reaching `1/3` at `(1/2, 1/2)`), and exact
primal-vs-conductor-vs-dual ordering at `r₂ = 1/4`. -/
theorem hdi4_afe_dual_window_threshold (u v r₂ : ℚ) :
    (let D := u + v + r₂ - 1
     let Nν := D + r₂
     let Nν_star := 2 * r₂ - D
     (Nν - 3 / 2 * r₂) + (D + Nν_star) / 2 = D + r₂ / 2) ∧
    (1 / 4 ≤ r₂ →
      expHdi4AfeDual u v r₂ = 3 / 2 * (r₂ - (2 * (u + v) - 1) / 3) ∧
      (expHdi4AfeDual u v r₂ < 0 ↔ r₂ < (2 * (u + v) - 1) / 3)) ∧
    ((2 * (u + v) - 1) / 3 > 1 / 4 ↔ u + v > 7 / 8) ∧
    ((2 * ((1 / 2 : ℚ) + 1 / 2) - 1) / 3 = 1 / 3) ∧
    (u + v < 7 / 8 ↔ (u + v - 1 / 2 < 3 / 8 ∧ 3 / 8 < 5 / 4 - (u + v))) := by
  refine ⟨by ring, ?_, ?_, by norm_num, ?_⟩
  · intro hr
    have hmax : max (0 : ℚ) (1 / 4 - r₂) = 0 := max_eq_left (by linarith)
    have heq : expHdi4AfeDual u v r₂ = 3 / 2 * (r₂ - (2 * (u + v) - 1) / 3) := by
      unfold expHdi4AfeDual
      rw [hmax]
      ring
    exact ⟨heq, by rw [heq]; constructor <;> intro h <;> linarith⟩
  · constructor <;> intro h <;> linarith
  · constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, _⟩; linarith

/-- Every half-square point `(u, v)` (`u ≤ v < 1/2`) in the upper triangle `u + v > 7/8` where
`W_HDI4_AFE_dual` beats `1/4` already lies strictly inside both the 6-branch and 10-branch
zero-KS `W_HDI4_AFE` record regions (`179/13440`). -/
theorem hdi4_afe_dual_upper_triangle_in_record {u v : ℚ}
    (huv : u ≤ v) (hv : v < 1 / 2) (hsum : 7 / 8 < u + v) :
    OmegaHdi4Afe5bHalf u v ∧ OmegaHdi4AfeCompHalf u v ∧ OmegaHdi4AfeHalf u v := by
  have h5b : OmegaHdi4Afe5bHalf u v :=
    ⟨by linarith, huv, hv, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hcomp : OmegaHdi4AfeCompHalf u v :=
    ⟨by linarith, huv, hv, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨h5b, hcomp, Or.inl h5b⟩

/-- On `100%` of the `37/49280` sliver `Δ`, we have `u + v ≤ 17/20 < 7/8` (so
`W_HDI4_AFE_dual` misses `1/4` everywhere on `Δ`), both `W_4(q)` and `W_6(C)` are identically
empty (`2u + 3v ≤ 43/20 < 13/6`), `1 - v > 15/28`, and at `(3/7, 3/7)` we have
`3/7 + 3/7 = 6/7 < 7/8` with dual ceiling `5/21 < 1/4`. -/
theorem sliver_delta_upper_bounds_and_dual_miss {u v : ℚ} (h : SliverDeltaHalf u v) :
    (u + v ≤ 17 / 20) ∧
    (u + v < 7 / 8 ∧ (2 * (u + v) - 1) / 3 < 1 / 4) ∧
    (3 * u - 1 ≤ 3 / 2 - u - 2 * v) ∧
    (2 * u + 3 * v ≤ 43 / 20 ∧ 2 * u + 3 * v < 13 / 6) ∧
    (15 / 28 < 1 - v) ∧
    ((3 / 7 : ℚ) + 3 / 7 = 6 / 7 ∧ (6 / 7 : ℚ) < 7 / 8 ∧
      (2 * ((3 / 7 : ℚ) + 3 / 7) - 1) / 3 = 5 / 21 ∧ (5 / 21 : ℚ) < 1 / 4) := by
  rcases h with ⟨_, _, _, h32, _, hu3v, h2uv⟩
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith,
    ⟨by linarith, by linarith⟩, by linarith, by norm_num⟩

/-- Exact `37/49280` sliver area identity (`13/924 - 179/13440 = 37/49280`), exact 4-vertex
shoelace evaluation `2 * polyArea vertsSliverHalf = 37/49280`, and exact defining boundary
equalities for all 4 vertices `P₁ = (5/14, 13/28)`, `P₂ = (4/11, 5/11)`,
`P₃ = (13/32, 7/16)`, and `P₄ = (2/5, 9/20)`. -/
theorem sliver_area_and_vertices_exact :
    (2 * polyArea vertsSliverHalf = 37 / 49280) ∧
    ((13 / 924 : ℚ) - 179 / 13440 = 37 / 49280) ∧
    (3 * (5 / 14 : ℚ) + 2 * (13 / 28) = 2 ∧ (5 / 14 : ℚ) + 3 * (13 / 28) = 7 / 4) ∧
    (3 * (4 / 11 : ℚ) + 2 * (5 / 11) = 2 ∧ 2 * (4 / 11 : ℚ) + 5 * (5 / 11) = 3) ∧
    (2 * (13 / 32 : ℚ) + 5 * (7 / 16) = 3 ∧ 2 * (13 / 32 : ℚ) + (7 / 16) = 5 / 4) ∧
    ((2 / 5 : ℚ) + 3 * (9 / 20) = 7 / 4 ∧ 2 * (2 / 5 : ℚ) + (9 / 20) = 5 / 4) := by
  norm_num [polyArea, vertsSliverHalf, shoelaceAux]

/-- Exact shoelace areas, interior boundary equalities, and sliver recovery fractions for the
conditional `L^5` (`82417/6106380`, `> 2375/10000` of `Δ`) and `L^6` (`431/31668`,
`> 3881/10000` of `Δ`) Lindelöf benchmark polygons. -/
theorem cond_L5_L6_polygons_and_sliver_fractions :
    (2 * polyArea vertsCondL5Half = 82417 / 6106380) ∧
    (2 * polyArea vertsCondL6Half = 431 / 31668) ∧
    ((179 / 13440 : ℚ) < 82417 / 6106380 ∧
      (82417 / 6106380 : ℚ) < 431 / 31668 ∧
      (431 / 31668 : ℚ) < 13 / 924) ∧
    ((82417 / 6106380 - 179 / 13440 : ℚ) / (37 / 49280) = 127831 / 537943 ∧
      (2375 / 10000 : ℚ) < 127831 / 537943) ∧
    ((431 / 31668 - 179 / 13440 : ℚ) / (37 / 49280) = 16247 / 41847 ∧
      (3881 / 10000 : ℚ) < 16247 / 41847) ∧
    -- Defining interior boundary lines for conditional L^5 (`10u + 29v = 17`, `78u + 40v = 49`)
    (3 * (24 / 67 : ℚ) + 2 * (31 / 67) = 2 ∧ 10 * (24 / 67 : ℚ) + 29 * (31 / 67) = 17 ∧
      10 * (39 / 98 : ℚ) + 29 * (22 / 49) = 17 ∧ 78 * (39 / 98 : ℚ) + 40 * (22 / 49) = 49 ∧
      78 * (25 / 62 : ℚ) + 40 * (68 / 155) = 49 ∧ 2 * (25 / 62 : ℚ) + 5 * (68 / 155) = 3) ∧
    -- Defining interior boundary lines for conditional L^6 (`6u + 17v = 10`, `46u + 24v = 29`)
    (3 * (14 / 39 : ℚ) + 2 * (6 / 13) = 2 ∧ 6 * (14 / 39 : ℚ) + 17 * (6 / 13) = 10 ∧
      6 * (23 / 58 : ℚ) + 17 * (13 / 29) = 10 ∧ 46 * (23 / 58 : ℚ) + 24 * (13 / 29) = 29 ∧
      46 * (73 / 182 : ℚ) + 24 * (40 / 91) = 29 ∧ 2 * (73 / 182 : ℚ) + 5 * (40 / 91) = 3) := by
  norm_num [polyArea, vertsCondL5Half, vertsCondL6Half, shoelaceAux]

/-- Exact subconvexity and higher-moment thresholds on `Δ` (`u + v ≤ 17/20`) and `(3/7, 3/7)`:
`(2, 2, ∞)` requires `δ_sub ≥ 3/20 > 1/12` (Weyl); `(2, 10/3, 5)` requires `α_5 ≤ 1/10 < 7/64`
(Kim–Sarnak); `(2, 3, 6)` requires `α_6 ≤ 1/5 < 1/3` (Weyl) `< 3/8` (Burgess); and `(4, 2, 4)`
misses both `Δ` (`u + v < 55/64`) and `(3/7, 3/7)` by exact `1/1344 > 0`. -/
theorem subconvexity_and_moment_thresholds_on_sliver {u v : ℚ} (huv : u + v ≤ 17 / 20) :
    ((3 / 20 : ℚ) ≤ 1 - (u + v) ∧ (1 / 12 : ℚ) < 3 / 20) ∧
    ((u + v) - 3 / 4 ≤ 1 / 10 ∧ (1 / 10 : ℚ) < 7 / 64) ∧
    (2 * (u + v) - 3 / 2 ≤ 1 / 5 ∧ (1 / 5 : ℚ) < 1 / 3 ∧ (1 / 3 : ℚ) < 3 / 8) ∧
    (u + v < 55 / 64) ∧
    -- Diagonal (3/7, 3/7) exact thresholds and (4, 2, 4) miss 1/1344 > 0
    ((1 : ℚ) - 6 / 7 = 1 / 7 ∧ (1 / 12 : ℚ) < 1 / 7 ∧
      (6 / 7 : ℚ) - 3 / 4 = 3 / 28 ∧ (3 / 28 : ℚ) < 7 / 64 ∧
      2 * (6 / 7 : ℚ) - 3 / 2 = 3 / 14 ∧ (3 / 14 : ℚ) < 1 / 3 ∧
      (1 / 4 : ℚ) - (6 / 7 - 7 / 64) / 3 = 1 / 1344 ∧ (0 : ℚ) < 1 / 1344) := by
  refine ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩,
    ⟨by linarith, by norm_num, by norm_num⟩, by linarith, by norm_num⟩

/-- Exact sliver algebraic identities and Type-I analytic deficits:
1. Vaughan identity `U_V + V_V = L_2` (`(1 - u - v) + ((1 - u) - 2*(1/4)) = 3/2 - 2u - v`),
2. Exact `GL_3` Voronoi + FKM Type II collision with `W_4`: `3 * (1 - v) + (3 * v - 1) = 2`,
3. Primal `(2, 4, 4)` ceiling lock even under full Linnik–Selberg `M_2 ≡ 1`:
   `(-(u + v)/2 + 3*r₂/2) + (u + v + r₂ - 1)/2 = 2*r₂ - 1/2`,
4. Exact Bettin–Chandee (`57/560`, `3/22`), bilateral `thm:DI12` (`-57/224`, `-1/28`, `-93/352`,
   `-1/22`), and Lichtman `Prop 5.2` (`-1/28`, `-1/22`) deficits at `P₁` and `P₂`. -/
theorem sliver_vaughan_and_gl3_w4_collision (u v r₂ : ℚ) :
    ((1 - u - v) + ((1 - u) - 2 * (1 / 4 : ℚ)) = 3 / 2 - 2 * u - v) ∧
    (3 * (1 - v) + (3 * v - 1) = 2) ∧
    ((-(u + v) / 2 + 3 / 2 * r₂) + (u + v + r₂ - 1) / 2 = 2 * r₂ - 1 / 2) ∧
    ((2 * r₂ - 1 / 2 < 0) ↔ r₂ < 1 / 4) ∧
    -- Bettin-Chandee Type-I deficits at P_1 and P_2
    ((17 / 20 : ℚ) * (9 / 7) + (1 / 4) * (17 / 28) - 8 / 7 = 57 / 560 ∧ (0 : ℚ) < 57 / 560) ∧
    ((17 / 20 : ℚ) * (15 / 11) + (1 / 4) * (7 / 11) - 13 / 11 = 3 / 22 ∧ (0 : ℚ) < 3 / 22) ∧
    -- Bilateral thm:DI12 (KS and Ramanujan) and Lichtman Prop 5.2 at P_1 and P_2
    (wwDi12 (5 / 14) (13 / 28) (15 / 56) (1 / 4) (5 / 28) (7 / 32) = -57 / 224 ∧
      wwDi12 (5 / 14) (13 / 28) (15 / 56) (1 / 4) (5 / 28) 0 = -1 / 28) ∧
    (wwDi12 (4 / 11) (5 / 11) (3 / 11) (1 / 4) (2 / 11) (7 / 32) = -93 / 352 ∧
      wwDi12 (4 / 11) (5 / 11) (3 / 11) (1 / 4) (2 / 11) 0 = -1 / 22) ∧
    (max (max (prop52Gap (1 / 4) (15 / 56) (15 / 56) 0 (7 / 32))
              (prop52Gap (1 / 4) (15 / 56) 0 (15 / 56) (7 / 32)))
         (prop52Gap (1 / 4) 0 (15 / 56) (15 / 56) (7 / 32)) = -1 / 28 ∧
      max (max (prop52Gap (1 / 4) (3 / 11) (3 / 11) 0 (7 / 32))
               (prop52Gap (1 / 4) (3 / 11) 0 (3 / 11) (7 / 32)))
          (prop52Gap (1 / 4) 0 (3 / 11) (3 / 11) (7 / 32)) = -1 / 22) := by
  refine ⟨by ring, by ring, by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
    by norm_num, by norm_num, by norm_num [wwDi12, wwDi12One], by norm_num [wwDi12, wwDi12One],
    by norm_num [prop52Gap]⟩

/-- Exact `GL_3` Voronoi fixed-shift `τ_3` ceilings:
1. Intersecting Bounds I–III (`ν₁ = 1 - 3/2 * θ`, `ν₃ = 2 - 3 * θ`, `ν₁ + ν₂ + ν₃ = 1`,
   `4 * θ = 1 + ν₁ + 2 * ν₃`) uniquely yields FKM15's `θ = 12/23 = 1/2 + 1/46` at
   `(5/23, 8/23, 10/23)`;
2. At balanced `(1/3, 1/3, 1/3)`, Bound II (`5/2 * θ - 1 < 1/3 < 2 - 3 * θ`) holds iff
   `θ < 8/15 = 1/2 + 1/30` (strictly exceeding `12/23` and `21/41`). -/
theorem gl3_voronoi_fkm15_and_balanced_tau3_ceilings (θ ν₁ ν₂ ν₃ : ℚ) :
    ((ν₁ = 1 - 3 / 2 * θ ∧ ν₃ = 2 - 3 * θ ∧ ν₁ + ν₂ + ν₃ = 1 ∧ 4 * θ = 1 + ν₁ + 2 * ν₃) ↔
      (θ = 12 / 23 ∧ ν₁ = 5 / 23 ∧ ν₂ = 8 / 23 ∧ ν₃ = 10 / 23)) ∧
    (((5 / 2 * θ - 1 < 1 / 3) ∧ (1 / 3 < 2 - 3 * θ)) ↔ θ < 8 / 15) ∧
    ((12 / 23 : ℚ) = 1 / 2 + 1 / 46 ∧ (8 / 15 : ℚ) = 1 / 2 + 1 / 30 ∧
      (21 / 41 : ℚ) < 12 / 23 ∧ (12 / 23 : ℚ) < 8 / 15) := by
  refine ⟨?_, ?_, by norm_num⟩
  · constructor
    · rintro ⟨h1, h3, hsum, h4⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
  · constructor
    · rintro ⟨h1, _⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩

/-- Exact `GL_3` Voronoi fixed-shift `τ_3` deficits at diagonal `(3/7, 3/7)` (`θ = 4/7`,
`ν = (2/7, 2/7, 3/7)`): `4/7 - 12/23 = 8/161 > 0`, `4/7 - 8/15 = 4/105 > 0`,
`4/7 - 9/17 = 5/119 > 0`, and the exact triple `+1/7` wall across Bounds I, II, and III. -/
theorem gl3_voronoi_fixed_shift_tau3_deficits_at_three_sevenths :
    ((4 / 7 : ℚ) - 12 / 23 = 8 / 161 ∧ (0 : ℚ) < 8 / 161) ∧
    ((4 / 7 : ℚ) - 8 / 15 = 4 / 105 ∧ (0 : ℚ) < 4 / 105) ∧
    ((4 / 7 : ℚ) - 9 / 17 = 5 / 119 ∧ (0 : ℚ) < 5 / 119) ∧
    -- Bound I (2D Poisson + Weil)
    ((2 / 7 : ℚ) + (3 / 2) * (4 / 7) - 1 = 1 / 7) ∧
    -- Bound II (GL_3 Voronoi + FKM Type II)
    (max (3 * (4 / 7 : ℚ) + 3 / 7 - 2) ((5 / 2) * (4 / 7 : ℚ) - (1 + 3 / 7)) = 1 / 7) ∧
    -- Bound III (1D Poisson + 4th-moment reciprocal energy)
    (4 * (4 / 7 : ℚ) - (1 + 2 / 7 + 2 * (3 / 7)) = 1 / 7) := by
  norm_num

/-- Exact shifted `τ_3 ⋆ τ_3` DFI `δ`-method optimization and asymmetric `GL_3 × GL_2` deficits
at `(3/7, 3/7)`:
1. For every `α ≤ 1/2`, the double `GL_3` Voronoi exponent `-2α + α + (3 - 3α) + α/2 = 3 - 7α/2`
   satisfies `5/4 ≤ 3 - 7α/2` with equality iff `α = 1/2` (exact deficit `+1/4 > 0`), hitting
   the exact Cauchy–Schwarz floor `1` (`0` saving) and self-duality `2α - M* = M* = 1/2`;
2. Asymmetric `GL_3 × GL_2` Voronoi hits `9/7` (`+2/7` deficit, and `+1/7` even with full
   `√n_1` cancellation). -/
theorem shifted_tau3_star_tau3_dfi_delta_wall {α : ℚ} (hα : α ≤ 1 / 2) :
    (-2 * α + α + (3 - 3 * α) + α / 2 = 3 - 7 * α / 2) ∧
    ((5 / 4 : ℚ) ≤ 3 - 7 * α / 2) ∧
    (3 - 7 * α / 2 = 5 / 4 ↔ α = 1 / 2) ∧
    ((5 / 4 : ℚ) - 1 = 1 / 4 ∧ (0 : ℚ) < 1 / 4) ∧
    (2 - 3 * (1 / 2 : ℚ) = 1 / 2 ∧ (5 / 4 : ℚ) - (1 / 2) / 2 = 1 ∧
      2 * (1 / 2 : ℚ) - 1 / 2 = 1 / 2) ∧
    -- Asymmetric GL_3 x GL_2 Voronoi deficits at (3/7, 3/7)
    ((9 / 7 : ℚ) - 1 = 2 / 7 ∧ (0 : ℚ) < 2 / 7 ∧
      ((2 / 7 : ℚ) / 2 + 1) - 1 = 1 / 7 ∧ (0 : ℚ) < 1 / 7) := by
  refine ⟨by ring, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact Wing `(1/3, 1/2)` fixed-shift `τ_4` deficits in dimensions `k = 0` and `k = 1`
for every `η > 0` (`N₁ = N₂ = 1/6`, `N₃ = N₄ = 1/3`, `q = 1/2 + η`):
- `k = 0`: `η > 0` (even under full GRH / Lindelöf),
- `k = 1` Weil: `1/8 + 5*η/4 > 1/8`,
- `k = 1` `L^4` reciprocal energy: `1/24 + 3*η/4 > 1/24` (and `η > 0` even for magic diagonal). -/
theorem wing_tau4_k0_k1_deficits {η : ℚ} (hη : 0 < η) :
    let q := 1 / 2 + η
    let H₄ := q - 1 / 3
    let L₁ := H₄ + 1 / 6 + 1 / 6
    ((1 / 2 : ℚ) - (1 - q) = η ∧ 0 < η) ∧
    ((1 / 3 : ℚ) / 2 + L₁ + q / 4 - 2 / 3 = 1 / 8 + 5 * η / 4 ∧
      (1 / 8 : ℚ) < 1 / 8 + 5 * η / 4) ∧
    ((3 / 4 : ℚ) * L₁ + 1 / 3 - 2 / 3 = 1 / 24 + 3 * η / 4 ∧
      (1 / 24 : ℚ) < 1 / 24 + 3 * η / 4) ∧
    ((3 / 4 : ℚ) * L₁ + (q + 2 * (1 / 3 : ℚ)) / 4 - 2 / 3 = η) := by
  dsimp only
  refine ⟨⟨by ring, hη⟩, ⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩, by ring⟩

/-- Exact Wing `(1/3, 1/2)` fixed-shift `τ_4` dimension `k = 2` (2D Poisson `→ Kl_2`)
deficits for every `η > 0` and every integer `r ≥ 1`:
- FKM Type II term-2 deficit `1/24 + 3*η/4 > 1/24`,
- KMS `2r`-th moment diagonal deficit `1 / (12 * r) + (1 + 1 / (2 * r)) * η`, strictly
  exceeding `η > 0` for every finite `r ≥ 1`,
- Ideal `r → ∞` limit floor `η > 0`. -/
theorem wing_tau4_k2_kms_2r_moment_wall {η : ℚ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) :
    let q := 1 / 2 + η
    let M₂ := 2 * (q - 1 / 3)
    let L₂ : ℚ := 1 / 3
    let T₂ := 1 / 3 + q / 2
    let rq : ℚ := (r : ℚ)
    (M₂ / 2 + L₂ + q / 4 - T₂ = 1 / 24 + 3 * η / 4 ∧ (1 / 24 : ℚ) < 1 / 24 + 3 * η / 4) ∧
    ((3 / 4 : ℚ) * M₂ + (1 - 1 / (2 * rq)) * L₂ + (1 / (2 * rq)) * q - T₂ =
      1 / (12 * rq) + (1 + 1 / (2 * rq)) * η) ∧
    (η < 1 / (12 * rq) + (1 + 1 / (2 * rq)) * η) ∧
    ((3 / 4 : ℚ) * M₂ + L₂ - T₂ = η ∧ 0 < η) := by
  dsimp only
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
  have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrpos
  have h12 : (0 : ℚ) < 1 / (12 * (r : ℚ)) := by positivity
  have h2 : (0 : ℚ) < (1 / (2 * (r : ℚ))) * η := by positivity
  refine ⟨⟨by ring, by linarith⟩, ?_, ?_, ⟨by ring, hη⟩⟩
  · field_simp [hrne]
    ring
  · linarith

/-- Exact Wing `(1/3, 1/2)` fixed-shift `τ_4` dimensions `k = 3` (`GL_3` Voronoi) and
`k = 4` (`GL_4` Voronoi) deficits for every `η > 0`:
- Effective modulus ratio `(1/2 + η) / (5/6) = 3/5 + 6/5 * η > 8/15 > 12/23`,
- `k = 3` continuous (`1/48 + 11*η/8`) and discrete (`1/24 + 5*η/4`) deficits,
- `k = 4` continuous (`1/16 + 13*η/8`) and discrete (`1/8 + 7*η/4`) deficits. -/
theorem wing_tau4_k3_k4_gl3_gl4_voronoi_deficits {η : ℚ} (hη : 0 < η) :
    let q := 1 / 2 + η
    let H₁ := q - 1 / 6
    let H₂ := q - 1 / 6
    let H₃ := q - 1 / 3
    let H₄ := q - 1 / 3
    let ML₃ := 1 / 6 + H₂ + H₃ + H₄
    let T₃ := 2 / 3 + η
    let ML₄ := H₁ + H₂ + H₃ + H₄
    let T₄ := 3 / 2 * q
    (q / (5 / 6 : ℚ) = 3 / 5 + 6 / 5 * η ∧ (8 / 15 : ℚ) < q / (5 / 6 : ℚ)) ∧
    ((3 / 4 : ℚ) * ML₃ + q / 8 - T₃ = 1 / 48 + 11 * η / 8 ∧
      (1 / 48 : ℚ) < 1 / 48 + 11 * η / 8) ∧
    ((H₂ + H₃) / 2 + (H₄ + 1 / 6) + q / 4 - T₃ = 1 / 24 + 5 * η / 4 ∧
      (1 / 24 : ℚ) < 1 / 24 + 5 * η / 4) ∧
    ((3 / 4 : ℚ) * ML₄ + q / 8 - T₄ = 1 / 16 + 13 * η / 8 ∧
      (1 / 16 : ℚ) < 1 / 16 + 13 * η / 8) ∧
    ((H₁ + H₃) / 2 + (H₂ + H₄) + q / 4 - T₄ = 1 / 8 + 7 * η / 4 ∧
      (1 / 8 : ℚ) < 1 / 8 + 7 * η / 4) := by
  dsimp only
  refine ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩,
    ⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩⟩

/-- Exact KMS finite-field zero-collision multiplicity lemma: for any prime `q` and integers
`n₁, n₂, m₁, m₂ < q`, equality of both sum and product modulo `q` forces `{n₁, n₂} = {m₁, m₂}`
(hence multiplicity `r(u, v) ≤ 2` on `[N, 2N)` whenever `2N ≤ q`). -/
theorem kms_sum_product_zero_collision_multiplicity {q n₁ n₂ m₁ m₂ : ℕ}
    (hq : q.Prime) (hn₁ : n₁ < q) (hn₂ : n₂ < q) (hm₁ : m₁ < q) (hm₂ : m₂ < q)
    (hsum : n₁ + n₂ ≡ m₁ + m₂ [MOD q]) (hprod : n₁ * n₂ ≡ m₁ * m₂ [MOD q]) :
    (n₁ = m₁ ∧ n₂ = m₂) ∨ (n₁ = m₂ ∧ n₂ = m₁) := by
  have hsumZ : ((n₁ : ℤ) + n₂) ≡ ((m₁ : ℤ) + m₂) [ZMOD (q : ℤ)] := by
    exact_mod_cast hsum
  have hprodZ : ((n₁ : ℤ) * n₂) ≡ ((m₁ : ℤ) * m₂) [ZMOD (q : ℤ)] := by
    exact_mod_cast hprod
  obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.mp hsumZ
  obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp hprodZ
  have hfactor : ((n₁ : ℤ) - m₁) * ((n₁ : ℤ) - m₂) =
      (q : ℤ) * (k₂ - k₁ * (n₁ : ℤ)) := by
    have h1 : (m₁ : ℤ) + m₂ = (n₁ : ℤ) + n₂ + (q : ℤ) * k₁ := by linarith
    have h2 : (m₁ : ℤ) * m₂ = (n₁ : ℤ) * n₂ + (q : ℤ) * k₂ := by linarith
    calc
      ((n₁ : ℤ) - m₁) * ((n₁ : ℤ) - m₂)
          = (n₁ : ℤ) ^ 2 - ((m₁ : ℤ) + m₂) * n₁ + (m₁ : ℤ) * m₂ := by ring
      _ = (n₁ : ℤ) ^ 2 - ((n₁ : ℤ) + n₂ + (q : ℤ) * k₁) * n₁ +
            ((n₁ : ℤ) * n₂ + (q : ℤ) * k₂) := by rw [h1, h2]
      _ = (q : ℤ) * (k₂ - k₁ * (n₁ : ℤ)) := by ring
  have hdvd : (q : ℤ) ∣ ((n₁ : ℤ) - m₁) * ((n₁ : ℤ) - m₂) := ⟨k₂ - k₁ * n₁, hfactor⟩
  have hnatdvd : q ∣ ((n₁ : ℤ) - m₁).natAbs * ((n₁ : ℤ) - m₂).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hdvd
  rcases hq.dvd_mul.mp hnatdvd with hd1 | hd2
  · have hlt1 : ((n₁ : ℤ) - m₁).natAbs < q := by omega
    have h01 : ((n₁ : ℤ) - m₁).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd1 hlt1
    have heq1 : n₁ = m₁ := by omega
    have h2dvd : q ∣ ((m₂ : ℤ) - n₂).natAbs := by
      apply Int.natCast_dvd.mp
      refine ⟨k₁, ?_⟩
      omega
    have hlt2 : ((m₂ : ℤ) - n₂).natAbs < q := by omega
    have h02 : ((m₂ : ℤ) - n₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h2dvd hlt2
    exact Or.inl ⟨heq1, by omega⟩
  · have hlt1 : ((n₁ : ℤ) - m₂).natAbs < q := by omega
    have h01 : ((n₁ : ℤ) - m₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd2 hlt1
    have heq1 : n₁ = m₂ := by omega
    have h2dvd : q ∣ ((m₁ : ℤ) - n₂).natAbs := by
      apply Int.natCast_dvd.mp
      refine ⟨k₁, ?_⟩
      omega
    have hlt2 : ((m₁ : ℤ) - n₂).natAbs < q := by omega
    have h02 : ((m₁ : ℤ) - n₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h2dvd hlt2
    exact Or.inr ⟨heq1, by omega⟩

/-! ## Section 2: Post-RH/GRH Explicit-Formula & `Δ = 1/4` Nyquist / Beurling–Selberg Walls -/

/-- Exact Hermitian mod-`N` Parseval identity algebra:
`G = E₀ + E_even - E_odd ↔ E_odd - E_even = E₀ - G`, forcing universal odd-over-even
`L^2` excess `E_odd > E_even` whenever `G < E₀` (equivalently `\mathfrak{S}^{cop}(N) < N/φ(N)`),
together with exact Parseval recovery of `E_even` and `E_odd` from `T = E₀ + E_even + E_odd`. -/
theorem hermitian_modN_parseval_odd_excess (G E₀ E_even E_odd T : ℝ) :
    (G = E₀ + E_even - E_odd ↔ E_odd - E_even = E₀ - G) ∧
    (G = E₀ + E_even - E_odd → G < E₀ → E_even < E_odd) ∧
    (G = E₀ + E_even - E_odd → T = E₀ + E_even + E_odd →
      E_even = (T + G) / 2 - E₀ ∧ E_odd = (T - G) / 2) ∧
    (G = E₀ + E_even - E_odd → (G = 0 ↔ E_odd - E_even = E₀)) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    fun h1 h2 => by linarith,
    fun h1 h2 => ⟨by linarith, by linarith⟩,
    fun h1 => ⟨fun h2 => by linarith, fun h2 => by linarith⟩⟩

/-- Finite-family signed-energy decomposition over any non-principal character family `S`
with parity signs `sgn i ∈ {1, -1}` and weights `e i`: splitting `S` into even (`sgn i = 1`)
and odd (`sgn i ≠ 1`) characters realizes `G = E₀ + E_even - E_odd` and `T = E₀ + E_even + E_odd`
identically. -/
theorem finset_signed_energy_even_odd_split {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (sgn e : ι → ℝ)
    (hsgn : ∀ i ∈ S, sgn i = 1 ∨ sgn i = -1) :
    let E_even := ∑ i ∈ S.filter (fun i => sgn i = 1), e i
    let E_odd := ∑ i ∈ S.filter (fun i => sgn i ≠ 1), e i
    (∑ i ∈ S, sgn i * e i = E_even - E_odd) ∧
    (∑ i ∈ S, e i = E_even + E_odd) := by
  dsimp only
  have hpart1 :
      (∑ i ∈ S.filter (fun i => sgn i = 1), sgn i * e i) +
      (∑ i ∈ S.filter (fun i => sgn i ≠ 1), sgn i * e i) =
      ∑ i ∈ S, sgn i * e i := by
    simpa [not_not] using Finset.sum_filter_add_sum_filter_not S (fun i => sgn i = 1) (fun i => sgn i * e i)
  have hpart2 :
      (∑ i ∈ S.filter (fun i => sgn i = 1), e i) +
      (∑ i ∈ S.filter (fun i => sgn i ≠ 1), e i) =
      ∑ i ∈ S, e i := by
    simpa [not_not] using Finset.sum_filter_add_sum_filter_not S (fun i => sgn i = 1) e
  have heven : ∑ i ∈ S.filter (fun i => sgn i = 1), sgn i * e i =
      ∑ i ∈ S.filter (fun i => sgn i = 1), e i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h1 : sgn i = 1 := (Finset.mem_filter.mp hi).2
    rw [h1, one_mul]
  have hodd : ∑ i ∈ S.filter (fun i => sgn i ≠ 1), sgn i * e i =
      -(∑ i ∈ S.filter (fun i => sgn i ≠ 1), e i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiS, hne⟩
    rcases hsgn i hiS with h1 | hm1
    · exact absurd h1 hne
    · rw [hm1]; ring
  constructor <;> linarith

/-- Exact Hadamard diagonal/off-diagonal balance and spectral conspiracy transfer identity:
if `G = E₀ + D_par + O_par` with `D_par = -c * N` (`N ≠ 0`), then
`O_par / N = G / N - E₀ / N + c`, saturating `O_par = -(E₀ + D_par)` at `G = 0`; moreover,
shifting `G / 2` from `E_even` to `E_odd` preserves total non-principal energy `E_even + E_odd`
while identically zeroing `G`. -/
theorem hermitian_conspiracy_fraction_and_hadamard_split
    (G E₀ E_even E_odd D_par O_par c N : ℝ) (hN : N ≠ 0) :
    (G = E₀ + D_par + O_par → D_par = -(c * N) →
      O_par / N = G / N - E₀ / N + c ∧
      (G = 0 ↔ O_par = -(E₀ + D_par))) ∧
    (G = E₀ + E_even - E_odd →
      (E_even - G / 2) + (E_odd + G / 2) = E_even + E_odd ∧
      E₀ + (E_even - G / 2) - (E_odd + G / 2) = 0) := by
  constructor
  · intro hG hD
    refine ⟨?_, ⟨fun h0 => by linarith, fun hO => by linarith⟩⟩
    have hO : O_par = G - E₀ + c * N := by linarith
    rw [hO]
    field_simp [hN]
  · intro hG
    exact ⟨by ring, by linarith⟩

/-- Exact GUE form-factor vanishing at and beyond the corner `|α| ≥ 1`:
`max (1 - |α|) 0 = 0 ↔ 1 ≤ |α|`, specializing to `α = L_N / L_q` whenever `0 < L_q ≤ L_N`. -/
theorem gue_form_factor_vanishing_ge_one (α L_N L_q : ℝ) :
    (1 ≤ |α| → max (1 - |α|) 0 = 0) ∧
    (max (1 - |α|) 0 = 0 ↔ 1 ≤ |α|) ∧
    (0 < L_q → L_q ≤ L_N → 1 ≤ |L_N / L_q| ∧ max (1 - |L_N / L_q|) 0 = 0) := by
  have hiff : max (1 - |α|) 0 = 0 ↔ 1 ≤ |α| := by
    constructor
    · intro h
      have hle : 1 - |α| ≤ 0 := by
        have := le_max_left (1 - |α|) 0
        linarith
      linarith
    · intro h
      exact max_eq_right (by linarith)
  refine ⟨hiff.mpr, hiff, ?_⟩
  intro hq hle
  have hdiv : 1 ≤ L_N / L_q := (one_le_div hq).mpr hle
  have habs : 1 ≤ |L_N / L_q| := by
    rw [abs_of_nonneg (by linarith)]
    exact hdiv
  exact ⟨habs, max_eq_right (by linarith)⟩

/-- Exact finite `Finset ℤ` parity decomposition for alternating sums:
`∑_{k ∈ S} (-1)^k F(k) = E - O` and `∑_{k ∈ S} F(k) = E + O`, so vanishing of the alternating
sum (`Δ < 1/4` Poisson criterion) is equivalent to `E = O`, forcing `∑_{k ∈ S} F(k) = 2 * O = 2 * E`. -/
theorem nyquist_quarter_alternating_sum_split (S : Finset ℤ) (F : ℤ → ℝ) :
    let E := ∑ k ∈ S.filter Even, F k
    let O := ∑ k ∈ S.filter (fun k => ¬ Even k), F k
    (∑ k ∈ S, ((-1 : ℝ) ^ k) * F k = E - O) ∧
    (∑ k ∈ S, F k = E + O) ∧
    ((∑ k ∈ S, ((-1 : ℝ) ^ k) * F k = 0) ↔ E = O) ∧
    ((∑ k ∈ S, ((-1 : ℝ) ^ k) * F k = 0) →
      ∑ k ∈ S, F k = 2 * O ∧ ∑ k ∈ S, F k = 2 * E) := by
  dsimp only
  have hpart1 :
      (∑ k ∈ S.filter Even, ((-1 : ℝ) ^ k) * F k) +
      (∑ k ∈ S.filter (fun k => ¬ Even k), ((-1 : ℝ) ^ k) * F k) =
      ∑ k ∈ S, ((-1 : ℝ) ^ k) * F k :=
    Finset.sum_filter_add_sum_filter_not S Even (fun k => ((-1 : ℝ) ^ k) * F k)
  have hpart2 :
      (∑ k ∈ S.filter Even, F k) +
      (∑ k ∈ S.filter (fun k => ¬ Even k), F k) =
      ∑ k ∈ S, F k :=
    Finset.sum_filter_add_sum_filter_not S Even F
  have heven : ∑ k ∈ S.filter Even, ((-1 : ℝ) ^ k) * F k = ∑ k ∈ S.filter Even, F k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have he : Even k := (Finset.mem_filter.mp hk).2
    rw [he.neg_one_zpow, one_mul]
  have hodd : ∑ k ∈ S.filter (fun k => ¬ Even k), ((-1 : ℝ) ^ k) * F k =
      -(∑ k ∈ S.filter (fun k => ¬ Even k), F k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have ho : ¬ Even k := (Finset.mem_filter.mp hk).2
    rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow]
    ring
  have halt : ∑ k ∈ S, ((-1 : ℝ) ^ k) * F k =
      (∑ k ∈ S.filter Even, F k) - (∑ k ∈ S.filter (fun k => ¬ Even k), F k) := by
    linarith
  refine ⟨halt, hpart2.symm, ?_, ?_⟩
  · rw [halt]; exact sub_eq_zero
  · intro h0
    have hEO : ∑ k ∈ S.filter Even, F k = ∑ k ∈ S.filter (fun k => ¬ Even k), F k :=
      sub_eq_zero.mp (halt ▸ h0)
    exact ⟨by linarith, by linarith⟩

/-- Exact `Δ = 1/4` Nyquist Point-Minorant Collapse (`Theorem 3.2(i)` on any `Finset ℤ`):
if `∑_{k ∈ S} (-1)^k F(k) = 0` and `F(k) ≤ 0` for all `k ∈ S` with `k ≠ 0` (in particular for
any point-minorant `F(0) ≤ 1`, `F(k) ≤ 0` for `k ≠ 0`), then `∑_{k ∈ S} F(k) = 2 * O ≤ 0`. -/
theorem nyquist_quarter_point_minorant_collapse (S : Finset ℤ) (F : ℤ → ℝ)
    (halt : ∑ k ∈ S, ((-1 : ℝ) ^ k) * F k = 0)
    (hneg : ∀ k ∈ S, k ≠ 0 → F k ≤ 0) :
    (∑ k ∈ S, F k = 2 * ∑ k ∈ S.filter (fun k => ¬ Even k), F k) ∧
    (∑ k ∈ S, F k ≤ 0) := by
  have hsplit := (nyquist_quarter_alternating_sum_split S F).2.2.2 halt
  have hOle : ∑ k ∈ S.filter (fun k => ¬ Even k), F k ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkS, hne⟩
    have hknz : k ≠ 0 := by
      intro h0
      subst h0
      exact hne ⟨0, rfl⟩
    exact hneg k hkS hknz
  exact ⟨hsplit.1, by linarith⟩

/-- Exact `Δ = 1/4` Nyquist Nonnegative Kernel `≥ 50%` Neighbor Leakage (`Theorem 3.2(ii)` on
any `Finset ℤ` containing `0`): if `∑_{k ∈ S} (-1)^k F(k) = 0` and `F(k) ≥ 0` on `S`, then
`F(0) ≤ E = O ≤ ∑_{k ∈ S \ {0}} F(k)` and `(1/2) * ∑_{k ∈ S} F(k) ≤ ∑_{k ∈ S \ {0}} F(k)`. -/
theorem nyquist_quarter_nonneg_kernel_half_leakage (S : Finset ℤ) (F : ℤ → ℝ)
    (h0S : (0 : ℤ) ∈ S)
    (halt : ∑ k ∈ S, ((-1 : ℝ) ^ k) * F k = 0)
    (hnn : ∀ k ∈ S, 0 ≤ F k) :
    let E := ∑ k ∈ S.filter Even, F k
    let O := ∑ k ∈ S.filter (fun k => ¬ Even k), F k
    (F 0 ≤ E ∧ E = O ∧ O ≤ ∑ k ∈ S.erase 0, F k) ∧
    (F 0 ≤ ∑ k ∈ S.erase 0, F k) ∧
    ((1 / 2 : ℝ) * (∑ k ∈ S, F k) ≤ ∑ k ∈ S.erase 0, F k) ∧
    (0 < ∑ k ∈ S, F k → (1 / 2 : ℝ) ≤ (∑ k ∈ S.erase 0, F k) / (∑ k ∈ S, F k)) := by
  dsimp only
  have hinfo := nyquist_quarter_alternating_sum_split S F
  have hEO : ∑ k ∈ S.filter Even, F k = ∑ k ∈ S.filter (fun k => ¬ Even k), F k :=
    hinfo.2.2.1.mp halt
  have htot : ∑ k ∈ S, F k = 2 * ∑ k ∈ S.filter (fun k => ¬ Even k), F k :=
    (hinfo.2.2.2 halt).1
  have h0even : (0 : ℤ) ∈ S.filter Even := Finset.mem_filter.mpr ⟨h0S, ⟨0, rfl⟩⟩
  have hF0_le_E : F 0 ≤ ∑ k ∈ S.filter Even, F k :=
    Finset.single_le_sum (fun k hk => hnn k (Finset.mem_filter.mp hk).1) h0even
  have hodd_sub : S.filter (fun k => ¬ Even k) ⊆ S.erase 0 := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkS, hne⟩
    refine Finset.mem_erase.mpr ⟨?_, hkS⟩
    intro hk0
    subst hk0
    exact hne ⟨0, rfl⟩
  have hO_le_nz : ∑ k ∈ S.filter (fun k => ¬ Even k), F k ≤ ∑ k ∈ S.erase 0, F k :=
    Finset.sum_le_sum_of_subset_of_nonneg hodd_sub (fun k hk _ => hnn k (Finset.mem_erase.mp hk).2)
  refine ⟨⟨hF0_le_E, hEO, hO_le_nz⟩, by linarith, by linarith, ?_⟩
  intro hpos
  rw [le_div_iff₀ hpos]
  linarith

/-- Pure real-algebraic form of the `Δ = 1/4` Nyquist collapse & `50%` leakage theorem
(applicable directly to any convergent/summable series split into `E = F₀ + E_nz` and `O` with
`E = O`). -/
theorem nyquist_quarter_abstract_even_odd_collapse_and_leakage (F₀ E_nz O : ℝ)
    (hEO : F₀ + E_nz = O) :
    ((F₀ + E_nz) + O = 2 * O) ∧
    (O ≤ 0 → (F₀ + E_nz) + O ≤ 0) ∧
    (0 ≤ E_nz → 0 ≤ O →
      F₀ ≤ E_nz + O ∧ (1 / 2 : ℝ) * ((F₀ + E_nz) + O) ≤ E_nz + O) := by
  refine ⟨by linarith, fun hO => by linarith, fun hE hO => ⟨by linarith, by linarith⟩⟩

/-- Exact Plancherel relative `L^2` energy perturbation and zero-`L^1`-bias identities for
`A_del` and uniform `neg-tilt-prime`: setting `ε = K / (P_U - K)` gives zero `L^1` error
`-K + (P_U - K) * ε = 0` and exact `L^2` energy `K * 1^2 + (P_U - K) * ε^2 = K * (1 + K / (P_U - K))`. -/
theorem relative_l2_perturbation_and_conspiracy_identities {K P_U π_cop : ℝ}
    (hK : 0 < K) (hPU : K < P_U) (hπ : 0 < π_cop) :
    let ε := K / (P_U - K)
    (-K + (P_U - K) * ε = 0) ∧
    (K * 1 ^ 2 + (P_U - K) * ε ^ 2 = K * (1 + K / (P_U - K))) ∧
    ((K * 1 ^ 2 + (P_U - K) * ε ^ 2) / π_cop = (K / π_cop) * (1 + K / (P_U - K))) ∧
    (K / π_cop < (K * 1 ^ 2 + (P_U - K) * ε ^ 2) / π_cop) := by
  dsimp only
  have hden : P_U - K ≠ 0 := by linarith
  have hden_pos : 0 < P_U - K := by linarith
  have hπne : π_cop ≠ 0 := ne_of_gt hπ
  have hl2 : K * 1 ^ 2 + (P_U - K) * (K / (P_U - K)) ^ 2 = K * (1 + K / (P_U - K)) := by
    field_simp [hden]
  refine ⟨by field_simp [hden]; ring, hl2, ?_, ?_⟩
  · rw [hl2]
    field_simp [hden, hπne]
  · rw [hl2]
    have hgt : 1 < 1 + K / (P_U - K) := by
      have : 0 < K / (P_U - K) := div_pos hK hden_pos
      linarith
    have hkp : 0 < K / π_cop := div_pos hK hπ
    have hmul : K / π_cop * 1 < K / π_cop * (1 + K / (P_U - K)) :=
      mul_lt_mul_of_pos_left hgt hkp
    have heq : K * (1 + K / (P_U - K)) / π_cop = K / π_cop * (1 + K / (P_U - K)) := by
      field_simp [hden, hπne]
    linarith

/-! ## Section 3: Exact `H_D^perp` Fourier, Bilinear & `IP-30` / `IP-31` Sharpenings -/

/-- Exact 6-term circle-method cancellation budget (`Theorem 1.1`):
- Algebraic expansion `(a - b - c)^2 = a^2 - 2ab - 2ac + b^2 + 2bc + c^2`,
- Exact `A_del` cancellation `PP - 2*PG - 2*PR + GG + 2*GR + RR = 0` under
  `PP = r, PG = r/2, GG = r/4, RR = -r/4, PR = 0, GR = 0`,
- Exact `f_flip^rand` cancellation `PP - 4*PR + 4*RR = 0` under `PP = r, PR = 0, RR = -r/4`. -/
theorem circle_six_term_cancellation_budget (a b c : ℂ)
    (r PP PG PR GG GR RR : ℝ)
    (hPP : PP = r) (hPG : PG = r / 2) (hGG : GG = r / 4)
    (hRR : RR = -(r / 4)) (hPR : PR = 0) (hGR : GR = 0) :
    ((a - b - c) ^ 2 = a ^ 2 - 2 * a * b - 2 * a * c + b ^ 2 + 2 * b * c + c ^ 2) ∧
    (PP - 2 * PG - 2 * PR + GG + 2 * GR + RR = 0) ∧
    (PP - 4 * PR + 4 * RR = 0) := by
  refine ⟨by ring, ?_, ?_⟩
  · subst hPP hPG hGG hRR hPR hGR; ring
  · subst hPP hPR hRR; ring

/-- Exact pointwise Pythagorean orthogonality and pointwise-negative Rademacher square on `ℂ`
(`Theorem 1.1`): for real `x, y : ℝ` with `z₁ = (x : ℂ)` and `z₂ = -I * (y : ℂ)`,
1. `‖z₁ + z₂‖^2 = x^2 + y^2` and `Complex.normSq (z₁ + z₂) = x^2 + y^2`,
2. `Re(z₁ * conj z₂) = 0`,
3. `z₂^2 = -(y^2 : ℂ)` with `Re(z₂^2) = -y^2 ≤ 0` and `Im(z₂^2) = 0`,
4. For any unimodular twist `u : ℂ` (`‖u‖ = 1`, representing `e(M α)`),
   `‖u * z₁ + u * z₂‖^2 = x^2 + y^2` and `(u * z₂)^2 * conj(u^2) = -(y^2 : ℂ)`. -/
theorem adel_fourier_pythagorean_orthogonality (x y : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    let z₁ : ℂ := (x : ℂ)
    let z₂ : ℂ := -Complex.I * (y : ℂ)
    (Complex.normSq (z₁ + z₂) = x ^ 2 + y ^ 2) ∧
    (‖z₁ + z₂‖ ^ 2 = x ^ 2 + y ^ 2) ∧
    ((z₁ * starRingEnd ℂ z₂).re = 0) ∧
    (z₂ ^ 2 = -((y ^ 2 : ℝ) : ℂ) ∧ (z₂ ^ 2).re = -(y ^ 2) ∧ (z₂ ^ 2).re ≤ 0 ∧ (z₂ ^ 2).im = 0) ∧
    (‖u * z₁ + u * z₂‖ ^ 2 = x ^ 2 + y ^ 2 ∧
      (u * z₂) ^ 2 * starRingEnd ℂ (u ^ 2) = -((y ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  have hns : Complex.normSq ((x : ℂ) + -Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hnorm : ‖(x : ℂ) + -Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, hns]
  have horth : ((x : ℂ) * starRingEnd ℂ (-Complex.I * (y : ℂ))).re = 0 := by
    simp
  have hz2sq : (-Complex.I * (y : ℂ)) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
    calc
      (-Complex.I * (y : ℂ)) ^ 2 = (Complex.I ^ 2) * ((y : ℂ) ^ 2) := by ring
      _ = (-1 : ℂ) * ((y : ℂ) ^ 2) := by rw [Complex.I_sq]
      _ = -((y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hre : ((-Complex.I * (y : ℂ)) ^ 2).re = -(y ^ 2) := by
    rw [hz2sq, Complex.neg_re, Complex.ofReal_re]
  have him : ((-Complex.I * (y : ℂ)) ^ 2).im = 0 := by
    rw [hz2sq, Complex.neg_im, Complex.ofReal_im, neg_zero]
  have hu_mul : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have htwist_norm : ‖u * (x : ℂ) + u * (-Complex.I * (y : ℂ))‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← mul_add, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_eq_norm_sq, hu, hns]
    ring
  have htwist_sq : (u * (-Complex.I * (y : ℂ))) ^ 2 * starRingEnd ℂ (u ^ 2) =
      -((y ^ 2 : ℝ) : ℂ) := by
    rw [map_pow]
    calc
      (u * (-Complex.I * (y : ℂ))) ^ 2 * (starRingEnd ℂ u) ^ 2
          = (u * starRingEnd ℂ u) ^ 2 * (-Complex.I * (y : ℂ)) ^ 2 := by ring
      _ = 1 ^ 2 * (-((y ^ 2 : ℝ) : ℂ)) := by rw [hu_mul, hz2sq]
      _ = -((y ^ 2 : ℝ) : ℂ) := by ring
  exact ⟨hns, hnorm, horth, ⟨hz2sq, hre, by linarith [sq_nonneg y], him⟩,
    ⟨htwist_norm, htwist_sq⟩⟩

/-- Exact Fourier sum decomposition for uniform `Enemy E**(neg-tilt-prime)` (`Theorem 1.1(2)`):
for disjoint `P_L, P_U : Finset ℕ` with `G_plus ⊆ P_U`, any `e : ℕ → ℂ` and `ε : ℂ`,
`S_{f_neg} = S_{P_L ∪ P_U} + ε * S_{P_U} - (1 + ε) * S_{G_plus}`. -/
theorem neg_tilt_prime_fourier_identity
    (P_L P_U G_plus : Finset ℕ) (hdisj : Disjoint P_L P_U) (hsub : G_plus ⊆ P_U)
    (e : ℕ → ℂ) (ε : ℂ) :
    let f_neg : ℕ → ℂ := fun n =>
      (if n ∈ P_L then (1 : ℂ) else 0) + (if n ∈ P_U \ G_plus then 1 + ε else 0)
    ∑ n ∈ P_L ∪ P_U, f_neg n * e n =
      (∑ n ∈ P_L ∪ P_U, e n) + ε * (∑ n ∈ P_U, e n) - (1 + ε) * (∑ n ∈ G_plus, e n) := by
  dsimp only
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hL : ∑ n ∈ P_L, ((if n ∈ P_L then (1 : ℂ) else 0) +
      (if n ∈ P_U \ G_plus then 1 + ε else 0)) * e n = ∑ n ∈ P_L, e n := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hnotU : n ∉ P_U := Finset.disjoint_left.mp hdisj hn
    have hnotS : n ∉ P_U \ G_plus := fun h => hnotU (Finset.mem_sdiff.mp h).1
    simp [hn, hnotS]
  have hU : ∑ n ∈ P_U, ((if n ∈ P_L then (1 : ℂ) else 0) +
      (if n ∈ P_U \ G_plus then 1 + ε else 0)) * e n =
      (1 + ε) * (∑ n ∈ P_U \ G_plus, e n) := by
    have hstep : ∑ n ∈ P_U, ((if n ∈ P_L then (1 : ℂ) else 0) +
        (if n ∈ P_U \ G_plus then 1 + ε else 0)) * e n =
        ∑ n ∈ P_U, if n ∈ P_U \ G_plus then (1 + ε) * e n else 0 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hnotL : n ∉ P_L := Finset.disjoint_right.mp hdisj hn
      by_cases hmem : n ∈ P_U \ G_plus <;> simp [hnotL, hmem]
    rw [hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.mul_sum]
  have hsdiff : ∑ n ∈ P_U \ G_plus, e n = (∑ n ∈ P_U, e n) - (∑ n ∈ G_plus, e n) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsub (f := e))
  rw [hL, hU, hsdiff]
  ring

/-- Helper lemma: the product of two integers `m > 1` and `n > 1` is never prime. -/
private lemma not_prime_mul_of_gt_one {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    ¬ Nat.Prime (m * n) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd m ⟨n, rfl⟩ with h1 | hself
  · omega
  · have hlt : m * 1 < m * n := Nat.mul_lt_mul_of_pos_left hn (by omega)
    omega

/-- Exact shifted-composite membership equivalence for any Goldbach-only deletion subset
`A_del ⊆ P` (`Theorem 1.2(2)`): if every deleted prime `p ∈ P \ A_del` has `Nat.Prime (N - p)`,
then for every composite product `m * n < N` (`m > 1, n > 1`), `N - m * n ∈ A_del ↔ N - m * n ∈ P`
(and in particular for `adelSet P N` whenever `P` consists of primes). -/
theorem shifted_composite_mem_adel_iff {N m n : ℕ} {A_del P : Finset ℕ}
    (hsub : A_del ⊆ P) (hdel : ∀ p ∈ P \ A_del, Nat.Prime (N - p))
    (hm : 1 < m) (hn : 1 < n) (hmn : m * n < N) :
    ¬ Nat.Prime (m * n) ∧
    (N - m * n ∉ P \ A_del) ∧
    (N - m * n ∈ A_del ↔ N - m * n ∈ P) := by
  have hcomp : ¬ Nat.Prime (m * n) := not_prime_mul_of_gt_one hm hn
  have hnotdel : N - m * n ∉ P \ A_del := by
    intro hmem
    have hpr : Nat.Prime (N - (N - m * n)) := hdel (N - m * n) hmem
    have hsub_eq : N - (N - m * n) = m * n := by omega
    rw [hsub_eq] at hpr
    exact hcomp hpr
  refine ⟨hcomp, hnotdel, ⟨fun h => hsub h, fun hP => ?_⟩⟩
  by_contra hnotA
  exact hnotdel (Finset.mem_sdiff.mpr ⟨hP, hnotA⟩)

/-- Exact zero-error unshifted and shifted composite bilinear identities (`Theorem 1.2(1)–(2)`):
for any commutative ring `R`, any `A_del ⊆ P` deleting only Goldbach primes, and ANY arbitrary
bilinear weights `α, β : ℕ → R` on `S_m, S_n ⊆ {k : ℕ | 1 < k}`:
1. Shifted composite bilinear sums over `m * n < N` match `P` identically (exact `0` error);
2. If `P` consists of primes, unshifted composite bilinear sums vanish identically on `A_del`. -/
theorem shifted_composite_bilinear_zero_error {R : Type*} [CommRing R]
    {N : ℕ} {A_del P S_m S_n : Finset ℕ}
    (hsub : A_del ⊆ P) (hdel : ∀ p ∈ P \ A_del, Nat.Prime (N - p))
    (hm : ∀ m ∈ S_m, 1 < m) (hn : ∀ n ∈ S_n, 1 < n)
    (α β : ℕ → R) :
    (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ A_del then (1 : R) else 0) else 0)) =
      (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ P then (1 : R) else 0) else 0)) ∧
    ((∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ A_del then (1 : R) else 0) else 0)) -
      (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ P then (1 : R) else 0) else 0)) = 0) ∧
    ((∀ p ∈ P, p.Prime) →
      ∑ m ∈ S_m, ∑ n ∈ S_n, α m * β n * (if m * n ∈ A_del then (1 : R) else 0) = 0) := by
  have hshifted :
      (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ A_del then (1 : R) else 0) else 0)) =
      (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if m * n < N then α m * β n * (if N - m * n ∈ P then (1 : R) else 0) else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro m hmS
    refine Finset.sum_congr rfl ?_
    intro n hnS
    by_cases hlt : m * n < N
    · have hiff := (shifted_composite_mem_adel_iff hsub hdel (hm m hmS) (hn n hnS) hlt).2.2
      simp [hlt, hiff]
    · simp [hlt]
  refine ⟨hshifted, by rw [hshifted, sub_self], ?_⟩
  intro hP
  refine Finset.sum_eq_zero ?_
  intro m hmS
  refine Finset.sum_eq_zero ?_
  intro n hnS
  have hnotA : m * n ∉ A_del := by
    intro hmem
    exact not_prime_mul_of_gt_one (hm m hmS) (hn n hnS) (hP (m * n) (hsub hmem))
  simp [hnotA]

/-- Exact uniform `neg-tilt-prime` upper-half shifted-composite scaling identity (`Theorem 1.2(3)`):
scaling `f_U(p) = 1 + ε` on `P_U \ G_N^+` multiplies every upper-half (`2 * m * n < N`, `m, n > 1`)
shifted-composite bilinear sum by exact `(1 + ε)`. -/
theorem neg_tilt_upper_shifted_composite_scaling {R : Type*} [CommRing R]
    {N : ℕ} {P S_m S_n : Finset ℕ}
    (hm : ∀ m ∈ S_m, 1 < m) (hn : ∀ n ∈ S_n, 1 < n)
    (α β : ℕ → R) (ε : R) :
    let P_U := P.filter (fun p => p < N ∧ N < 2 * p)
    let G_plus := P_U.filter (fun p => Nat.Prime (N - p))
    let f_U : ℕ → R := fun p => if p ∈ P_U \ G_plus then 1 + ε else 0
    (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if 2 * (m * n) < N then α m * β n * f_U (N - m * n) else 0)) =
      (1 + ε) * (∑ m ∈ S_m, ∑ n ∈ S_n,
        (if 2 * (m * n) < N then α m * β n * (if N - m * n ∈ P then (1 : R) else 0) else 0)) := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hmS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hnS
  by_cases hlt : 2 * (m * n) < N
  · have hcomp : ¬ Nat.Prime (m * n) := not_prime_mul_of_gt_one (hm m hmS) (hn n hnS)
    have hmn_pos : 0 < m * n := Nat.mul_pos (by have := hm m hmS; omega) (by have := hn n hnS; omega)
    have hltN : N - m * n < N := by omega
    have hhi : N < 2 * (N - m * n) := by omega
    have hsub_eq : N - (N - m * n) = m * n := by omega
    by_cases hmemP : N - m * n ∈ P
    · have hmemS : N - m * n ∈
          P.filter (fun p => p < N ∧ N < 2 * p) \
            (P.filter (fun p => p < N ∧ N < 2 * p)).filter (fun p => Nat.Prime (N - p)) := by
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨⟨hmemP, hltN, hhi⟩, ?_⟩
        rintro ⟨_, hpr⟩
        rw [hsub_eq] at hpr
        exact hcomp hpr
      simp only [hlt, ↓reduceIte, hmemP, hmemS]
      ring
    · have hnotS : N - m * n ∉
          P.filter (fun p => p < N ∧ N < 2 * p) \
            (P.filter (fun p => p < N ∧ N < 2 * p)).filter (fun p => Nat.Prime (N - p)) := by
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        rintro ⟨⟨hP, _, _⟩, _⟩
        exact hmemP hP
      simp only [hlt, ↓reduceIte, hmemP, hnotS]
      ring
  · simp only [hlt, ↓reduceIte]
    ring

/-- Exact `A_del` mirror-character pigeonhole lower bound (`Theorem 1.3(1)`):
1. From `C_ℓ` normalization with `b₁, b₂ ∈ [0, 1]` and `ℓ ≥ 3`,
   `(ℓ - 1) * (K / (ℓ - 1) - b₁ - b₂ / (ℓ - 1)) ≥ K - ℓ ≥ K - 2 * (ℓ - 1)`;
2. By pigeonhole over `ℓ - 2` non-principal characters (`ℓ ≥ 3`),
   `K - 2 * (ℓ - 1) ≤ ‖∑ χ ∈ S, c χ‖` forces `∃ χ ∈ S, (K - 2 * (ℓ - 1)) / (ℓ - 2) ≤ ‖c χ‖`. -/
theorem adel_mirror_character_pigeonhole_lower_bound {ι : Type*}
    {S : Finset ι} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hcard : S.card = ℓ - 2)
    (c : ι → ℂ) (K b₁ b₂ : ℝ)
    (hb₁ : b₁ ≤ 1) (hb₂ : b₂ ≤ 1)
    (hsum : K - 2 * ((ℓ : ℝ) - 1) ≤ ‖∑ χ ∈ S, c χ‖) :
    (K - 2 * ((ℓ : ℝ) - 1) ≤ ((ℓ : ℝ) - 1) * (K / ((ℓ : ℝ) - 1) - b₁ - b₂ / ((ℓ : ℝ) - 1))) ∧
    (∃ χ ∈ S, (K - 2 * ((ℓ : ℝ) - 1)) / ((ℓ : ℝ) - 2) ≤ ‖c χ‖) := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := ne_of_gt hℓ1_pos
  have hnorm_bound :
      K - 2 * ((ℓ : ℝ) - 1) ≤ ((ℓ : ℝ) - 1) * (K / ((ℓ : ℝ) - 1) - b₁ - b₂ / ((ℓ : ℝ) - 1)) := by
    have heq : ((ℓ : ℝ) - 1) * (K / ((ℓ : ℝ) - 1) - b₁ - b₂ / ((ℓ : ℝ) - 1)) =
        K - b₁ * ((ℓ : ℝ) - 1) - b₂ := by
      field_simp [hℓ1_ne]
    rw [heq]
    have h1 : b₁ * ((ℓ : ℝ) - 1) ≤ 1 * ((ℓ : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hb₁ (le_of_lt hℓ1_pos)
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  refine ⟨hnorm_bound, ?_⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨χ, hχS, hmax⟩ := Finset.exists_max_image S (fun ψ => ‖c ψ‖) hne
  refine ⟨χ, hχS, ?_⟩
  have htri : ‖∑ ψ ∈ S, c ψ‖ ≤ ∑ ψ ∈ S, ‖c ψ‖ := norm_sum_le S c
  have hsum_le : ∑ ψ ∈ S, ‖c ψ‖ ≤ (S.card : ℝ) * ‖c χ‖ := by
    calc
      ∑ ψ ∈ S, ‖c ψ‖ ≤ ∑ _ψ ∈ S, ‖c χ‖ := Finset.sum_le_sum (fun ψ hψ => hmax ψ hψ)
      _ = (S.card : ℝ) * ‖c χ‖ := by simp
  have hcardR : (S.card : ℝ) = (ℓ : ℝ) - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]
    norm_num
  rw [hcardR] at hsum_le
  rw [div_le_iff₀ hℓ2_pos]
  linarith

/-- Exact upper-half Selberg–Hölder phase transition (`Theorem 1.3(3)`):
for every `0 < θ < 2`, `1 + θ / (2 - θ) = 2 / (2 - θ)`, strictly beating `IP-28` T2's
`4 / (4 - θ)` with exact positive gap `2 * θ / ((2 - θ) * (4 - θ)) > 0`, giving
`4/3 > 8/7` at GRH `θ = 1/2` and `2 > 4/3` at full EH `θ = 1`. -/
theorem selberg_holder_upper_half_phase_transition {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    (1 + θ / (2 - θ) = 2 / (2 - θ)) ∧
    (2 / (2 - θ) - 4 / (4 - θ) = 2 * θ / ((2 - θ) * (4 - θ))) ∧
    (4 / (4 - θ) < 2 / (2 - θ)) ∧
    -- Exact GRH (θ = 1/2) and full EH (θ = 1) benchmarks
    ((1 / 2 : ℚ) / (2 - 1 / 2) = 1 / 3 ∧
      2 / (2 - (1 / 2 : ℚ)) = 4 / 3 ∧
      4 / (4 - (1 / 2 : ℚ)) = 8 / 7 ∧
      (8 / 7 : ℚ) < 4 / 3) ∧
    ((1 : ℚ) / (2 - 1) = 1 ∧
      2 / (2 - (1 : ℚ)) = 2 ∧
      4 / (4 - (1 : ℚ)) = 4 / 3 ∧
      (4 / 3 : ℚ) < 2) := by
  have h2 : 2 - θ ≠ 0 := by linarith
  have h4 : 4 - θ ≠ 0 := by linarith
  have hgap : 2 / (2 - θ) - 4 / (4 - θ) = 2 * θ / ((2 - θ) * (4 - θ)) := by
    field_simp [h2, h4]
    ring
  have hgap_pos : 0 < 2 * θ / ((2 - θ) * (4 - θ)) := by
    have h2p : 0 < 2 - θ := by linarith
    have h4p : 0 < 4 - θ := by linarith
    positivity
  refine ⟨by field_simp [h2]; ring, hgap, by linarith, by norm_num, by norm_num⟩

/-- General finite-sum Selberg–Hölder `L^∞` lower bound without nonnegativity (`Theorem 1.3(3)`):
for any finite set `S`, nonnegative weights `w : ι → ℝ`, and arbitrary signed residual `h : ι → ℝ`
bounded by `|h i| ≤ M` on `S`, if `K₀ ≤ |∑ i ∈ S, h i * w i|` and
`∑ i ∈ S, w i = (2 / θ - 1) * K₀` (`K₀ > 0`, `0 < θ < 2`), then `θ / (2 - θ) ≤ M`. -/
theorem selberg_holder_linfty_lower_bound {ι : Type*}
    (S : Finset ι) (w h : ι → ℝ) {K₀ θ M : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hM : ∀ i ∈ S, |h i| ≤ M)
    (hK₀ : 0 < K₀) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hlb : K₀ ≤ |∑ i ∈ S, h i * w i|)
    (hwsum : ∑ i ∈ S, w i = (2 / θ - 1) * K₀) :
    θ / (2 - θ) ≤ M := by
  have h1 : |∑ i ∈ S, h i * w i| ≤ ∑ i ∈ S, |h i * w i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i ∈ S, |h i * w i| ≤ M * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_right (hM i hi) (hw i hi)
  have h3 : K₀ ≤ M * ((2 / θ - 1) * K₀) := by
    rw [hwsum] at h2
    linarith
  have h4 : 1 ≤ M * (2 / θ - 1) := by
    have h3' : 1 * K₀ ≤ (M * (2 / θ - 1)) * K₀ := by linarith
    exact le_of_mul_le_mul_right h3' hK₀
  have h2sub_pos : 0 < 2 - θ := by linarith
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have h2ne : 2 - θ ≠ 0 := ne_of_gt h2sub_pos
  have h5 : 2 / θ - 1 = (2 - θ) / θ := by field_simp [hθne]
  rw [h5] at h4
  have h6 : θ ≤ M * (2 - θ) := by
    have hmul := mul_le_mul_of_nonneg_right h4 (le_of_lt hθ0)
    have hrhs : M * ((2 - θ) / θ) * θ = M * (2 - θ) := by field_simp [hθne]
    linarith
  rw [div_le_iff₀ h2sub_pos]
  exact h6

/-- Exact Boolean sub-prime density cliff (`Theorem 1.3(2)`):
from the Selberg proportional upper-sieve inequality `(D_del / π_N) * ((4 / θ) * K) ≥ K`
(`π_N > 0`, `K > 0`, `θ > 0`), we obtain `D_del ≥ (θ / 4) * π_N` and
`π_N - D_del ≤ (1 - θ / 4) * π_N`; at GL(1) GRH `θ = 1/2`, `D_del ≥ π_N / 8` and
`π_N - D_del ≤ (7/8) * π_N`. -/
theorem boolean_subprime_density_cliff {D_del π_N K θ : ℝ}
    (hπ : 0 < π_N) (hK : 0 < K) (hθ : 0 < θ)
    (hsel : K ≤ (D_del / π_N) * ((4 / θ) * K)) :
    ((θ / 4) * π_N ≤ D_del) ∧
    (π_N - D_del ≤ (1 - θ / 4) * π_N) ∧
    (θ = 1 / 2 → π_N / 8 ≤ D_del ∧ π_N - D_del ≤ (7 / 8) * π_N) ∧
    (θ = 1 → π_N / 4 ≤ D_del ∧ π_N - D_del ≤ (3 / 4) * π_N) := by
  have h1 : 1 ≤ (D_del / π_N) * (4 / θ) := by
    have hsel' : 1 * K ≤ ((D_del / π_N) * (4 / θ)) * K := by linarith
    exact le_of_mul_le_mul_right hsel' hK
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hπne : π_N ≠ 0 := ne_of_gt hπ
  have hD : (θ / 4) * π_N ≤ D_del := by
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (θ / 4) * π_N by positivity)
    have hrhs : (D_del / π_N) * (4 / θ) * ((θ / 4) * π_N) = D_del := by
      field_simp [hθne, hπne]
    linarith
  refine ⟨hD, by linarith, ?_, ?_⟩
  · intro hhalf; subst hhalf; exact ⟨by linarith, by linarith⟩
  · intro hone; subst hone; exact ⟨by linarith, by linarith⟩

/-- Exact reflection-graph edge-noise and Dirichlet energy tautologies (`Theorem 3.3(3)`):
on any reflection-invariant finite set `S ⊆ {0, …, N}` (`∀ m ∈ S, N - m ∈ S ∧ m ≤ N`),
letting `E₂ = ∑ m ∈ S, f m ^ 2`, `r = ∑ m ∈ S, f m * f (N - m)`,
`T_edge ρ f m = ((1 + ρ) / 2) * f m + ((1 - ρ) / 2) * f (N - m)`, and
`E_refl = (1/2) * ∑ m ∈ S, (f m - f (N - m)) ^ 2`:
1. `∑ m ∈ S, f m * T_edge ρ f m = ((1 + ρ) / 2) * E₂ + ((1 - ρ) / 2) * r`,
2. `E_refl = E₂ - r ≥ 0` (hence `r ≤ E₂`),
3. When `r = 0`, `E_refl = E₂` and `∑ m ∈ S, f m * T_edge ρ f m = ((1 + ρ) / 2) * E₂`. -/
theorem reflection_graph_edge_noise_and_dirichlet_tautology
    (N : ℕ) (S : Finset ℕ) (hinv : ∀ m ∈ S, N - m ∈ S ∧ m ≤ N)
    (f : ℕ → ℝ) (ρ : ℝ) :
    let E₂ := ∑ m ∈ S, f m ^ 2
    let r := ∑ m ∈ S, f m * f (N - m)
    let T_edge : ℕ → ℝ := fun m => ((1 + ρ) / 2) * f m + ((1 - ρ) / 2) * f (N - m)
    let E_refl := (1 / 2 : ℝ) * ∑ m ∈ S, (f m - f (N - m)) ^ 2
    (∑ m ∈ S, f m * T_edge m = ((1 + ρ) / 2) * E₂ + ((1 - ρ) / 2) * r) ∧
    (E_refl = E₂ - r) ∧
    (0 ≤ E_refl ∧ r ≤ E₂) ∧
    (r = 0 → E_refl = E₂ ∧ ∑ m ∈ S, f m * T_edge m = ((1 + ρ) / 2) * E₂) := by
  dsimp only
  have hnoise :
      ∑ m ∈ S, f m * (((1 + ρ) / 2) * f m + ((1 - ρ) / 2) * f (N - m)) =
      ((1 + ρ) / 2) * (∑ m ∈ S, f m ^ 2) + ((1 - ρ) / 2) * (∑ m ∈ S, f m * f (N - m)) := by
    have hpt : ∀ m ∈ S,
        f m * (((1 + ρ) / 2) * f m + ((1 - ρ) / 2) * f (N - m)) =
        ((1 + ρ) / 2) * (f m ^ 2) + ((1 - ρ) / 2) * (f m * f (N - m)) := by
      intro m _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrefl_sq : ∑ m ∈ S, f (N - m) ^ 2 = ∑ m ∈ S, f m ^ 2 := by
    refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
    · intro m hm; exact (hinv m hm).1
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ ≤ N := (hinv m₁ hm₁).2
      have h2 : m₂ ≤ N := (hinv m₂ hm₂).2
      omega
    · intro m hm
      refine ⟨N - m, (hinv m hm).1, ?_⟩
      have hmle : m ≤ N := (hinv m hm).2
      omega
    · intro _ _; rfl
  have hdir :
      (1 / 2 : ℝ) * ∑ m ∈ S, (f m - f (N - m)) ^ 2 =
      (∑ m ∈ S, f m ^ 2) - (∑ m ∈ S, f m * f (N - m)) := by
    have hexp : ∀ m ∈ S, (f m - f (N - m)) ^ 2 =
        f m ^ 2 + f (N - m) ^ 2 - 2 * (f m * f (N - m)) := by
      intro m _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hrefl_sq]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ m ∈ S, (f m - f (N - m)) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
    intro m _
    exact sq_nonneg _
  refine ⟨hnoise, hdir, ⟨hnn, by linarith⟩, ?_⟩
  intro hr0
  exact ⟨by linarith, by rw [hnoise, hr0]; ring⟩

/-- Exact `H_D ⊕ H_D^perp` orthogonal-splitting anti-coherence threshold (`Theorem 4.1(3)`):
writing `r_U = I_par + I_perp` and `ρ_perp = I_perp / norm_perp` (`norm_perp > 0`),
`r_U = 0 ↔ ρ_perp = -(I_par / norm_perp)`, and for every `c : ℝ`,
`r_U > c * I_par ↔ ρ_perp > -(1 - c) * (I_par / norm_perp)`. -/
theorem minimal_hdperp_anticoherence_threshold {r_U I_par I_perp norm_perp c : ℝ}
    (hsplit : r_U = I_par + I_perp) (hnorm : 0 < norm_perp) :
    let ρ_perp := I_perp / norm_perp
    (r_U = 0 ↔ ρ_perp = -(I_par / norm_perp)) ∧
    (r_U > 0 ↔ ρ_perp > -(I_par / norm_perp)) ∧
    (r_U > c * I_par ↔ ρ_perp > -(1 - c) * (I_par / norm_perp)) := by
  dsimp only
  have hne : norm_perp ≠ 0 := ne_of_gt hnorm
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      have : I_perp = -I_par := by linarith
      rw [this, neg_div]
    · intro hρ
      have : I_perp = -I_par := by
        have := congrArg (fun t => t * norm_perp) hρ
        field_simp [hne] at this
        linarith
      linarith
  · constructor
    · intro hpos
      have hlt : -I_par < I_perp := by linarith
      have := div_lt_div_of_pos_right hlt hnorm
      rwa [neg_div] at this
    · intro hρ
      have hlt : -(I_par / norm_perp) * norm_perp < I_perp / norm_perp * norm_perp :=
        mul_lt_mul_of_pos_right hρ hnorm
      field_simp [hne] at hlt
      linarith
  · constructor
    · intro hgt
      have hlt : -(1 - c) * I_par < I_perp := by linarith
      have := div_lt_div_of_pos_right hlt hnorm
      have heq : (-(1 - c) * I_par) / norm_perp = -(1 - c) * (I_par / norm_perp) := by ring
      linarith
    · intro hρ
      have hlt : (-(1 - c) * (I_par / norm_perp)) * norm_perp < (I_perp / norm_perp) * norm_perp :=
        mul_lt_mul_of_pos_right hρ hnorm
      have hl : (-(1 - c) * (I_par / norm_perp)) * norm_perp = -(1 - c) * I_par := by
        field_simp [hne]
      have hr : (I_perp / norm_perp) * norm_perp = I_perp := by
        field_simp [hne]
      linarith

end NapIntegerParity

import IntegerParity.Sieve.SV91Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SV-94. Dual-direction cusp-pair `Attack B1`, Tier I-B `5x + 4y < 5` polygon, conditional `θ = 0` & spectral bridges

Exact rational-algebraic certificates for Wave 2 Track E (`SV-94`):
- Dual-direction cusp-pair Kuznetsov (`Attack B1`) anti-symmetry, sharp `-δ₀/4`
  exponent theorem, Holomorphic/Eisenstein domination, and explicit rational
  counterexamples proving `-δ₀/2` fails;
- Unconditional Tier I-B (`5x + 4y < 5`) polygon vertices, piecewise envelope,
  and exact rational areas (`Core I = 61375/608256 > 1/10`, `[6/25, 19/25]^2 =
  711317/951808`, symmetric area gain `127/215040`, Row 4 gain `33/71680`);
- Strictly isolated conditional `θ = 0` polygon vertices, areas (`Core I =
  3125/16128 = (25/16) * (125/1008)`, `[6/25, 19/25]^2 = 1031/1344`, gain
  `9/2240`), and coupled-`l` Weight-8 M4.2/M4.3 certificates reaching `8/7`;
- Exact conditional spectral bridge thresholds (`κ₆ < 1/6`, `κ_tw < 1/6`, and
  Burgess `κ₆ = 3/8 ↦ 64/119 < 6/11`).

No exponential-sum, spectral, or Selberg/Ramanujan estimate is assumed as an axiom.
-/

namespace SV94.AttackB1

/-! ## 1. Dual-direction cusp-pair `Attack B1` anti-symmetry & sharp `-δ₀/4` theorem -/

/-- Positive part `t₊ = max(0, t)` on `ℚ`. -/
def posPart (t : ℚ) : ℚ := max 0 t

/-- Forward `I_H4` exponent `E_H4^fwd(x, y, r, s)` from Theorem E.1 (`h = x + y - 1`). -/
def E_fwd (x y r s : ℚ) : ℚ :=
  let h := x + y - 1
  if 0 < y - x + r then
    (r + s - 1 / 2) + posPart (1 / 2 - r - s) / 2 +
      posPart (2 * h - r - s) / 4 + posPart (2 * (y - x) + r - s) / 4
  else x - 1

/-- Reverse `I_H4` exponent `E_H4^rev(x, y, r, s)` from Theorem E.1 (`h = x + y - 1`). -/
def E_rev (x y r s : ℚ) : ℚ :=
  let h := x + y - 1
  if 0 < x - y + s then
    (r + s - 1 / 2) + posPart (1 / 2 - r - s) / 2 +
      posPart (2 * h - r - s) / 4 + posPart (-(2 * (y - x) + r - s)) / 4
  else y - 1

/-- Exact anti-symmetry of the forward and reverse `K₄` arguments `2 k_dir - (r + s)`:
in at least one direction the `K₄` positive part vanishes identically. -/
theorem k4_antisymmetry (x y r s : ℚ) :
    2 * (y - x + r) - r - s = -(2 * (x - y + s) - r - s) ∧
    (posPart (2 * (y - x) + r - s) = 0 ∨ posPart (-(2 * (y - x) + r - s)) = 0) := by
  refine ⟨by ring, ?_⟩
  rcases le_total (2 * (y - x) + r - s) 0 with h | h
  · exact Or.inl (max_eq_left h)
  · exact Or.inr (max_eq_left (by linarith))

private theorem attackB1_branch_bound {h rs δ₀ : ℚ}
    (hδ : 0 ≤ δ₀) (h1 : rs ≤ 1 / 2 - δ₀) (h2 : rs ≤ 1 - 2 * h - δ₀) :
    (rs - 1 / 2) + posPart (1 / 2 - rs) / 2 + posPart (2 * h - rs) / 4 ≤ -δ₀ / 4 := by
  unfold posPart
  rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 / 2 - rs)]
  rcases le_total 0 (2 * h - rs) with hpos | hneg
  · rw [max_eq_right hpos]
    linarith
  · rw [max_eq_left hneg]
    linarith

/-- General dual-direction `Attack B1` exponent bound without lower bounds on `x, y`:
either the non-degenerate spectral branch achieves `≤ -δ₀ / 4`, or the degenerate
zero-frequency branch achieves `x - 1` or `y - 1`. -/
theorem attackB1_min_le_general {x y r s δ₀ : ℚ}
    (hδ : 0 ≤ δ₀) (hrs : r + s ≤ min (1 / 2) (1 - 2 * (x + y - 1)) - δ₀) :
    min (E_fwd x y r s) (E_rev x y r s) ≤ max (-δ₀ / 4) (max (x - 1) (y - 1)) := by
  have h1 : r + s ≤ 1 / 2 - δ₀ := by
    have := le_trans hrs (sub_le_sub_right (min_le_left _ _) δ₀)
    linarith
  have h2 : r + s ≤ 1 - 2 * (x + y - 1) - δ₀ := by
    have := le_trans hrs (sub_le_sub_right (min_le_right _ _) δ₀)
    linarith
  rcases le_total (2 * (y - x) + r - s) 0 with hdir | hdir
  · refine le_trans (min_le_left _ _) ?_
    unfold E_fwd
    split
    · have hzero : posPart (2 * (y - x) + r - s) = 0 := max_eq_left hdir
      rw [hzero]
      have hb := attackB1_branch_bound hδ h1 h2
      have hsimp :
          (r + s - 1 / 2) + posPart (1 / 2 - r - s) / 2 +
            posPart (2 * (x + y - 1) - r - s) / 4 + 0 / 4 =
          (r + s - 1 / 2) + posPart (1 / 2 - (r + s)) / 2 +
            posPart (2 * (x + y - 1) - (r + s)) / 4 := by
        ring_nf
      rw [hsimp]
      exact le_trans hb (le_max_left _ _)
    · exact le_trans (le_max_left (x - 1) (y - 1)) (le_max_right _ _)
  · refine le_trans (min_le_right _ _) ?_
    unfold E_rev
    split
    · have hzero : posPart (-(2 * (y - x) + r - s)) = 0 := max_eq_left (by linarith)
      rw [hzero]
      have hb := attackB1_branch_bound hδ h1 h2
      have hsimp :
          (r + s - 1 / 2) + posPart (1 / 2 - r - s) / 2 +
            posPart (2 * (x + y - 1) - r - s) / 4 + 0 / 4 =
          (r + s - 1 / 2) + posPart (1 / 2 - (r + s)) / 2 +
            posPart (2 * (x + y - 1) - (r + s)) / 4 := by
        ring_nf
      rw [hsimp]
      exact le_trans hb (le_max_left _ _)
    · exact le_trans (le_max_right (x - 1) (y - 1)) (le_max_right _ _)

/-- Sharp Theorem E.1 `-δ₀ / 4` exponent bound on the supercritical regime `x, y ≥ 1/2`:
whenever `r, s ≥ 0` satisfy `r + s ≤ min(1/2, 1 - 2h) - δ₀`, we have
`min(E_fwd, E_rev) ≤ -δ₀ / 4`. -/
theorem attackB1_min_le_neg_quarter {x y r s δ₀ : ℚ}
    (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ : 0 ≤ δ₀)
    (hrs : r + s ≤ min (1 / 2) (1 - 2 * (x + y - 1)) - δ₀) :
    min (E_fwd x y r s) (E_rev x y r s) ≤ -δ₀ / 4 := by
  have hgen := attackB1_min_le_general hδ hrs
  have h2 : r + s ≤ 1 - 2 * (x + y - 1) - δ₀ := by
    have := le_trans hrs (sub_le_sub_right (min_le_right _ _) δ₀)
    linarith
  have hx1 : x - 1 ≤ -δ₀ / 4 := by linarith
  have hy1 : y - 1 ≤ -δ₀ / 4 := by linarith
  exact le_trans hgen (max_le (le_refl _) (max_le hx1 hy1))

/-- Step 5 algebraic domination: in the chosen `Attack B1` direction (`2k - (r + s) ≤ 0`,
`k ≥ 0`, `r + s < 1/2`), the Holomorphic/Eisenstein `θ = 0` exponent is strictly
dominated by the Maass `I_H4` exponent. -/
theorem attackB1_holomorphic_domination {h rs k : ℚ}
    (hrs : rs < 1 / 2) (hk0 : 0 ≤ k) (hk : 2 * k - rs ≤ 0) :
    (rs - 1 / 2) + posPart (h - rs) / 2 + posPart (k - rs) / 2 <
      (rs - 1 / 2) + posPart (1 / 2 - rs) / 2 + posPart (2 * h - rs) / 4 := by
  unfold posPart
  rw [max_eq_left (by linarith : k - rs ≤ 0)]
  rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 / 2 - rs)]
  rcases le_total (h - rs) 0 with hh | hh
  · rw [max_eq_left hh]
    have hnonneg : (0 : ℚ) ≤ max 0 (2 * h - rs) := le_max_left _ _
    linarith
  · rw [max_eq_right hh]
    have hle : 2 * h - rs ≤ max 0 (2 * h - rs) := le_max_right _ _
    linarith

/-- Explicit rational counterexamples proving `-δ₀ / 2` fails and `-δ₀ / 4` is sharp:
(A) at `(3/5, 7/10, 19/200, 59/200)` with `δ₀ = 1/100` (`h = 3/10 > 1/4`),
`min(E_fwd, E_rev) = -1/400 = -δ₀ / 4 > -δ₀ / 2`;
(B) at `(3/5, 649/1000, 49/200, 49/200)` with `δ₀ = 1/100` (`h = 249/1000 < 1/4`),
`min(E_fwd, E_rev) = -3/1000 > -1/200 = -δ₀ / 2`. -/
theorem attackB1_neg_half_counterexamples :
    let δ₀ : ℚ := 1 / 100
    (19 / 200 + 59 / 200 = min (1 / 2) (1 - 2 * (3 / 5 + 7 / 10 - 1)) - δ₀ ∧
      min (E_fwd (3 / 5) (7 / 10) (19 / 200) (59 / 200))
          (E_rev (3 / 5) (7 / 10) (19 / 200) (59 / 200)) = -1 / 400 ∧
      -δ₀ / 2 < min (E_fwd (3 / 5) (7 / 10) (19 / 200) (59 / 200))
          (E_rev (3 / 5) (7 / 10) (19 / 200) (59 / 200))) ∧
    (49 / 200 + 49 / 200 = min (1 / 2) (1 - 2 * (3 / 5 + 649 / 1000 - 1)) - δ₀ ∧
      min (E_fwd (3 / 5) (649 / 1000) (49 / 200) (49 / 200))
          (E_rev (3 / 5) (649 / 1000) (49 / 200) (49 / 200)) = -3 / 1000 ∧
      -δ₀ / 2 < min (E_fwd (3 / 5) (649 / 1000) (49 / 200) (49 / 200))
          (E_rev (3 / 5) (649 / 1000) (49 / 200) (49 / 200))) := by
  norm_num [E_fwd, E_rev, posPart]

/-! ## 2. Unconditional Tier I-B `5x + 4y < 5` polygon vertices & exact rational areas -/

/-- Upper boundary of the new unconditional Tier I-B polygon `R_W2E^IB` on `1/2 ≤ x`:
replaces `SV-91`'s Type-I wall `2x + 5y < 4` by `5x + 4y < 5`. -/
def ceilingW2E_IB (x : ℚ) : ℚ :=
  min ((5 - 5 * x) / 4) (max ((121 / 32 - 5 * x) / 2) ((6 - 7 * x) / 4))

/-- Exact defining boundary line intersections for the four unconditional Tier I-B vertices
`V₀ = (1/2, 5/8)`, `V₁ = (41/80, 39/64)`, `V₂ = (25/48, 113/192)`, `V₃ = (6/11, 6/11)`. -/
theorem tier_IB_vertices_lines :
    (5 * (1 / 2 : ℚ) + 4 * (5 / 8) = 5 ∧ 7 * (1 / 2 : ℚ) + 4 * (5 / 8) = 6 ∧
      ceilingW2E_IB (1 / 2) = 5 / 8) ∧
    (5 * (41 / 80 : ℚ) + 4 * (39 / 64) = 5 ∧ 5 * (41 / 80 : ℚ) + 2 * (39 / 64) = 121 / 32 ∧
      ceilingW2E_IB (41 / 80) = 39 / 64) ∧
    (5 * (25 / 48 : ℚ) + 2 * (113 / 192) = 121 / 32 ∧ 7 * (25 / 48 : ℚ) + 4 * (113 / 192) = 6 ∧
      ceilingW2E_IB (25 / 48) = 113 / 192) ∧
    (7 * (6 / 11 : ℚ) + 4 * (6 / 11) = 6 ∧ ceilingW2E_IB (6 / 11) = 6 / 11) := by
  norm_num [ceilingW2E_IB]

/-- Exact piecewise affine formulas for `ceilingW2E_IB` between `1/2`, `41/80`, `25/48`, `6/11`,
and diagonal crossing at `6/11`. -/
theorem exact_envelope_W2E_IB (x : ℚ) :
    (1 / 2 ≤ x → x ≤ 41 / 80 → ceilingW2E_IB x = (5 - 5 * x) / 4) ∧
    (41 / 80 ≤ x → x ≤ 25 / 48 → ceilingW2E_IB x = (121 / 32 - 5 * x) / 2) ∧
    (25 / 48 ≤ x → ceilingW2E_IB x = (6 - 7 * x) / 4) ∧
    (1 / 2 ≤ x → (x < ceilingW2E_IB x ↔ x < 6 / 11)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2
    rw [ceilingW2E_IB, max_eq_left (by linarith), min_eq_left (by linarith)]
  · intro h1 h2
    rw [ceilingW2E_IB, max_eq_left (by linarith), min_eq_right (by linarith)]
  · intro h1
    rw [ceilingW2E_IB, max_eq_right (by linarith), min_eq_right (by linarith)]
  · intro hx
    rw [ceilingW2E_IB, lt_min_iff, lt_max_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩ <;> linarith
    · intro hlt
      exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Exact rational polygon ratios and symmetric area gains for unconditional `SV-94` Tier I-B
and Row 4 (`I_H4 + I_DI + B1`) over `SV-91`. -/
theorem tier_IB_W2E_exact_areas :
    let left :=
      SV91.Geometry.strip (6 / 25) (19 / 25) (43 / 100) (19 / 25) +
      SV91.Geometry.strip (43 / 100) (19 / 25) (1 / 2) (2 / 3)
    let rightSV91 :=
      SV91.Geometry.strip (1 / 2) (3 / 5) (349 / 672) (199 / 336) +
      SV91.Geometry.strip (349 / 672) (199 / 336) (25 / 48) (113 / 192) +
      SV91.Geometry.strip (25 / 48) (113 / 192) (6 / 11) (6 / 11)
    let rightW2E :=
      SV91.Geometry.strip (1 / 2) (5 / 8) (41 / 80) (39 / 64) +
      SV91.Geometry.strip (41 / 80) (39 / 64) (25 / 48) (113 / 192) +
      SV91.Geometry.strip (25 / 48) (113 / 192) (6 / 11) (6 / 11)
    let rightRow4 :=
      SV91.Geometry.strip (1 / 2) (5 / 8) (6 / 11) (6 / 11)
    rightW2E / (37 / 50 - 1 / 2) ^ 2 = 61375 / 608256 ∧
    (1 / 10 : ℚ) < 61375 / 608256 ∧
    (514625 / 5677056 : ℚ) < 61375 / 608256 ∧
    (left + rightW2E) / (19 / 25 - 6 / 25) ^ 2 = 711317 / 951808 ∧
    rightW2E - rightSV91 = 127 / 215040 ∧
    rightRow4 / (37 / 50 - 1 / 2) ^ 2 = 625 / 6336 ∧
    (left + rightRow4) / (19 / 25 - 6 / 25) ^ 2 = 66643 / 89232 ∧
    rightRow4 - rightSV91 = 33 / 71680 := by
  norm_num [SV91.Geometry.strip]

/-! ## 3. Strictly isolated conditional `θ = 0` polygon & coupled-`l` Weight-8 `8/7` certificates -/

/-- Upper boundary of the strictly isolated conditional `θ = 0` polygon `R_W2E^(θ=0)`. -/
def ceilingW2E_theta0 (x : ℚ) : ℚ :=
  min ((13 - 8 * x) / 14) ((4 - 4 * x) / 3)

/-- Exact defining boundary line intersections for the strictly isolated conditional `θ = 0`
vertices `T₀ = (1/2, 9/14)`, `T₁ = (17/32, 5/8)`, `T₂ = (4/7, 4/7)`. -/
theorem theta0_vertices_lines :
    (8 * (1 / 2 : ℚ) + 14 * (9 / 14) = 13 ∧ ceilingW2E_theta0 (1 / 2) = 9 / 14) ∧
    (8 * (17 / 32 : ℚ) + 14 * (5 / 8) = 13 ∧ 4 * (17 / 32 : ℚ) + 3 * (5 / 8) = 4 ∧
      ceilingW2E_theta0 (17 / 32) = 5 / 8) ∧
    (4 * (4 / 7 : ℚ) + 3 * (4 / 7) = 4 ∧ ceilingW2E_theta0 (4 / 7) = 4 / 7) := by
  norm_num [ceilingW2E_theta0]

/-- Exact rational areas and exact `+56.25%` (`25/16`) Core I jump for the strictly isolated
conditional `θ = 0` polygon over `SV-91` (`θ = 0`). -/
theorem theta0_W2E_exact_areas :
    let left :=
      SV91.Geometry.strip (6 / 25) (19 / 25) (43 / 100) (19 / 25) +
      SV91.Geometry.strip (43 / 100) (19 / 25) (1 / 2) (2 / 3)
    let rightSV91_t0 :=
      SV91.Geometry.strip (1 / 2) (3 / 5) (4 / 7) (4 / 7)
    let rightW2E_t0 :=
      SV91.Geometry.strip (1 / 2) (9 / 14) (17 / 32) (5 / 8) +
      SV91.Geometry.strip (17 / 32) (5 / 8) (4 / 7) (4 / 7)
    rightSV91_t0 / (37 / 50 - 1 / 2) ^ 2 = 125 / 1008 ∧
    rightW2E_t0 / (37 / 50 - 1 / 2) ^ 2 = 3125 / 16128 ∧
    (3125 / 16128 : ℚ) = (25 / 16) * (125 / 1008) ∧
    (left + rightW2E_t0) / (19 / 25 - 6 / 25) ^ 2 = 1031 / 1344 ∧
    rightW2E_t0 - rightSV91_t0 = 9 / 2240 := by
  norm_num [SV91.Geometry.strip]

/-- Strictly isolated conditional `θ = 0` hyperbola containment: on `[1/2, 4/7]`,
the full `8/7` hyperbola `y = 8/7 - x` lies on or below `ceilingW2E_theta0 x`. -/
theorem theta0_hyperbola_eight_sevenths {x : ℚ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 4 / 7) :
    8 / 7 - x ≤ ceilingW2E_theta0 x := by
  rw [ceilingW2E_theta0, le_min_iff]
  constructor <;> linarith

/-- Coupled-`l` Weight-8 M4.2/M4.3 exact rational certificates reaching the diagonal limit `8/7`:
`x₀ = (2/5)/(1 + 2/5) = 2/7`, `y_min + x₀/2 = 6/7 + 1/7 = 1`, large-`w` exponent
`(3/2)(2/7) - 1/2 = -1/14 < 0`, and M4.3 `m`-length `5/7 - 1/5 = 18/35 > 1/2`. -/
theorem theta0_weight8_coupled_l_certificates :
    let x₀ : ℚ := (2 / 5) / (1 + 2 / 5)
    let y_min : ℚ := 8 / 7 - x₀
    x₀ = 2 / 7 ∧
    y_min = 6 / 7 ∧
    y_min + x₀ / 2 = 1 ∧
    (3 / 2 : ℚ) * x₀ - 1 / 2 = -1 / 14 ∧
    (3 / 2 : ℚ) * x₀ - 1 / 2 < 0 ∧
    (1 - x₀) - 1 / 5 = 18 / 35 ∧
    (1 / 2 : ℚ) < (1 - x₀) - 1 / 5 := by
  norm_num

/-! ## 4. Conditional spectral bridge thresholds past `6/11` -/

/-- Bridge 1 (`6`th moment of `L(1/2 + it, f)` on `Γ₀(r₁)`): the diagonal exponent
`16 / (29 + 2 κ₆)` beats `6/11` iff `κ₆ < 1/6`. -/
theorem bridge1_threshold {κ₆ : ℚ} (hden : -29 / 2 < κ₆) :
    16 / (29 + 2 * κ₆) > 6 / 11 ↔ κ₆ < 1 / 6 := by
  have hpos : (0 : ℚ) < 29 + 2 * κ₆ := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Bridge 1 exact benchmarks: Lindelöf `κ₆ = 0 ↦ 16/29 > 6/11`, while published
arbitrary-level Maass Burgess subconvexity `κ₆ = 3/8` gives `64/119 < 6/11`. -/
theorem bridge1_benchmarks :
    16 / (29 + 2 * (0 : ℚ)) = 16 / 29 ∧
    (6 / 11 : ℚ) < 16 / 29 ∧
    16 / (29 + 2 * (3 / 8 : ℚ)) = 64 / 119 ∧
    (64 / 119 : ℚ) < 6 / 11 := by
  norm_num

/-- Bridge 2 (twisted `2`nd moment on `Γ₀(r₁)`): the diagonal exponent
`4 / (7 + 2 κ_tw)` beats `6/11` iff `κ_tw < 1/6`. -/
theorem bridge2_threshold {κ_tw : ℚ} (hden : -7 / 2 < κ_tw) :
    4 / (7 + 2 * κ_tw) > 6 / 11 ↔ κ_tw < 1 / 6 := by
  have hpos : (0 : ℚ) < 7 + 2 * κ_tw := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Bridge 2 Lindelöf benchmark: `κ_tw = 0 ↦ 4/7 > 6/11`. -/
theorem bridge2_lindelof :
    4 / (7 + 2 * (0 : ℚ)) = 4 / 7 ∧ (6 / 11 : ℚ) < 4 / 7 := by
  norm_num

end SV94.AttackB1

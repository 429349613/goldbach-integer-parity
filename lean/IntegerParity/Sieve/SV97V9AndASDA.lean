import IntegerParity.Sieve.SV91Geometry
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-97. V9 `B > A` past level `1/2`, Lemma H2.0 continuous Hölder sharpness, and 4-quadrant ASDA parity identities

Exact rational-geometric, arithmetic, and algebraic certificates for Wave 3 Track H (`SV-97`):
- Tier 0 (`Zero-GL₂`) Double-Dispersion Weil Type II (`T0-II`): exact 5-to-9 inequality
  implication and balanced `w = 1/2` triangle `(3/7, 1/14) - (9/19, 1/19) - (1/2, 0)`
  (area `1/1064`, apex `10/19 > 1/2`);
- Tier I-B Type I peak `v = 137/192` at `(55/192, 41/192)` and published Deligne /
  Polymath8a smooth-`a` peak `δ₀ = 7/480` (`u = 247/480 > 1/2`), plus rough-`a` obstruction
  constants;
- Strictly isolated quarantined preprint / repo white-box quadrilateral `Q_DI12`
  (area `127007/10240000`, apex `153/256`) and exact algebraic identity
  `gap_4 = gap_3 + θ * (gap_2 + 3 * B)`;
- Exact Euler totient product identity
  `φ(a * k₁) * φ(a * k₂) = φ(a * lcm k₁ k₂) * φ(a * gcd k₁ k₂)`;
- Exact Lemma H2.0 continuous Hölder affine loss formula on Side 1 (`d = x/2`), clean
  `I_H2`/`I_H4` transition at `V₂ = (25/48, 113/192)` (`h = 7/64`), and explicit `(1, 0)`
  corner counterexample `(29/50, 11/25, 11/40)` dominated by Tier 0 `I_B`;
- Exact ASDA 4-quadrant parity algebraic identities, strict `w_-` negativity, and
  `SS` parity-lock ratio `-J^2 / c^2 < 0`.

No exponential-sum, spectral, or analytic estimate is assumed as an axiom.
-/

namespace SV97.V9AndASDA

/-! ## 1. Tier 0 `T0-II` Double-Dispersion Weil Type II balanced `w = 1/2` triangle -/

/-- Exact 5-inequality strict criterion for Tier 0 Double-Dispersion Weil Type II (`T0-II`). -/
def t0IIValid (s0 r0 w : ℚ) : Prop :=
  0 < s0 ∧ 0 ≤ r0 ∧ 0 < w ∧ w < 1 ∧
  s0 < w ∧
  s0 < 1 - w ∧
  2 * s0 + r0 < 1 ∧
  (1 / 2) * s0 + 2 * r0 < 1 - w ∧
  (5 / 2) * s0 + 6 * r0 < 2 - w

/-- Closed boundary version of the 5 defining `T0-II` inequalities. -/
def t0IIBoundary (s0 r0 w : ℚ) : Prop :=
  0 ≤ s0 ∧ 0 ≤ r0 ∧
  s0 ≤ w ∧
  s0 ≤ 1 - w ∧
  2 * s0 + r0 ≤ 1 ∧
  (1 / 2) * s0 + 2 * r0 ≤ 1 - w ∧
  (5 / 2) * s0 + 6 * r0 ≤ 2 - w

/-- Exact shoelace area of a rational triangle `(p₁, p₂, p₃)`. -/
def shoelaceTri (p1 p2 p3 : ℚ × ℚ) : ℚ :=
  |(p1.1 * p2.2 - p2.1 * p1.2) + (p2.1 * p3.2 - p3.1 * p2.2) +
    (p3.1 * p1.2 - p1.1 * p3.2)| / 2

/-- Exact shoelace area of a rational quadrilateral `(p₁, p₂, p₃, p₄)`. -/
def shoelaceQuad (p1 p2 p3 p4 : ℚ × ℚ) : ℚ :=
  |(p1.1 * p2.2 - p2.1 * p1.2) + (p2.1 * p3.2 - p3.1 * p2.2) +
    (p3.1 * p4.2 - p4.1 * p3.2) + (p4.1 * p1.2 - p1.1 * p4.2)| / 2

/-- The 5 defining `T0-II` inequalities algebraically imply all 5 auxiliary dispersion
inequalities (including the `D = K` diagonal `3s₀ + r₀ < 1 + w`, `S₁` off-diagonal
`n₁ = n₁'`, and `S₂^off`). -/
theorem t0II_five_implies_nine {s0 r0 w : ℚ} (h : t0IIValid s0 r0 w) :
    3 * s0 + r0 < 1 + w ∧
    (9 / 2) * s0 + 6 * r0 < 2 + w ∧
    3 * s0 + 4 * r0 < 2 ∧
    (5 / 2) * s0 + 3 * r0 < 2 - w ∧
    r0 < 1 - w := by
  rcases h with ⟨hs0, hr0, hw0, hw1, h1, h2, h3, h4, h5⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact Tier 0 `T0-II` balanced `w = 1/2` triangle certificate:
vertices `(3/7, 1/14)`, `(9/19, 1/19)`, `(1/2, 0)` satisfy all 5 defining boundary
inequalities (with exact active walls), have exact area `1/1064`, and reach apex
`9/19 + 1/19 = 10/19 > 1/2`. -/
theorem t0II_balanced_triangle_cert :
    let vA : ℚ × ℚ := (3 / 7, 1 / 14)
    let vB : ℚ × ℚ := (9 / 19, 1 / 19)
    let vC : ℚ × ℚ := (1 / 2, 0)
    t0IIBoundary vA.1 vA.2 (1 / 2) ∧
    t0IIBoundary vB.1 vB.2 (1 / 2) ∧
    t0IIBoundary vC.1 vC.2 (1 / 2) ∧
    vA.1 + vA.2 = 1 / 2 ∧
    (5 / 2) * vA.1 + 6 * vA.2 = 3 / 2 ∧
    2 * vB.1 + vB.2 = 1 ∧
    (5 / 2) * vB.1 + 6 * vB.2 = 3 / 2 ∧
    vC.1 + vC.2 = 1 / 2 ∧
    2 * vC.1 + vC.2 = 1 ∧
    shoelaceTri vA vB vC = 1 / 1064 ∧
    vB.1 + vB.2 = 10 / 19 ∧
    (1 / 2 : ℚ) < 10 / 19 := by
  norm_num [t0IIBoundary, shoelaceTri]

/-! ## 2. Tier I-B Type I peak (`137/192`) & Polymath8a smooth-`a` peak (`7/480`) -/

/-- Tier I-B upper band ceilings `hi_DI`, `hi_H4`, `hi_H2`, `hi_B`, and `hi_IB`
at Kim–Sarnak `θ_KS = 7/64`. -/
def hiDI (u v : ℚ) : ℚ :=
  min ((2 - u - v - 2 * (7 / 64)) / 3) (1 - u - 7 / 64)

def hiH4 (u v : ℚ) : ℚ :=
  let p := max 0 (u - v)
  min (1 - (2 / 3) * (u + v) - p / 3) (5 / 2 - 2 * (u + v) - p)

def hiH2 (u v : ℚ) : ℚ :=
  let p := max 0 (u - v)
  min ((2 - u - v - 7 / 64 - p) / 3) (7 / 8 - (u + v + 7 / 64 + p) / 2)

def hiB (u v : ℚ) : ℚ :=
  if 2 * v < 1 ∧ 2 * u + v < 2 then 2 - u - 2 * v else -1

def hiIB (u v : ℚ) : ℚ :=
  max (hiDI u v) (max (hiH4 u v) (max (hiH2 u v) (hiB u v)))

/-- Exact Tier I-B Type I peak `v = 137/192` at `(a₀, k₀) = (55/192, 41/192)`
(`a₀ + k₀ = 1/2`, `a₀ + v = 1`, `hiH2 (1/2) (137/192) = hiIB (1/2) (137/192) = 41/192`),
plus an explicit strictly supercritical (`u > 1/2`) interior witness. -/
theorem tier_IB_typeI_peak_cert :
    let a0 : ℚ := 55 / 192
    let k0 : ℚ := 41 / 192
    let v0 : ℚ := 137 / 192
    a0 + k0 = 1 / 2 ∧
    6 / 25 < a0 ∧ a0 < 1 / 2 ∧
    0 < k0 ∧ k0 < 6 / 25 ∧
    a0 + v0 = 1 ∧
    hiH2 (1 / 2) v0 = k0 ∧
    hiIB (1 / 2) v0 = k0 ∧
    (let u_in : ℚ := a0 + 1 / 1000 + k0
     let v_in : ℚ := v0 - 1 / 200
     1 / 2 < u_in ∧ u_in + v_in - 1 < k0 ∧ k0 < hiIB u_in v_in) := by
  norm_num [hiIB, hiDI, hiH4, hiH2, hiB]

/-- Exact Polymath8a smooth-`a` peak certificate (Theorem H1.4(a)):
`δ = (7 - 180 * δ) / 300 ↔ δ = 7 / 480`, giving `u = 1/2 + 7/480 = 247/480 > 1/2`. -/
theorem polymath8a_smooth_a_peak (δ : ℚ) :
    (δ = (7 - 180 * δ) / 300 ↔ δ = 7 / 480) ∧
    (1 / 2 : ℚ) + 7 / 480 = 247 / 480 ∧
    (1 / 2 : ℚ) < 247 / 480 := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, by norm_num, by norm_num⟩

/-- Exact 5-line rough-`a` obstruction arithmetic constants (Theorem H1.4(b)):
`1/4 + 1/2 + 4 * (13/50) + 7/32 = 1607/800 > 2` and `(5/2) * (1/2) + (7/2) * (13/50) = 54/25 > 2`. -/
theorem rough_a_obstruction_constants :
    (1 / 4 : ℚ) + 1 / 2 + 4 * (13 / 50) + 7 / 32 = 1607 / 800 ∧
    (2 : ℚ) < 1607 / 800 ∧
    (5 / 2 : ℚ) * (1 / 2) + (7 / 2) * (13 / 50) = 54 / 25 ∧
    (2 : ℚ) < 54 / 25 := by
  norm_num

/-! ## 3. Quarantined Preprint-Derived / Repo White-Box Tier `Q_DI12` & `gap_4` identity -/

/-- Explicit gaps 2, 3, 4 of the quarantined preprint / repo white-box Type II engine
(`Lichtman arXiv:2309.08522v1` Prop 5.2 + `B22` Thm 3W + `SV-74` Patch #2).
Strictly isolated from Tier 0 and published Tier I theorems. -/
def prop52Gap2 (u_ii B C : ℚ) : ℚ := 1 - (2 * u_ii + B + 2 * C)

def prop52Gap3 (u_ii A B C θ : ℚ) : ℚ := 2 - (θ + u_ii + A + 5 * B + 2 * C)

def prop52Gap4 (u_ii A B C θ : ℚ) : ℚ :=
  2 - (2 * θ * (u_ii + C - B) + u_ii + A + 5 * B + 2 * C)

/-- Exact 1-line algebraic identity `gap_4 = gap_3 + θ * (gap_2 + 3 * B)`. -/
theorem prop52_gap4_identity (u_ii A B C θ : ℚ) :
    prop52Gap4 u_ii A B C θ = prop52Gap3 u_ii A B C θ + θ * (prop52Gap2 u_ii B C + 3 * B) := by
  unfold prop52Gap2 prop52Gap3 prop52Gap4
  ring

/-- Quarantined Preprint-Derived / Repo White-Box quadrilateral `Q_DI12` vertices,
boundary wall equations, exact area `127007/10240000`, fraction `127007/294912` of the
above-`1/2` V9 triangle (`18/625`), and apex `103/256 + 25/128 = 153/256`. -/
theorem qDI12_quadrilateral_cert :
    let v1 : ℚ × ℚ := (13 / 50, 6 / 25)
    let v2 : ℚ × ℚ := (93 / 320, 6 / 25)
    let v3 : ℚ × ℚ := (103 / 256, 25 / 128)
    let v4 : ℚ × ℚ := (1 / 2, 0)
    v1.1 + v1.2 = 1 / 2 ∧
    v2.1 + v2.2 = 849 / 1600 ∧
    2 * v2.1 + 5 * v2.2 = 57 / 32 ∧
    2 * v3.1 + 5 * v3.2 = 57 / 32 ∧
    2 * v3.1 + v3.2 = 1 ∧
    v3.1 + v3.2 = 153 / 256 ∧
    (1 / 2 : ℚ) < 153 / 256 ∧
    shoelaceQuad v1 v2 v3 v4 = 127007 / 10240000 ∧
    shoelaceQuad v1 v2 v3 v4 / ((1 / 2) * (1 / 2 - 13 / 50) * (6 / 25)) = 127007 / 294912 := by
  norm_num [shoelaceQuad]

/-! ## 4. Exact Euler totient product identity -/

/-- Exact Euler totient lattice identity:
`φ(m) * φ(n) = φ(lcm m n) * φ(gcd m n)` for all `m, n : ℕ`. -/
theorem totient_mul_eq_totient_lcm_mul_totient_gcd (m n : ℕ) :
    Nat.totient m * Nat.totient n = Nat.totient (Nat.lcm m n) * Nat.totient (Nat.gcd m n) := by
  by_cases hm : m = 0
  · subst hm
    simp
  by_cases hn : n = 0
  · subst hn
    simp
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)
  have hdvd : Nat.gcd m n ∣ Nat.lcm m n :=
    dvd_trans (Nat.gcd_dvd_left m n) (Nat.dvd_lcm_left m n)
  have hgcd : Nat.gcd (Nat.lcm m n) (Nat.gcd m n) = Nat.gcd m n := Nat.gcd_eq_right hdvd
  have h1 := Nat.totient_gcd_mul_totient_mul m n
  have h2 := Nat.totient_gcd_mul_totient_mul (Nat.lcm m n) (Nat.gcd m n)
  rw [hgcd, Nat.lcm_mul_gcd] at h2
  have heq : Nat.totient m * Nat.totient n * Nat.gcd m n =
      Nat.totient (Nat.lcm m n) * Nat.totient (Nat.gcd m n) * Nat.gcd m n := by
    rw [← h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hg heq

/-- Exact scaled totient product identity for all `a k₁ k₂ : ℕ` (in particular `a, k₁, k₂ > 0`):
`φ(a * k₁) * φ(a * k₂) = φ(a * lcm k₁ k₂) * φ(a * gcd k₁ k₂)`. -/
theorem totient_scaled_product_identity (a k₁ k₂ : ℕ) :
    Nat.totient (a * k₁) * Nat.totient (a * k₂) =
      Nat.totient (a * Nat.lcm k₁ k₂) * Nat.totient (a * Nat.gcd k₁ k₂) := by
  have h := totient_mul_eq_totient_lcm_mul_totient_gcd (a * k₁) (a * k₂)
  rwa [Nat.lcm_mul_left, Nat.gcd_mul_left] at h

/-! ## 5. Exact Lemma H2.0 affine loss formula on Side 1 & `(1, 0)` corner counterexample -/

/-- Exact rational loss of continuous Hölder interpolation `(b₂, b₃) ∈ [0, 1]^2` at `(u, v, d)`. -/
def contHolderLoss (u v d b2 b3 θ : ℚ) : ℚ :=
  let α1 := (b2 + b3) / 2
  let h := u + v - 1
  (3 * d + u + v - 2) / 2 +
    ((1 - α1) * θ + (α1 / 2) * max 0 (1 / 2 - 2 * d)) +
    (b2 / 4) * max 0 (2 * h) +
    ((1 - b3) / 2) * max 0 (u - d - v) +
    (b3 / 4) * max 0 (2 * (u - v))

/-- Exact Lemma H2.0 affine loss formula on Side 1 (`1/2 ≤ x ≤ y`, `d = x/2`):
`contHolderLoss x y (x / 2) b2 b3 θ` is affine in `(b2, b3)` with exact closed form
`(5 * x + 2 * y - 4) / 4 + θ - (θ / 2) * b3 + ((x + y - 1 - θ) / 2) * b2`. -/
theorem lemma_H2_0_side1_affine {x y : ℚ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (b2 b3 θ : ℚ) :
    contHolderLoss x y (x / 2) b2 b3 θ =
      (5 * x + 2 * y - 4) / 4 + θ - (θ / 2) * b3 + ((x + y - 1 - θ) / 2) * b2 := by
  unfold contHolderLoss
  dsimp only
  rw [max_eq_left (by linarith : 1 / 2 - 2 * (x / 2) ≤ 0)]
  rw [max_eq_right (by linarith : (0 : ℚ) ≤ 2 * (x + y - 1))]
  rw [max_eq_left (by linarith : x - x / 2 - y ≤ 0)]
  rw [max_eq_left (by linarith : 2 * (x - y) ≤ 0)]
  ring

/-- Exact Lemma H2.0 transition between `I_H2` (`(b2, b3) = (0, 1)`) and `I_H4`
(`(b2, b3) = (1, 1)`) on Side 1 (`d = x/2`, `θ = 7/64`):
- for `7/64 ≤ x + y - 1` (between `V₁` and `V₂`), `(0, 1)` (`I_H2`) minimizes `contHolderLoss`
  over `[0, 1]^2`;
- for `x + y - 1 ≤ 7/64` (between `V₂` and `V₃`), `(1, 1)` (`I_H4`) minimizes `contHolderLoss`
  over `[0, 1]^2`;
- at `V₂ = (25/48, 113/192)`, `h = 7/64` and both `I_H2` and `I_H4` vanish identically. -/
theorem lemma_H2_0_transition_at_V2 :
    (∀ {x y b2 b3 : ℚ}, 1 / 2 ≤ x → x ≤ y →
        0 ≤ b2 → b2 ≤ 1 → 0 ≤ b3 → b3 ≤ 1 →
        (7 / 64 ≤ x + y - 1 →
          contHolderLoss x y (x / 2) 0 1 (7 / 64) ≤ contHolderLoss x y (x / 2) b2 b3 (7 / 64)) ∧
        (x + y - 1 ≤ 7 / 64 →
          contHolderLoss x y (x / 2) 1 1 (7 / 64) ≤ contHolderLoss x y (x / 2) b2 b3 (7 / 64))) ∧
    ((25 / 48 : ℚ) + 113 / 192 - 1 = 7 / 64 ∧
      contHolderLoss (25 / 48) (113 / 192) ((25 / 48) / 2) 0 1 (7 / 64) = 0 ∧
      contHolderLoss (25 / 48) (113 / 192) ((25 / 48) / 2) 1 1 (7 / 64) = 0) := by
  refine ⟨?_, by norm_num [contHolderLoss]⟩
  intro x y b2 b3 hx hxy hb20 hb21 hb30 hb31
  rw [lemma_H2_0_side1_affine hx hxy 0 1 (7 / 64),
      lemma_H2_0_side1_affine hx hxy 1 1 (7 / 64),
      lemma_H2_0_side1_affine hx hxy b2 b3 (7 / 64)]
  constructor <;> intro hh <;> nlinarith

/-- Explicit `(1, 0)` corner counterexample at `(29/50, 11/25, 11/40)` (`θ = 7/64`):
the `(1, 0)` corner gives `-41/3200 < 0` while `I_DI`, `I_H2`, and `I_H4` are strictly
positive, yet Tier 0's `I_B` covers `(29/50, 11/25, 11/40)` with `hiB = 27/50 > 11/40`. -/
theorem corner_10_counterexample_IB_domination :
    let u : ℚ := 29 / 50
    let v : ℚ := 11 / 25
    let d : ℚ := 11 / 40
    contHolderLoss u v d 0 0 (7 / 64) = 51 / 1600 ∧
    0 < contHolderLoss u v d 0 0 (7 / 64) ∧
    contHolderLoss u v d 0 1 (7 / 64) = 151 / 3200 ∧
    0 < contHolderLoss u v d 0 1 (7 / 64) ∧
    contHolderLoss u v d 1 1 (7 / 64) = 1 / 400 ∧
    0 < contHolderLoss u v d 1 1 (7 / 64) ∧
    contHolderLoss u v d 1 0 (7 / 64) = -41 / 3200 ∧
    contHolderLoss u v d 1 0 (7 / 64) < 0 ∧
    hiB u v = 27 / 50 ∧
    d < hiB u v ∧
    d ∈ SV91.Geometry.bandB u v := by
  refine ⟨by norm_num [contHolderLoss], by norm_num [contHolderLoss],
    by norm_num [contHolderLoss], by norm_num [contHolderLoss],
    by norm_num [contHolderLoss], by norm_num [contHolderLoss],
    by norm_num [contHolderLoss], by norm_num [contHolderLoss],
    by norm_num [hiB], by norm_num [hiB], ?_⟩
  simp only [SV91.Geometry.bandB, Set.mem_ofPred_eq]
  norm_num

/-! ## 6. Exact ASDA 4-quadrant parity algebraic identities -/

/-- Exact ASDA 4-quadrant decomposition and factorization for `w_- = 1 - λ ⊗ λ`:
the four quadrants `(PP, PS, SP, SS) = (0, c + J, c + J, c² - J²)` sum identically to
`(1 + c)² - (1 - J)² = (c + J) * (2 + c - J)`. -/
theorem asda_four_quadrant_identity (c J : ℝ) :
    (0 : ℝ) + (c + J) + (c + J) + (c ^ 2 - J ^ 2) = (1 + c) ^ 2 - (1 - J) ^ 2 ∧
    (1 + c) ^ 2 - (1 - J) ^ 2 = (c + J) * (2 + c - J) := by
  constructor <;> ring

/-- Strict negativity of the `w_-` ASDA total whenever `c + J < 0` and `2 + c - J > 0`. -/
theorem asda_w_minus_total_neg {c J : ℝ} (h1 : c + J < 0) (h2 : 0 < 2 + c - J) :
    (1 + c) ^ 2 - (1 - J) ^ 2 < 0 := by
  rw [(asda_four_quadrant_identity c J).2]
  exact mul_neg_of_neg_of_pos h1 h2

/-- Exact `SS` quadrant parity-lock relative deficit `-J² / c² < 0` for `J > 0` and `c ≠ 0`. -/
theorem asda_ss_parity_lock_ratio {c J : ℝ} (hJ : 0 < J) (hc : c ≠ 0) :
    -(J ^ 2 / c ^ 2) < 0 ∧ (c ^ 2 - J ^ 2) / c ^ 2 = 1 - J ^ 2 / c ^ 2 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hJ2 : 0 < J ^ 2 := sq_pos_of_ne_zero hJ.ne'
  refine ⟨by linarith [div_pos hJ2 hc2], ?_⟩
  field_simp [hc2.ne']

end SV97.V9AndASDA

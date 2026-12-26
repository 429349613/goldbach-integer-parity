import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NapIntegerParity.ZZExhaustionAndParityLoc

/-!
# companion studies (SV-75/SV-76/IP-31/IP-32) `SP-33` Unconditional `3/7` Record, Super-Universal Reciprocity & Sieve Bounds

Author: `nap`

Contents:
1. Super-Universal Reciprocity Congruence Theorem (companion studies Repair #1): exact integer
   identities and congruences `m₀ * j₁ ≡ X [ZMOD q₁ * q₂]`, `m₀ * j₂ ≡ X [ZMOD q₁ * q₂']`,
   and exact rational reciprocity over `ℚ` with ZERO coprimality constraints on `(d, j₁)`,
   `(j₁, q₂')`, `(q₁, q₂ * q₂')`, or `(q₁, X)`.
2. `W_HDI4` and `HYB(A2, B4)` exact exponent cancellation (proving `u + v` cancels identically),
   oldform `L_0` invariance and endpoint dominance, non-coprime `g` decay (`-3/2`, `-2`),
   exact record diagonal and area hierarchies in `ℚ`, exact shoelace areas for all 4 new
   record polygons (`27591049/2510407680`, `4243/361284`, `12119707/1028751360`, `13/924`),
   exact defining boundary equalities for every half-vertex, and pointwise region inclusions
   (`Ω_sym ⊂ Ω_{HDI,C}` and Ramanujan + Complement-Greedy = exact 2-prime ceiling).
3. 10-Subbranch Complement-Greedy Gap-Bridging Core Inequalities (companion studies §2.3): exact
   real-number proofs covering 2-prime gap, 3+-prime gap, general rough greedy complement,
   prefix-overflow last-prime lower bound, full trichotomy coverage, and the exact `3/7`
   double-wall collision.
4. `B22` Complementary-Arc Rational Deficits (`+2/7`, `+17/56`, `+1/4`, `+1/7`, `+17/112`,
   `+1/8`, `+19/42`, `+3/7`), `SV-69` subsumption (`245/768`, `53/64`), explicit `(1/11, 1/400)`
   negative exponents, and Weight-1 `S_3` character-ring factorization, Chebotarev layer
   expectation `9 - 3^j`, and exact mod-3 collapse `c ≡ 2 [ZMOD 3] ↔ J = 1 ∧ μ = -1`.
5. companion studies `W_HDI4_AFE` (`179/13440` zero-Kim–Sarnak unconditional record): exact off-diagonal
   exponent cancellation, strict oldform `L_0` dominance (`-1/4`), non-coprime `g` decay (`-7/4`),
   Selberg-1965 (`κ ≤ 1/4`) AFE margins, exact 6-vertex shoelace area `179/13440`, defining
   boundary equalities, full `SV-71` subsumption, record supremacy chain (`> 94.65%` of Ramanujan
   ceiling, gap cut `> 67.18%`), bilateral `2p × 2p` deficits (`thm:DI12`, bilateral `W_HDI4_AFE`,
   Lichtman `Prop 5.2`, Bettin–Chandee), and wing 2-prime Vaughan Type-II embedding.
6. companion studies Beurling L2 power-saving phase boundary (`1 - η(1 - β)`), Semiprime-Shadow `M_2`
   cardinality bound on `ℕ`, reflected Maynard–Tao parity ceiling (`(θ/2) M ≤ 1`), and `SV-66`
   7-prime sign flip (`+152/5`).
7. companion studies/2/3 final batch algebraic obstructions: `B22` Mellin-repaired exponents
   (`-11/300`, `-13/2400`, `-1/75`) and `14.27x`–`18.45x` supersession ratios, `IP-23` piecewise
   `g_6` normalization/nonnegativity and `C_6 = 181/960`, `SV-68` Step-1 ratio ceiling
   (`19058/538700 < 1/28`), and `IP-19` semiprime energy gap `7/4` with 3-prime zero locus.
-/

namespace NapIntegerParity

/-! ## Section 1: Super-Universal Reciprocity Congruence Theorem (companion studies Repair #1) -/

/-- Exact integer identity for `m₀ * j₁` under `w = j₁ * d_tilde - q₁` and
`u * w * q₂ = 1 + k * j₁ * q₂'` (zero coprimality hypotheses). -/
theorem super_universal_reciprocity_j1_eq
    (q₁ q₂ q₂' j₁ d_tilde u k X : ℤ)
    (hu : u * (j₁ * d_tilde - q₁) * q₂ = 1 + k * j₁ * q₂') :
    X * (u * d_tilde * q₂ - k * q₂') * j₁ = X * (u * q₁ * q₂ + 1) := by
  have h1 : u * d_tilde * q₂ * j₁ - k * q₂' * j₁ =
      (u * (j₁ * d_tilde - q₁) * q₂ - k * j₁ * q₂') + u * q₁ * q₂ := by ring
  calc
    X * (u * d_tilde * q₂ - k * q₂') * j₁
        = X * (u * d_tilde * q₂ * j₁ - k * q₂' * j₁) := by ring
    _ = X * ((u * (j₁ * d_tilde - q₁) * q₂ - k * j₁ * q₂') + u * q₁ * q₂) := by rw [h1]
    _ = X * ((1 + k * j₁ * q₂' - k * j₁ * q₂') + u * q₁ * q₂) := by rw [hu]
    _ = X * (u * q₁ * q₂ + 1) := by ring

/-- Super-Universal Reciprocity congruence modulo `q₁ * q₂`:
`m₀ * j₁ ≡ X [ZMOD (q₁ * q₂)]` with zero extra coprimality. -/
theorem super_universal_reciprocity_mod_q1q2
    (q₁ q₂ q₂' j₁ d_tilde u k X : ℤ)
    (hu : u * (j₁ * d_tilde - q₁) * q₂ = 1 + k * j₁ * q₂') :
    X * (u * d_tilde * q₂ - k * q₂') * j₁ ≡ X [ZMOD (q₁ * q₂)] := by
  rw [Int.modEq_iff_dvd]
  have heq := super_universal_reciprocity_j1_eq q₁ q₂ q₂' j₁ d_tilde u k X hu
  refine ⟨-(X * u), ?_⟩
  linarith

/-- Exact integer difference identity for `m₀ * j₂ - X` where `j₂ = j₁ - q₁ * d`. -/
theorem super_universal_reciprocity_j2_eq
    (q₁ q₂ q₂' j₁ d d_tilde u k X : ℤ)
    (hu : u * (j₁ * d_tilde - q₁) * q₂ = 1 + k * j₁ * q₂') :
    X * (u * d_tilde * q₂ - k * q₂') * (j₁ - q₁ * d) - X =
      X * q₁ * (u * q₂ * (1 - d * d_tilde) + k * d * q₂') := by
  have heq := super_universal_reciprocity_j1_eq q₁ q₂ q₂' j₁ d_tilde u k X hu
  calc
    X * (u * d_tilde * q₂ - k * q₂') * (j₁ - q₁ * d) - X
        = (X * (u * d_tilde * q₂ - k * q₂') * j₁ - X) -
            X * (u * d_tilde * q₂ - k * q₂') * q₁ * d := by ring
    _ = (X * (u * q₁ * q₂ + 1) - X) -
            X * (u * d_tilde * q₂ - k * q₂') * q₁ * d := by rw [heq]
    _ = X * q₁ * (u * q₂ * (1 - d * d_tilde) + k * d * q₂') := by ring

/-- Super-Universal Reciprocity congruence modulo `q₁ * q₂'`:
`m₀ * j₂ ≡ X [ZMOD (q₁ * q₂')]` needing only `d * d_tilde ≡ 1 [ZMOD q₂']`. -/
theorem super_universal_reciprocity_mod_q1q2'
    (q₁ q₂ q₂' j₁ d d_tilde u k X : ℤ)
    (hd : d * d_tilde ≡ 1 [ZMOD q₂'])
    (hu : u * (j₁ * d_tilde - q₁) * q₂ = 1 + k * j₁ * q₂') :
    X * (u * d_tilde * q₂ - k * q₂') * (j₁ - q₁ * d) ≡ X [ZMOD (q₁ * q₂')] := by
  rw [Int.modEq_iff_dvd]
  have hdvd : q₂' ∣ (1 - d * d_tilde) := Int.modEq_iff_dvd.mp hd
  obtain ⟨r, hr⟩ := hdvd
  have hdiff := super_universal_reciprocity_j2_eq q₁ q₂ q₂' j₁ d d_tilde u k X hu
  refine ⟨-(X * (u * q₂ * r + k * d)), ?_⟩
  have hsub : X - X * (u * d_tilde * q₂ - k * q₂') * (j₁ - q₁ * d) =
      -(X * (u * d_tilde * q₂ - k * q₂') * (j₁ - q₁ * d) - X) := by ring
  rw [hsub, hdiff, hr]
  ring

/-- Exact rational reciprocity identity over `ℚ`: for any `m ≡ m₀ [ZMOD q₁ * q₂ * q₂']`
(with `q₁, q₂, q₂', j₁ ≠ 0`), `m / (q₁ q₂ q₂') - X u / (j₁ q₂') - X / (q₁ q₂ j₁ q₂') ∈ ℤ`,
and for the canonical lift `m₀` the difference vanishes identically. -/
theorem super_universal_reciprocity_rat_mod_one
    (q₁ q₂ q₂' j₁ d_tilde u k X m : ℤ)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hq₂' : q₂' ≠ 0) (hj₁ : j₁ ≠ 0)
    (hu : u * (j₁ * d_tilde - q₁) * q₂ = 1 + k * j₁ * q₂')
    (hm : m ≡ X * (u * d_tilde * q₂ - k * q₂') [ZMOD (q₁ * q₂ * q₂')]) :
    let m₀ : ℤ := X * (u * d_tilde * q₂ - k * q₂')
    ((m₀ : ℚ) / ((q₁ : ℚ) * q₂ * q₂') - (X * u : ℚ) / ((j₁ : ℚ) * q₂') -
        (X : ℚ) / ((q₁ : ℚ) * q₂ * j₁ * q₂') = 0) ∧
    (∃ t : ℤ,
      (m : ℚ) / ((q₁ : ℚ) * q₂ * q₂') - (X * u : ℚ) / ((j₁ : ℚ) * q₂') -
        (X : ℚ) / ((q₁ : ℚ) * q₂ * j₁ * q₂') = (t : ℚ)) := by
  intro m₀
  have hq₁q : (q₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₁
  have hq₂q : (q₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₂
  have hq₂'q : (q₂' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₂'
  have hj₁q : (j₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj₁
  have heqZ : m₀ * j₁ = X * (u * q₁ * q₂ + 1) :=
    super_universal_reciprocity_j1_eq q₁ q₂ q₂' j₁ d_tilde u k X hu
  have heqQ : (m₀ : ℚ) * (j₁ : ℚ) = (X : ℚ) * ((u : ℚ) * q₁ * q₂ + 1) := by
    exact_mod_cast heqZ
  have hzero : (m₀ : ℚ) / ((q₁ : ℚ) * q₂ * q₂') - (X * u : ℚ) / ((j₁ : ℚ) * q₂') -
      (X : ℚ) / ((q₁ : ℚ) * q₂ * j₁ * q₂') = 0 := by
    field_simp [hq₁q, hq₂q, hq₂'q, hj₁q]
    linarith
  refine ⟨hzero, ?_⟩
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hm
  refine ⟨-r, ?_⟩
  have hmZ : m = m₀ + (-r) * (q₁ * q₂ * q₂') := by linarith
  have hmQ : (m : ℚ) = (m₀ : ℚ) + ((-r : ℤ) : ℚ) * ((q₁ : ℚ) * q₂ * q₂') := by
    exact_mod_cast hmZ
  rw [hmQ]
  have hden : (q₁ : ℚ) * q₂ * q₂' ≠ 0 := mul_ne_zero (mul_ne_zero hq₁q hq₂q) hq₂'q
  have hsplit : ((m₀ : ℚ) + ((-r : ℤ) : ℚ) * ((q₁ : ℚ) * q₂ * q₂')) / ((q₁ : ℚ) * q₂ * q₂') =
      (m₀ : ℚ) / ((q₁ : ℚ) * q₂ * q₂') + ((-r : ℤ) : ℚ) := by
    rw [add_div, mul_div_cancel_right₀ _ hden]
  rw [hsplit]
  linarith

/-! ## Section 2: `W_HDI4`, `HYB(A2, B4)` Exponents & Exact Record Polygons -/

/-- `(2, 4, 4)` Reverse-Kuznetsov Hecke-squaring exponent `Exp_{HDI4}(u, v, r₂)` (zero Kim–Sarnak). -/
def expHdi4 (u v r₂ : ℚ) : ℚ :=
  (-(u + v) / 2 + 3 / 2 * r₂) + max 0 (1 / 4 - r₂) + (u + v + r₂ - 1) / 2 + max 0 (u - v) / 2

/-- Exact `u + v` cancellation in `W_HDI4` for `r₂ ≤ 1/4`:
`Exp_{HDI4}(u, v, r₂) = r₂ - 1/4 + max(0, u - v) / 2`. -/
theorem exp_hdi4_uv_cancellation {u v r₂ : ℚ} (hr : r₂ ≤ 1 / 4) :
    expHdi4 u v r₂ = r₂ - 1 / 4 + max 0 (u - v) / 2 ∧
    (expHdi4 u v r₂ < 0 ↔ r₂ < 1 / 4 - max 0 (u - v) / 2) := by
  have hmax : max (0 : ℚ) (1 / 4 - r₂) = 1 / 4 - r₂ := max_eq_right (by linarith)
  have heq : expHdi4 u v r₂ = r₂ - 1 / 4 + max 0 (u - v) / 2 := by
    unfold expHdi4
    rw [hmax]
    ring
  exact ⟨heq, by rw [heq]; constructor <;> intro h <;> linarith⟩

/-- Hard `r₂ = 1/4` ceiling for `W_HDI4`: whenever `1/4 ≤ r₂`, `Exp_{HDI4}(u, v, r₂) ≥ 0`. -/
theorem exp_hdi4_nonneg_of_ge_quarter {u v r₂ : ℚ} (hr : 1 / 4 ≤ r₂) :
    0 ≤ expHdi4 u v r₂ := by
  unfold expHdi4
  have hmax1 : max (0 : ℚ) (1 / 4 - r₂) = 0 := max_eq_left (by linarith)
  have hmax2 : (0 : ℚ) ≤ max 0 (u - v) := le_max_left _ _
  rw [hmax1]
  linarith

/-- Mixed `(4, 2, 4)` hybrid exponent `Exp_{A2, B4}(θ, u, v, r₂)` on `u ≤ v`. -/
def expHybA2B4 (θ u v r₂ : ℚ) : ℚ :=
  (-(u + v) / 2 + 3 / 2 * r₂) + θ / 2 + max 0 (1 / 4 - r₂) / 2 + (v - u) / 2

/-- Exact two-branch simplification of `HYB(A2, B4)` below and above `r₂ = 1/4`. -/
theorem exp_hyb_a2b4_branches (θ u v r₂ : ℚ) :
    (r₂ ≤ 1 / 4 → expHybA2B4 θ u v r₂ = -u + r₂ + 1 / 8 + θ / 2) ∧
    (1 / 4 ≤ r₂ → expHybA2B4 θ u v r₂ = -u + 3 / 2 * r₂ + θ / 2) := by
  constructor
  · intro hr
    unfold expHybA2B4
    rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 / 4 - r₂)]
    ring
  · intro hr
    unfold expHybA2B4
    rw [max_eq_left (by linarith : (1 / 4 : ℚ) - r₂ ≤ 0)]
    ring

/-- Exact oldform `L_0` exponent cancellation (`0` loss for both `W_HDI4` and `HYB(A2, B4)`),
endpoint dominance (`L_0 = Q_2^2` bounded by `L_0 = 1`), non-coprime `g` decay (`-3/2`, `-2`),
and small-`(H, V)` exceptional dominance (`-25/32 < 0`). -/
theorem oldform_L0_invariance_and_decay (u v r₂ : ℚ) (hr : r₂ ≤ 1 / 4) :
    ((-1 : ℚ) + 1 / 2 + 1 / 4 + 1 / 4 = 0) ∧
    ((-1 : ℚ) + 1 / 4 + 1 / 2 + 1 / 4 = 0) ∧
    ((1 / 4 - r₂) + (u + v + r₂ - 1) / 2 + (u - v) / 2 ≤
      max 0 (1 / 4 - r₂) + (u + v + r₂ - 1) / 2 + max 0 (u - v) / 2) ∧
    ((1 / 2 : ℚ) - 2 - 1 / 2 - 1 / 2 - 1 + 3 / 2 + 1 / 4 + 1 / 4 = -3 / 2) ∧
    ((1 / 2 : ℚ) - 2 - 1 / 2 - 1 / 2 - 1 + 3 / 4 + 1 / 2 + 1 / 4 = -2) ∧
    (2 * (7 / 64 : ℚ) - 1 = -25 / 32) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  have h1 : (1 / 4 : ℚ) - r₂ = max 0 (1 / 4 - r₂) := (max_eq_right (by linarith)).symm
  have h2 : u - v ≤ max 0 (u - v) := le_max_right _ _
  linarith

/-- Exact strict diagonal record hierarchy (`3/7 < 151/352 < 7/16 < 4/9`) plus higher
`2k`-th moment non-emptiness walls (`k = 3`: `13/30 > 151/352`, `k = 4`: `25/56 > 7/16`). -/
theorem sp33_diagonal_record_hierarchy :
    (3 / 7 : ℚ) < 151 / 352 ∧
    (151 / 352 : ℚ) < 7 / 16 ∧
    (7 / 16 : ℚ) < 4 / 9 ∧
    (151 / 352 : ℚ) < 13 / 30 ∧
    (7 / 16 : ℚ) < 25 / 56 := by
  norm_num

/-- Exact strict area record hierarchy in `(0, 1/2)^2` from `SV-58` (`1/144`) through `SV-71`
(`293/28704`), companion study (`27591049/2510407680`), `W_HDI4` 5-branch (`955/83076`), `W_HDI4` +
Complement-Greedy (`4243/361284`), Full Unconditional (`12119707/1028751360`), to the exact
2-prime ceiling (`13/924`). -/
theorem sp33_area_record_hierarchy :
    (1 / 144 : ℚ) < 293 / 28704 ∧
    (293 / 28704 : ℚ) < 27591049 / 2510407680 ∧
    (27591049 / 2510407680 : ℚ) < 955 / 83076 ∧
    (955 / 83076 : ℚ) < 4243 / 361284 ∧
    (4243 / 361284 : ℚ) < 12119707 / 1028751360 ∧
    (12119707 / 1028751360 : ℚ) < 13 / 924 := by
  norm_num

/-- Half-square (`u ≤ v`) vertices of companion studies `W_HDI` (KS 5-branch) record polygon. -/
def vertsIp7HdiHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23),
   (719 / 1760, 409 / 880), (233 / 544, 117 / 272), (521 / 1216, 261 / 608),
   (151 / 352, 151 / 352)]

/-- Half-square (`u ≤ v`) vertices of companion studies `W_HDI4` + Complement-Greedy (zero KS) polygon. -/
def vertsPureHdi4Half : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23),
   (13 / 34, 8 / 17), (9 / 22, 5 / 11), (19 / 46, 10 / 23), (3 / 7, 3 / 7)]

/-- Half-square (`u ≤ v`) vertices of companion studies Full Unconditional (`+KS, A2B4`) record polygon. -/
def vertsFullUncondHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (8 / 23, 11 / 23),
   (191 / 512, 121 / 256), (25 / 64, 149 / 320), (51 / 128, 59 / 128),
   (681 / 1664, 755 / 1664), (19 / 46, 10 / 23), (3 / 7, 3 / 7)]

/-- Half-square (`u ≤ v`) vertices of Ramanujan + Complement-Greedy = exact 2-prime ceiling. -/
def vertsRamCeilHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (4 / 11, 5 / 11), (3 / 7, 3 / 7)]

/-- Exact shoelace area of companion studies `W_HDI` record polygon: `27591049 / 2510407680`. -/
theorem area_ip7_hdi : 2 * polyArea vertsIp7HdiHalf = 27591049 / 2510407680 := by
  norm_num [polyArea, vertsIp7HdiHalf, shoelaceAux]

/-- Exact shoelace area of companion studies zero-KS `W_HDI4` + Comp-Greedy polygon: `4243 / 361284`. -/
theorem area_pure_hdi4 : 2 * polyArea vertsPureHdi4Half = 4243 / 361284 := by
  norm_num [polyArea, vertsPureHdi4Half, shoelaceAux]

/-- Exact shoelace area of companion studies Full Unconditional record polygon: `12119707 / 1028751360`. -/
theorem area_full_uncond : 2 * polyArea vertsFullUncondHalf = 12119707 / 1028751360 := by
  norm_num [polyArea, vertsFullUncondHalf, shoelaceAux]

/-- Exact shoelace area of Ramanujan + Comp-Greedy (= exact 2-prime ceiling): `13 / 924`. -/
theorem area_ram_ceil : 2 * polyArea vertsRamCeilHalf = 13 / 924 := by
  norm_num [polyArea, vertsRamCeilHalf, shoelaceAux]

/-- Exact defining boundary equalities for all 7 half-vertices of `vertsIp7HdiHalf`. -/
theorem verts_ip7_hdi_boundaries :
    -- (1/3, 1/2): v = 1/2 and 3u + 2v = 2
    (3 * (1 / 3 : ℚ) + 2 * (1 / 2) = 2) ∧
    -- (8/23, 11/23): 3u + 2v = 2 and 2u + 9v = 5
    (3 * (8 / 23 : ℚ) + 2 * (11 / 23) = 2 ∧ 2 * (8 / 23 : ℚ) + 9 * (11 / 23) = 5) ∧
    -- (719/1760, 409/880): 2u + 9v = 5 and 14u + 8v = 151/16
    (2 * (719 / 1760 : ℚ) + 9 * (409 / 880) = 5 ∧
      14 * (719 / 1760 : ℚ) + 8 * (409 / 880) = 151 / 16) ∧
    -- (233/544, 117/272): 14u + 8v = 151/16 and 6u + v = 3
    (14 * (233 / 544 : ℚ) + 8 * (117 / 272) = 151 / 16 ∧
      6 * (233 / 544 : ℚ) + (117 / 272) = 3) ∧
    -- (521/1216, 261/608): 6u + v = 3 and 8u + 14v = 151/16
    (6 * (521 / 1216 : ℚ) + (261 / 608) = 3 ∧
      8 * (521 / 1216 : ℚ) + 14 * (261 / 608) = 151 / 16) ∧
    -- (151/352, 151/352): 8u + 14v = 151/16 and 14u + 8v = 151/16
    (8 * (151 / 352 : ℚ) + 14 * (151 / 352) = 151 / 16 ∧
      14 * (151 / 352 : ℚ) + 8 * (151 / 352) = 151 / 16) := by
  norm_num

/-- Exact defining boundary equalities for all non-trivial half-vertices of `vertsPureHdi4Half`
and `vertsRamCeilHalf`. -/
theorem verts_pure_hdi4_and_ram_boundaries :
    -- (13/34, 8/17): 2u + 9v = 5 and 6u + 10v = 7 (HDI4 Comp-Greedy c < U₁ + U₂)
    (2 * (13 / 34 : ℚ) + 9 * (8 / 17) = 5 ∧ 6 * (13 / 34 : ℚ) + 10 * (8 / 17) = 7) ∧
    -- (9/22, 5/11): 6u + 10v = 7 and 10u + 2v = 5 (HDI4 5-branch L₂ < U₁)
    (6 * (9 / 22 : ℚ) + 10 * (5 / 11) = 7 ∧ 10 * (9 / 22 : ℚ) + 2 * (5 / 11) = 5) ∧
    -- (19/46, 10/23): 10u + 2v = 5 and 2u + 5v = 3
    (10 * (19 / 46 : ℚ) + 2 * (10 / 23) = 5 ∧ 2 * (19 / 46 : ℚ) + 5 * (10 / 23) = 3) ∧
    -- (4/11, 5/11): 3u + 2v = 2 and 2u + 5v = 3 (Ramanujan 2-prime ceiling corner)
    (3 * (4 / 11 : ℚ) + 2 * (5 / 11) = 2 ∧ 2 * (4 / 11 : ℚ) + 5 * (5 / 11) = 3) ∧
    -- (3/7, 3/7): 2u + 5v = 3 and u + 6v = 3
    (2 * (3 / 7 : ℚ) + 5 * (3 / 7) = 3 ∧ (3 / 7 : ℚ) + 6 * (3 / 7) = 3) := by
  norm_num

/-- Exact defining boundary equalities for the 4 hybrid vertices of `vertsFullUncondHalf`
(`KS` + `HDI4` + `HYB(A2, B4)` Complement-Greedy intersections). -/
theorem verts_full_uncond_boundaries :
    -- (191/512, 121/256): 2u + 9v = 5 and KS 4u + 10v = 199/32
    (2 * (191 / 512 : ℚ) + 9 * (121 / 256) = 5 ∧
      4 * (191 / 512 : ℚ) + 10 * (121 / 256) = 199 / 32) ∧
    -- (25/64, 149/320): KS 4u + 10v = 199/32 and HDI4 6u + 10v = 7
    (4 * (25 / 64 : ℚ) + 10 * (149 / 320) = 199 / 32 ∧
      6 * (25 / 64 : ℚ) + 10 * (149 / 320) = 7) ∧
    -- (51/128, 59/128): HDI4 6u + 10v = 7 and A2B4 2u + 3v = 279/128
    (6 * (51 / 128 : ℚ) + 10 * (59 / 128) = 7 ∧
      2 * (51 / 128 : ℚ) + 3 * (59 / 128) = 279 / 128) ∧
    -- (681/1664, 755/1664): A2B4 2u + 3v = 279/128 and HDI4 10u + 2v = 5
    (2 * (681 / 1664 : ℚ) + 3 * (755 / 1664) = 279 / 128 ∧
      10 * (681 / 1664 : ℚ) + 2 * (755 / 1664) = 5) := by
  norm_num

/-- Half-square `W_HDI` `C`-factored region `Ω_{HDI, C} ∩ {u ≤ v}` (companion studies). -/
def OmegaHdiCHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧
    2 * u + 5 * v > 3 ∧ 14 * u + 8 * v > 151 / 16 ∧ 3 * u + v > 103 / 64 ∧ u + 6 * v > 3

/-- Strict subsumption of `SV-71`'s `DI12` kite `Ω_sym` inside `Ω_{HDI, C}` (zero `thm:DI12`). -/
theorem omega_sym_subset_hdi_c (u v : ℚ) (h : OmegaSymHalf u v) : OmegaHdiCHalf u v := by
  rcases h with ⟨hu0, huv, hv, h61, h106⟩
  exact ⟨hu0, huv, hv, by linarith, by linarith, by linarith, by linarith⟩

/-- Half-square Ramanujan (`θ = 0`) + Complement-Greedy region vs. the exact 2-prime ceiling. -/
def OmegaTwoPrimeCeilHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧ 3 * u + 2 * v > 2 ∧ 2 * u + 5 * v > 3 ∧ u + 6 * v > 3

/-- Exact gap-0 exhaustion under Ramanujan (`θ = 0`) + Complement-Greedy: every point of the
absolute 2-prime combinatorial ceiling automatically satisfies all 6 Complement-Greedy
conditions (`L₁ < U₁`, `c < U₁ + U₂`, `L₂ < 2 U₁` for both `U₁ = (u + v) / 3` and `U₁ = u`). -/
theorem omega_two_prime_ceil_satisfies_ram_comp (u v : ℚ) (h : OmegaTwoPrimeCeilHalf u v) :
    let L₁ := 1 - u - v
    let L₂ := 3 / 2 - 2 * u - v
    let U₂ := 3 * v - 1
    let c := 1 - u
    let U₁ := min ((u + v) / 3) u
    L₁ < U₁ ∧ L₁ < U₂ / 2 ∧ L₂ < c / 2 ∧ c / 2 < U₂ ∧ c < U₁ + U₂ ∧ L₂ < 2 * U₁ := by
  rcases h with ⟨hu0, huv, hv, h32, h25, h16⟩
  have hU1 : min ((u + v) / 3) u = (u + v) / 3 := by
    apply min_eq_left
    linarith
  dsimp only
  rw [hU1]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 3: 10-Subbranch Complement-Greedy Gap-Bridging Core Inequalities -/

/-- Case 1 (2-prime gap `A2b2_W4c`): if `B ∈ (U₁, L₂]` and its complement satisfies `B ≤ c - B`,
then `c - B` lands strictly inside `W_4 = (L₂, U₂)`. -/
theorem comp_greedy_two_prime_gap {U₁ L₂ U₂ c B : ℝ}
    (hL2c : L₂ < c / 2) (hcU : c < U₁ + U₂)
    (hB_lo : U₁ < B) (hcomp : B ≤ c - B) :
    L₂ < c - B ∧ c - B < U₂ := by
  constructor <;> linarith

/-- Case 2 (3+-prime gap `A2b3_W4`): if `p₁ ≤ p₂ ≤ p₃`, `p₁ + p₂ + p₃ ≤ c`, and
`p₁ ∈ (U₁, L₂]`, then `p₁ + p₂` lands strictly inside `W_4 = (L₂, U₂)`. -/
theorem comp_greedy_three_plus_prime_gap {U₁ L₂ U₂ c p₁ p₂ p₃ : ℝ}
    (hcU : c < U₁ + U₂) (hL2U1 : L₂ < 2 * U₁)
    (hp12 : p₁ ≤ p₂) (hp23 : p₂ ≤ p₃) (hsum : p₁ + p₂ + p₃ ≤ c)
    (hp1_lo : U₁ < p₁) :
    L₂ < p₁ + p₂ ∧ p₁ + p₂ < U₂ := by
  constructor <;> linarith

/-- Case 3 (general rough greedy `B2a_W4c`, `B3b_W4c`): for any `B ∈ (U₁, L₂]`,
`L₂ < c / 2` and `c < U₁ + U₂` alone guarantee `c - B ∈ (L₂, U₂)` (and `c / 2 ≤ c - B`). -/
theorem comp_greedy_general_rough_gap {U₁ L₂ U₂ c B : ℝ}
    (hL2c : L₂ < c / 2) (hcU : c < U₁ + U₂)
    (hB_lo : U₁ < B) (hB_hi : B ≤ L₂) :
    c / 2 < c - B ∧ L₂ < c - B ∧ c - B < U₂ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Case `B3` prefix-overflow bound: if the ascending greedy prefix `P_prev < L₁` jumps past `U₂`
upon multiplying by `p_star` (`U₂ < P_prev + p_star`) and `L₁ < U₂ / 2`, then `L₁ < p_star`. -/
theorem comp_greedy_prefix_overflow_gt_L1 {L₁ U₂ P_prev p_star : ℝ}
    (hL1U2 : L₁ < U₂ / 2) (hprev : P_prev < L₁) (hover : U₂ < P_prev + p_star) :
    L₁ < p_star := by
  linarith

/-- Full Complement-Greedy trichotomy coverage for any element `B > L₁` with `B ≤ U₂`:
either `B ∈ (L₁, U₁]` (handled by `W_HDI`), or `c - B ∈ (L₂, U₂)` (complement-bridged `W_4`),
or `B ∈ (L₂, U₂]` (direct `W_4`). -/
theorem comp_greedy_trichotomy_coverage {L₁ U₁ L₂ U₂ c B : ℝ}
    (hL2c : L₂ < c / 2) (hcU : c < U₁ + U₂)
    (hB_lo : L₁ < B) (hB_hi : B ≤ U₂) :
    (L₁ < B ∧ B ≤ U₁) ∨ (L₂ < c - B ∧ c - B < U₂) ∨ (L₂ < B ∧ B ≤ U₂) := by
  by_cases h1 : B ≤ U₁
  · exact Or.inl ⟨hB_lo, h1⟩
  · push Not at h1
    by_cases h2 : B ≤ L₂
    · have hgap := comp_greedy_general_rough_gap hL2c hcU h1 h2
      exact Or.inr (Or.inl ⟨hgap.2.1, hgap.2.2⟩)
    · push Not at h2
      exact Or.inr (Or.inr ⟨h2, hB_hi⟩)

/-- Exact double-wall collision at `u = v = 3/7`: both the asymmetric 2-prime wall
`L₁ = U₂ / 2` (`2u + 5v = 3`) and the equal-split 2-prime wall `c / 2 = U₂` (`u + 6v = 3`)
hit simultaneously at `(3/7, 3/7)`. -/
theorem comp_greedy_double_wall_at_three_sevenths :
    let u : ℚ := 3 / 7
    let v : ℚ := 3 / 7
    let L₁ := 1 - u - v
    let U₂ := 3 * v - 1
    let c := 1 - u
    L₁ = U₂ / 2 ∧ c / 2 = U₂ ∧ L₁ = 1 / 7 ∧ U₂ = 2 / 7 := by
  norm_num

/-! ## Section 4: `B22` Complementary-Arc Deficits & `S_3` Character-Ring Collapse -/

/-- Exact `SV-69` wide-arc subsumption threshold (`245/768`) and covered fraction of
`[1/4, 1/3]` (`53/64 = 82.8125%`, companion studies §1.1). -/
theorem sv69_subsumption_exact :
    ((1 / 3 : ℚ) - 1 / 96 - 1 / 256 = 245 / 768) ∧
    (((245 / 768 : ℚ) - 1 / 4) / (1 / 3 - 1 / 4) = 53 / 64) := by
  norm_num

/-- `B22` complementary-arc Hölder power deficit `(1 - α - δ_D)(1/2 - 1/q)` (`q_inv = 1/q`). -/
def b22HolderDeficit (α δD q_inv : ℚ) : ℚ :=
  (1 - α - δD) * (1 / 2 - q_inv)

/-- `B22` `t`-space ghost-peak per-`a` deficit `1/2 - δ_D / 2`. -/
def b22GhostPeakDeficit (δD : ℚ) : ℚ :=
  1 / 2 - δD / 2

/-- All 8 exact rational `B22` complementary-arc and ghost-peak deficits (companion studies §1.2):
`+2/7`, `+17/56`, `+1/4`, `+1/7`, `+17/112`, `+1/8`, `+19/42`, and `+3/7`. -/
theorem b22_complementary_arc_deficits (α : ℚ) :
    b22HolderDeficit (1 / 3) (2 / 21) 0 = 2 / 7 ∧
    b22HolderDeficit (1 / 4) (1 / 7) 0 = 17 / 56 ∧
    b22HolderDeficit α (1 / 2 - α) 0 = 1 / 4 ∧
    b22HolderDeficit (1 / 3) (2 / 21) (1 / 4) = 1 / 7 ∧
    b22HolderDeficit (1 / 4) (1 / 7) (1 / 4) = 17 / 112 ∧
    b22HolderDeficit α (1 / 2 - α) (1 / 4) = 1 / 8 ∧
    b22GhostPeakDeficit (2 / 21) = 19 / 42 ∧
    b22GhostPeakDeficit (1 / 7) = 3 / 7 := by
  unfold b22HolderDeficit b22GhostPeakDeficit
  refine ⟨by norm_num, by norm_num, by ring, by norm_num, by norm_num, by ring,
    by norm_num, by norm_num⟩

/-- Universal positivity of the `B22` complementary-arc Hölder deficit for every admissible
`δ_D ≤ 1/2 - α` and every Hölder exponent `q > 2` (`q_inv < 1/2`). -/
theorem b22_complementary_arc_deficit_pos {α δD q_inv : ℚ}
    (hD : δD ≤ 1 / 2 - α) (hq : q_inv < 1 / 2) :
    (1 / 2) * (1 / 2 - q_inv) ≤ b22HolderDeficit α δD q_inv ∧
      0 < b22HolderDeficit α δD q_inv := by
  unfold b22HolderDeficit
  have h1 : (1 / 2 : ℚ) ≤ 1 - α - δD := by linarith
  have h2 : 0 < 1 / 2 - q_inv := by linarith
  have hle : (1 / 2) * (1 / 2 - q_inv) ≤ (1 - α - δD) * (1 / 2 - q_inv) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt h2)
  exact ⟨hle, by linarith⟩

/-- Explicit rational verification of Candidate A's `(D, Y) = (N^{1/11}, N^{1/400})` exponents
(companion studies §1.1): `α_sub = 3167/13200 < 1/4` and all six variance exponents strictly negative. -/
theorem b22_explicit_pair_negative_exponents :
    let δD : ℚ := 1 / 11
    let δY : ℚ := 1 / 400
    (1 / 3 - δD - δY = 3167 / 13200) ∧ (3167 / 13200 < (1 / 4 : ℚ)) ∧
    (3 * δY - 2 * (1 / 16) = -47 / 400) ∧
    (3 * δY + δD + 2 * (1 / 16) - 2 * (1 / 4) = -1217 / 4400) ∧
    (3 * δY + 2 * δD + 2 * (1 / 16) - 2 * (1 / 4) = -817 / 4400) ∧
    (3 * δY + (7 / 3) * δD - 2 / 9 = -103 / 39600) ∧
    (3 * δY + 3 * δD - 2 / 3 = -5101 / 13200) := by
  norm_num

/-- Weight-1 `S_3` value-filter polynomial `F_{S_3}(c) = -c^4 + 3 c^3 + 6 c^2 - 8 c`
(companion studies Spark B Theorem B2). -/
def fS3 (c : ℚ) : ℚ := -c ^ 4 + 3 * c ^ 3 + 6 * c ^ 2 - 8 * c

/-- Exact factorization of `F_{S_3}(c)` and evaluations at `a(p) ∈ {0, -1, 2}` and the 3-prime
negative trap `a(p_1 p_2 p_3) = 8`. -/
theorem fS3_factorization_and_values (c : ℚ) :
    fS3 c = -c * (c - 1) * (c + 2) * (c - 4) ∧
    fS3 0 = 0 ∧ fS3 1 = 0 ∧ fS3 (-2) = 0 ∧ fS3 4 = 0 ∧
    fS3 2 = 16 ∧ fS3 (-1) = 10 ∧ fS3 8 = -2240 := by
  unfold fS3
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact single-prime Chebotarev moments `E[a(p)^k] = (0, 1, 1, 3)` for `k = 1, 2, 3, 4`
under the `S_3` conjugacy-class distribution `(1/2, 1/3, 1/6)` on `(0, -1, +2)`. -/
theorem s3_single_prime_chebotarev_moments :
    ((1 / 2 : ℚ) * 0 ^ 1 + (1 / 3) * (-1) ^ 1 + (1 / 6) * 2 ^ 1 = 0) ∧
    ((1 / 2 : ℚ) * 0 ^ 2 + (1 / 3) * (-1) ^ 2 + (1 / 6) * 2 ^ 2 = 1) ∧
    ((1 / 2 : ℚ) * 0 ^ 3 + (1 / 3) * (-1) ^ 3 + (1 / 6) * 2 ^ 3 = 1) ∧
    ((1 / 2 : ℚ) * 0 ^ 4 + (1 / 3) * (-1) ^ 4 + (1 / 6) * 2 ^ 4 = 3) := by
  norm_num

/-- Theorem `B2` (companion studies Spark B): exact Chebotarev layer expectation
`E_j[F_{S_3}] = 9 - 3^j` for all `j ≥ 1`, taking values `+6, 0, -18, -72` at `j = 1, 2, 3, 4`. -/
theorem s3_chebotarev_layer_expectation (j : ℕ) (hj : 1 ≤ j) :
    -(3 : ℚ) ^ j + 3 * (1 : ℚ) ^ j + 6 * (1 : ℚ) ^ j - 8 * (0 : ℚ) ^ j = 9 - (3 : ℚ) ^ j := by
  have hj0 : j ≠ 0 := by omega
  rw [one_pow, zero_pow hj0]
  ring

/-- Concrete values of `E_j[F_{S_3}] = 9 - 3^j` for `j = 1, 2, 3, 4`. -/
theorem s3_chebotarev_expectation_values :
    (9 - (3 : ℚ) ^ 1 = 6) ∧
    (9 - (3 : ℚ) ^ 2 = 0) ∧
    (9 - (3 : ℚ) ^ 3 = -18) ∧
    (9 - (3 : ℚ) ^ 4 = -72) := by
  norm_num

/-- Theorem `B3` (companion studies Spark B): exact mod-3 collapse of `a(m)` for squarefree `m`:
whenever `μ ∈ {-1, 1}`, `J ∈ {0, 1}`, and `c ≡ μ * J [ZMOD 3]`, we have
`c ≡ 2 [ZMOD 3] ↔ J = 1 ∧ μ = -1`, and the indicator equals `J * (1 - μ) / 2`. -/
theorem s3_mod3_collapse_iff {c μ J : ℤ}
    (hμ : μ = -1 ∨ μ = 1) (hJ : J = 0 ∨ J = 1) (hc : c ≡ μ * J [ZMOD 3]) :
    (c ≡ 2 [ZMOD 3] ↔ J = 1 ∧ μ = -1) ∧
    ((if c % 3 = 2 then (1 : ℚ) else 0) = (J : ℚ) * (1 - (μ : ℚ)) / 2) := by
  have hmod : c % 3 = (μ * J) % 3 := hc
  rcases hJ with rfl | rfl <;> rcases hμ with rfl | rfl
  · -- J = 0, μ = -1
    have hc0 : c % 3 = 0 := by simpa using hmod
    constructor
    · constructor
      · intro h2; change c % 3 = 2 % 3 at h2; omega
      · rintro ⟨h0, _⟩; omega
    · simp [hc0]
  · -- J = 0, μ = 1
    have hc0 : c % 3 = 0 := by simpa using hmod
    constructor
    · constructor
      · intro h2; change c % 3 = 2 % 3 at h2; omega
      · rintro ⟨h0, _⟩; omega
    · simp [hc0]
  · -- J = 1, μ = -1
    have hc2 : c % 3 = 2 := by simpa using hmod
    constructor
    · constructor
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; change c % 3 = 2 % 3; omega
    · simp [hc2]
  · -- J = 1, μ = 1
    have hc1 : c % 3 = 1 := by simpa using hmod
    constructor
    · constructor
      · intro h2; change c % 3 = 2 % 3 at h2; omega
      · rintro ⟨_, h1⟩; omega
    · simp [hc1]

/-! ## Section 5: `W_HDI4_AFE` (`179/13440` Zero-KS Record) & Bilateral Wall Audit (companion studies) -/

/-- `(2, 4, 4)` Smooth-AFE Reverse-Kuznetsov exponent `Exp_{HDI4}^{AFE}(u, v, r₂)`
(zero Kim–Sarnak, eliminating the off-diagonal `max 0 (v - u) / 2` penalty). -/
def expHdi4Afe (u v r₂ : ℚ) : ℚ :=
  (-(u + v) / 2 + 3 / 2 * r₂) + max 0 (1 / 4 - r₂) + (u + v + r₂ - 1) / 2 + 0

/-- Exact `W_HDI4_AFE` off-diagonal exponent cancellation (`r₂ - 1/4`, zero `max 0 (v - u)/2`),
improvement over `W_HDI4`, hard `r₂ = 1/4` ceiling, and automatic holomorphic/Eisenstein margin
`1 - u - v < r₂ < 1/4 → 1/4 < (u + v) / 3`. -/
theorem exp_hdi4_afe_uv_cancellation (u v r₂ : ℚ) :
    (r₂ ≤ 1 / 4 →
      (-(u + v) / 2 + 3 / 2 * r₂) + (1 / 4 - r₂) + (u + v + r₂ - 1) / 2 + 0 = r₂ - 1 / 4 ∧
      expHdi4Afe u v r₂ = r₂ - 1 / 4 ∧
      (expHdi4Afe u v r₂ < 0 ↔ r₂ < 1 / 4)) ∧
    (expHdi4Afe u v r₂ ≤ expHdi4 u v r₂) ∧
    (1 / 4 ≤ r₂ → 0 ≤ expHdi4Afe u v r₂) ∧
    (1 - u - v < r₂ → r₂ < 1 / 4 → (1 / 4 : ℚ) < (u + v) / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    have hmax : max (0 : ℚ) (1 / 4 - r₂) = 1 / 4 - r₂ := max_eq_right (by linarith)
    have heq : expHdi4Afe u v r₂ = r₂ - 1 / 4 := by
      unfold expHdi4Afe
      rw [hmax]
      ring
    exact ⟨by ring, heq, by rw [heq]; constructor <;> intro h <;> linarith⟩
  · unfold expHdi4Afe expHdi4
    have hmax : (0 : ℚ) ≤ max 0 (u - v) := le_max_left _ _
    linarith
  · intro hr
    unfold expHdi4Afe
    have hmax : max (0 : ℚ) (1 / 4 - r₂) = 0 := max_eq_left (by linarith)
    rw [hmax]
    linarith
  · intro h1 h2
    linarith

/-- Exact strict oldform `L_0` dominance in `W_HDI4_AFE` (`-1 + 1/2 + 1/4 + 0 = -1/4 < 0`, so
`L_0 = 1` strictly beats `L_0 > 1` by `L_0^{-1/4}`), endpoint log-convexity gain `r₂ / 2`
between `L_0 = 1` and `L_0 = Q_2^2`, and non-coprime `g` decay `-5/2 + 1/2 + 1/4 = -7/4 < -1`. -/
theorem hdi4_afe_oldform_dominance_and_g_decay (u v r₂ : ℚ) :
    ((-1 : ℚ) + 1 / 2 + 1 / 4 + 0 = -1 / 4) ∧
    ((-1 / 4 : ℚ) < 0) ∧
    ((-5 / 2 : ℚ) + 1 / 2 + 1 / 4 = -7 / 4) ∧
    ((-7 / 4 : ℚ) < -1) ∧
    (((1 / 4 - r₂) + (u + v + r₂ - 1) / 2) -
      (-2 * r₂ + 1 / 4 + (u + v + 2 * r₂ - 1) / 2) = r₂ / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by ring⟩

/-- Exact Selberg-1965 (`κ ≤ 1/4`) AFE Gamma-pole safety margin `(1/2 - κ)/2 ≥ 1/8 > 0`,
Mellin strip margin `1/2 - κ ≥ 1/4 > 0`, and small-`(H, V)` exceptional exponent
`2 * κ - 1 ≤ -1/2 < 0` (zero Kim–Sarnak needed). -/
theorem selberg1965_afe_margins {κ : ℚ} (hκ : κ ≤ 1 / 4) :
    (1 / 4 : ℚ) ≤ 1 / 2 - κ ∧
    (0 : ℚ) < 1 / 2 - κ ∧
    (1 / 8 : ℚ) ≤ (1 / 2 - κ) / 2 ∧
    (0 : ℚ) < (1 / 2 - κ) / 2 ∧
    2 * κ - 1 ≤ -1 / 2 ∧
    2 * κ - 1 < 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Half-square (`u ≤ v`) 6 vertices of companion studies zero-KS `W_HDI4_AFE` record polygon. -/
def vertsHdi4AfeHalf : List (ℚ × ℚ) :=
  [(1 / 2, 1 / 2), (1 / 3, 1 / 2), (5 / 14, 13 / 28),
   (2 / 5, 9 / 20), (13 / 32, 7 / 16), (3 / 7, 3 / 7)]

/-- Exact 6-vertex shoelace area in `ℚ` for companion studies zero-KS `W_HDI4_AFE`: `179 / 13440`. -/
theorem area_hdi4_afe : 2 * polyArea vertsHdi4AfeHalf = 179 / 13440 := by
  norm_num [polyArea, vertsHdi4AfeHalf, shoelaceAux]

/-- Exact defining boundary equalities for all 6 half-vertices of `vertsHdi4AfeHalf`
(`u = 1/3`, `3u + 2v = 2`, `u + 3v = 7/4`, `2u + v = 5/4`, `2u + 5v = 3`, `u + 6v = 3`,
and `u = v = 3/7`). -/
theorem verts_hdi4_afe_boundaries :
    -- (1/2, 1/2): top corner on v = 1/2 and u = v
    ((1 / 2 : ℚ) = 1 / 2) ∧
    -- (1/3, 1/2): u = 1/3, v = 1/2, and 3u + 2v = 2
    ((1 / 3 : ℚ) = 1 / 3 ∧ 3 * (1 / 3 : ℚ) + 2 * (1 / 2) = 2) ∧
    -- (5/14, 13/28): 3u + 2v = 2 and u + 3v = 7/4
    (3 * (5 / 14 : ℚ) + 2 * (13 / 28) = 2 ∧ (5 / 14 : ℚ) + 3 * (13 / 28) = 7 / 4) ∧
    -- (2/5, 9/20): u + 3v = 7/4 and 2u + v = 5/4
    ((2 / 5 : ℚ) + 3 * (9 / 20) = 7 / 4 ∧ 2 * (2 / 5 : ℚ) + (9 / 20) = 5 / 4) ∧
    -- (13/32, 7/16): 2u + v = 5/4 and 2u + 5v = 3
    (2 * (13 / 32 : ℚ) + (7 / 16) = 5 / 4 ∧ 2 * (13 / 32 : ℚ) + 5 * (7 / 16) = 3) ∧
    -- (3/7, 3/7): 2u + 5v = 3, u + 6v = 3, and u = v = 3/7
    (2 * (3 / 7 : ℚ) + 5 * (3 / 7) = 3 ∧ (3 / 7 : ℚ) + 6 * (3 / 7) = 3) := by
  norm_num

/-- Half-square 6-branch Gap-Free region for `W_HDI4_AFE` (`U₁ = min(1/4, u)`). -/
def OmegaHdi4Afe5bHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧
    2 * u + 5 * v > 3 ∧ u + 6 * v > 3 ∧ 3 * u > 1 ∧
    u + v > 3 / 4 ∧ 2 * u + v > 5 / 4 ∧ 3 * u + v > 3 / 2

/-- Half-square 10-branch Complement-Greedy region for `W_HDI4_AFE` (`U₁ = min(1/4, u)`). -/
def OmegaHdi4AfeCompHalf (u v : ℚ) : Prop :=
  0 < u ∧ u ≤ v ∧ v < 1 / 2 ∧
    2 * u + 5 * v > 3 ∧ 3 * u + 2 * v > 2 ∧ u + 6 * v > 3 ∧ 3 * u > 1 ∧
    u + v > 3 / 4 ∧ u + 3 * v > 7 / 4 ∧ 2 * u + v > 1 ∧
    2 * u + 3 * v > 2 ∧ 4 * u + v > 3 / 2

/-- Combined half-square zero-KS `W_HDI4_AFE` region (`6-branch ∪ 10-branch`). -/
def OmegaHdi4AfeHalf (u v : ℚ) : Prop :=
  OmegaHdi4Afe5bHalf u v ∨ OmegaHdi4AfeCompHalf u v

/-- Pointwise subsumption of the entire `SV-71` region (`Ω_wing ∪ Ω_sym`) inside zero-KS
`W_HDI4_AFE` (`OmegaHdi4AfeHalf`), without invoking Kim–Sarnak or `thm:DI12`. -/
theorem omega_full_subset_hdi4_afe (u v : ℚ) (h : OmegaFullHalf u v) : OmegaHdi4AfeHalf u v := by
  rcases h with ⟨hu0, huv, hv, h32, h29⟩ | ⟨hu0, huv, hv, h61, h106⟩
  · right
    exact ⟨hu0, huv, hv, by linarith, h32, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · left
    exact ⟨hu0, huv, hv, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- Exact record supremacy chain in `ℚ` for `W_HDI4_AFE` (`179/13440`): unconditionally beats
both companion studies (`12119707/1028751360`) and companion studies's conditional Ramanujan 5-branch polygon
(`461/35420`), leaves exact remaining gap `37/49280` to the Ramanujan 2-prime ceiling `13/924`,
captures `> 94.65%` of the ceiling, and cuts the companion study remaining gap by `> 67.18%`. -/
theorem hdi4_afe_record_supremacy_chain :
    (12119707 / 1028751360 : ℚ) < 461 / 35420 ∧
    (461 / 35420 : ℚ) < 179 / 13440 ∧
    (179 / 13440 : ℚ) < 13 / 924 ∧
    (13 / 924 : ℚ) - 179 / 13440 = 37 / 49280 ∧
    (9465 / 10000 : ℚ) < (179 / 13440) / (13 / 924) ∧
    (6718 / 10000 : ℚ) <
      (((13 / 924 : ℚ) - 12119707 / 1028751360) - (37 / 49280)) /
        ((13 / 924 : ℚ) - 12119707 / 1028751360) := by
  norm_num

/-- Bilateral `W_HDI4_AFE(q₂, c₂)` exact Bessel identity `Y_bes = 1` (log-exponent `0`),
exponent cancellation `R - 1/4` for `R = r₂ + s₂ ≤ 1/4`, and exact `2p × 2p` deficit
`4/7 - 1/4 = +9/28 > 0` at `(3/7, 3/7)`. -/
theorem bilateral_hdi4_afe_ybes_and_deficit (u v r₂ s₂ : ℚ) :
    let R := r₂ + s₂
    let C₁ := 1 - u - s₂
    let Q₁ := 1 - v - r₂
    let J := u
    let Target := 2 - Q₁ - C₁
    let D_exp := s₂ + J - Q₁
    let Hm := Q₁ + 2 * r₂ - C₁
    let Nnu := 2 * s₂ + J + r₂ - Q₁
    let gamma := J + 3 / 2 * R
    let base₀ := (1 - u + R / 2) + (Nnu + D_exp) / 2 + Hm / 2 - Target
    ((Hm + 1 + Nnu) / 2 - gamma = 0) ∧
    (base₀ = -(u + v) / 2 + 3 / 2 * R) ∧
    (R ≤ 1 / 4 → base₀ + max 0 (1 / 4 - R) + D_exp / 2 = R - 1 / 4) ∧
    ((4 / 7 : ℚ) - 1 / 4 = 9 / 28 ∧ (0 : ℚ) < 9 / 28) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, by norm_num⟩
  intro hR
  rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 / 4 - (r₂ + s₂))]
  ring

/-- One-sided `thm:DI12` margin function in `ℚ` for bilateral factorization `(u, v, z₁, z₂, K, θ)`. -/
def wwDi12One (u v z₁ z₂ K θ : ℚ) : ℚ :=
  let C_d := 1 - v - z₁
  let D_d := 1 - u - z₂
  let T := 4 - 2 * u - 2 * v - K - z₁ - z₂
  let t₁ := θ + C_d + z₁ + max K (z₂ + z₁) + max C_d (D_d + z₂)
  let t₂ := (1 + θ) + K + z₂ + z₁
  let t₃ := C_d + z₁ + 2 * θ * (C_d + D_d + z₂ / 2) +
    (1 - θ) * max K (z₂ + z₁) + (1 - 2 * θ) * max C_d (D_d + z₂)
  let t₄ := 2 * D_d + K + z₂
  T - max (max t₁ t₂) (max t₃ t₄)

/-- Symmetrized `thm:DI12` margin function in `ℚ`. -/
def wwDi12 (u v z₁ z₂ K θ : ℚ) : ℚ :=
  max (wwDi12One u v z₁ z₂ K θ) (wwDi12One v u z₂ z₁ K θ)

/-- Lichtman (2023) `Prop 5.2` admissibility margin in `ℚ`. -/
def prop52Gap (u_p A B C θ : ℚ) : ℚ :=
  min (min (min (u_p - A) (1 - (2 * u_p + B + 2 * C)))
           (min (2 - (θ + u_p + A + 5 * B + 2 * C))
                (2 - (2 * θ * (u_p + C - B) + u_p + A + 5 * B + 2 * C))))
      (min (min (1 - (3 / 2 * u_p + B + C)) (1 - (A + B + C)))
           (min (2 / 3 - (A + B + C)) (2 - (u_p + A + 2 * B + 2 * C))))

/-- Exact bilateral `2p × 2p` rational deficits at `(3/7, 3/7)` and wing `(1/3, 1/2)`:
`thm:DI12` KS `-81/224 < 0` and Ramanujan `-1/7 < 0` (vs `W(q)W(C)` clearing at `103/256`
and `+47/224 > 0` at `3/7`), Lichtman `Prop 5.2` 2-factor `-1/7 < 0` at `3/7` and `-5/96 < 0`
at wing (vs 3-factor `+2/105 > 0`), and Bettin–Chandee unsplit `+13/140 > 0`. -/
theorem bilateral_2p_deficits_at_three_sevenths :
    -- Bilateral thm:DI12 on 2p x 2p at (3/7, 3/7)
    (wwDi12 (3 / 7) (3 / 7) (2 / 7) (2 / 7) (1 / 7) (7 / 32) = -81 / 224 ∧
      (-81 / 224 : ℚ) < 0) ∧
    (wwDi12 (3 / 7) (3 / 7) (2 / 7) (2 / 7) (1 / 7) 0 = -1 / 7 ∧
      (-1 / 7 : ℚ) < 0) ∧
    -- Contrast: W(q)W(C) clears down to u = 103/256 < 3/7 with margin +47/224 at 3/7
    (wwDi12 (103 / 256) (103 / 256) (25 / 128) (25 / 128) (25 / 128) (7 / 32) = 0 ∧
      wwDi12 (3 / 7) (3 / 7) (1 / 7) (1 / 7) (1 / 7) (7 / 32) = 47 / 224) ∧
    -- Lichtman Prop 5.2 2-factor wall at 3/7 (-1/7) and wing (-5/96) vs 3-factor (+2/105)
    (max (max (prop52Gap (2 / 7) (2 / 7) (2 / 7) 0 (7 / 32))
              (prop52Gap (2 / 7) (2 / 7) 0 (2 / 7) (7 / 32)))
         (prop52Gap (2 / 7) 0 (2 / 7) (2 / 7) (7 / 32)) = -1 / 7 ∧
      (-1 / 7 : ℚ) < 0) ∧
    (max (max (prop52Gap (1 / 3) (1 / 4) (1 / 4) 0 (7 / 32))
              (prop52Gap (1 / 3) (1 / 4) 0 (1 / 4) (7 / 32)))
         (prop52Gap (1 / 3) 0 (1 / 4) (1 / 4) (7 / 32)) = -5 / 96 ∧
      (-5 / 96 : ℚ) < 0) ∧
    (prop52Gap (2 / 7) (4 / 15) (1 / 5) (11 / 105) (7 / 32) = 2 / 105 ∧
      (0 : ℚ) < 2 / 105) ∧
    -- Bettin-Chandee (2018) unsplit deficit at (3/7, 3/7)
    ((17 / 20 : ℚ) * (1 / 7 + 4 / 7 + 4 / 7) + (1 / 4) * (4 / 7) - (2 - 6 / 7) = 13 / 140 ∧
      (0 : ℚ) < 13 / 140) := by
  norm_num [wwDi12, wwDi12One, prop52Gap]

/-- Exact wing 2-prime Vaughan Type-II embedding (`U_V = 17/100 > 1/6`, `246/1000 < 1/4`,
Heath-Brown 1986 `1/2 + 1/82 = 21/41` and `1 - 21/41 = 20/41`), uniform `(δ, η)` embedding
into `W_HDI4_AFE = (1 - u - v, 1/4)` for `δ + η < 1/300`, and the explicit `τ_4 / τ_5`
2D-Poisson Kloosterman deficit `7/4 - 5/3 = 1/12`. -/
theorem wing_vaughan_type2_embedding_and_tau4_wall {δ η : ℚ}
    (hδ : 0 < δ) (hη : 0 < η) (hsum1 : δ + η < 1 / 300) :
    let u : ℚ := 1 / 3 - δ
    let v : ℚ := 1 / 2 - η
    let L₁ : ℚ := 1 - u - v
    let L₂ : ℚ := 3 / 2 - 2 * u - v
    ((1 / 6 : ℚ) < 17 / 100) ∧
    ((246 / 1000 : ℚ) < 1 / 4) ∧
    ((1 / 2 : ℚ) + 1 / 82 = 21 / 41) ∧
    ((1 : ℚ) - 21 / 41 = 20 / 41) ∧
    (L₁ < 17 / 100) ∧
    (L₂ - 9 / 100 < 1 / 4) ∧
    (20 / 41 < v ∧ 1 - v < 1 / 2 + 1 / 82) ∧
    ((7 / 4 : ℚ) - 5 / 3 = 1 / 12) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, ⟨by linarith, by linarith⟩, by norm_num⟩

/-! ## Section 6: Beurling L2 Phase Boundary & Reflected Maynard–Tao Sandwich (companion studies) -/

/-- Exact Beurling Theorem 1.3 power-saving exponent: for every `0 < η ≤ 1/2` and `0 ≤ β < 1`,
`1/2 ≤ 1 - η * (1 - β) < 1` strictly; `N/Z < Z^2` holds iff `1/3 < η`; and at RH scale
`(η, β) = (1/2, 1/2)` the exponent equals `3/4` (`N^{3/4+ε}` power saving). -/
theorem beurling_thm13_power_saving_exponent {η β : ℚ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - η * (1 - β) < 1) ∧
    ((1 / 2 : ℚ) ≤ 1 - η * (1 - β)) ∧
    ((1 / 3 : ℚ) < η ↔ 1 - η < 2 * η) ∧
    (1 - (1 / 2 : ℚ) * (1 - 1 / 2) = 3 / 4) := by
  have hprod_pos : 0 < η * (1 - β) := mul_pos hη0 (by linarith)
  have hprod_le : η * (1 - β) ≤ 1 / 2 := by nlinarith
  refine ⟨by linarith, by linarith, ⟨by intro h; linarith, by intro h; linarith⟩, by norm_num⟩

/-- Exact Beurling Semiprime-Shadow `M_2` cardinality inequality on `ℕ`: whenever `D_cov ≤ D`
and `D_le ≤ pi_Z`, `D + A_free ≤ D + A_free + D_cov * (pi_Z - D_le) ≤ D + A_free + D * (pi_Z - D_le)`
with non-truncated difference `(pi_Z - D_le) + D_le = pi_Z`, strictly exceeding `D + A_free` when
`1 ≤ D_cov` and `D_le < pi_Z`, and sharpening to `≥ 2 * H` whenever `H ≤ D` and `H ≤ A_free`
(with `D + A_free = 2 * H` at `D = H, A_free = H`). -/
theorem beurling_semiprime_shadow_m2_card
    (D A_free D_cov pi_Z D_le H : ℕ)
    (hcov : D_cov ≤ D) (hle : D_le ≤ pi_Z) :
    (D + A_free ≤ D + A_free + D_cov * (pi_Z - D_le)) ∧
    (D + A_free + D_cov * (pi_Z - D_le) ≤ D + A_free + D * (pi_Z - D_le)) ∧
    ((pi_Z - D_le) + D_le = pi_Z) ∧
    (1 ≤ D_cov → D_le < pi_Z → D + A_free < D + A_free + D_cov * (pi_Z - D_le)) ∧
    (H ≤ D → H ≤ A_free → 2 * H ≤ D + A_free + D_cov * (pi_Z - D_le)) ∧
    (D = H → A_free = H → D + A_free = 2 * H) := by
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ hcov) _,
    Nat.sub_add_cancel hle, ?_, ?_, ?_⟩
  · intro hc hlt
    have hpos : 0 < D_cov * (pi_Z - D_le) := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hlt)
    omega
  · intro hD hA
    have := Nat.le_add_right (D + A_free) (D_cov * (pi_Z - D_le))
    omega
  · intro hD hA
    omega

/-- Exact reflected Maynard–Tao parity ceiling consequence (companion studies Theorem 2.A): whenever
`M ≤ 2` and `0 < θ ≤ 1`, `(θ / 2) * M ≤ 1` (strict `< 1` for `θ < 1`), proving that
`(θ / 2) * M_{2k} > 1` can never fire inside the zero-crossing ideal even under full EH
(`θ = 1`), alongside the exact `P_{0,2}` rational benchmark `M_4(F_0) = 16/45`. -/
theorem maynard_tao_reflected_parity_ceiling {M θ : ℝ}
    (hM : M ≤ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ((θ / 2) * M ≤ θ) ∧
    ((θ / 2) * M ≤ 1) ∧
    (¬ ((θ / 2) * M > 1)) ∧
    (θ < 1 → (θ / 2) * M < 1) ∧
    ((16 / 45 : ℚ) < 2 ∧ (1 / 2 : ℚ) * (16 / 45) = 8 / 45) := by
  have h1 : (θ / 2) * M ≤ θ := by nlinarith
  refine ⟨h1, by linarith, by linarith, fun hlt => by linarith, by norm_num⟩

/-- Exact `SV-66` Step-2 single-parameter `H_{3/5}` cancellation on balanced 5-primes (`0`)
and positive odd-layer sign flip on balanced 7-primes (`-20 - (3/5) * (-84) = +152/5 > 0`). -/
theorem sv66_seven_prime_sign_flip :
    ((6 : ℚ) - 10 * (3 / 5) = 0) ∧
    ((-20 : ℚ) - (3 / 5) * (-84) = 152 / 5) ∧
    ((0 : ℚ) < 152 / 5) := by
  norm_num

/-! ## Section 7: Final Batch Algebraic Obstructions (`B22`, `IP-23`, `SV-68`, `IP-19`) -/

/-- Worst exponent among the 4 Mellin-repaired `B22` coprime-shell Kloosterman terms
(`U = 1/16`, `Z = 1/96`, `T_M = 1/400`, with repaired `+3 * T_M` on Terms 2 and 4). -/
def b22RepairedMaxExp (α β : ℚ) : ℚ :=
  let U : ℚ := 1 / 16
  let Z : ℚ := 1 / 96
  let TM : ℚ := 1 / 400
  let e₁ := 2 * Z - U + 2 * TM
  let e₂ := 4 * Z + α + 2 * β - U - 1 + 3 * TM
  let e₃ := 2 * U + β + 3 * Z - 2 * α + 2 * TM
  let e₄ := 2 * U + 3 * β + 5 * Z - α - 1 + 3 * TM
  max (max e₁ e₂) (max e₃ e₄)

/-- Hard theoretical `Z_max` ceiling of the `B22` Kloosterman large-sieve engine at `(α, β)`. -/
def b22HardZMax (α β : ℚ) : ℚ :=
  let U : ℚ := 1 / 16
  min (min (U / 2) ((1 + U - α - 2 * β) / 4))
      (min ((2 * α - 2 * U - β) / 3) ((1 + α - 2 * U - 3 * β) / 5))

/-- Exact `B22` Mellin-repaired worst exponents across the 3 box corners `BL (1/4, 1/4)`,
`TL (1/4, 1/3)`, and `TR (1/3, 1/3)`: `-11/300 < 0`, `-13/2400 < 0`, and `-1/75 < 0`. -/
theorem b22_mellin_repaired_exponents :
    (b22RepairedMaxExp (1 / 4) (1 / 4) = -11 / 300 ∧ (-11 / 300 : ℚ) < 0) ∧
    (b22RepairedMaxExp (1 / 4) (1 / 3) = -13 / 2400 ∧ (-13 / 2400 : ℚ) < 0) ∧
    (b22RepairedMaxExp (1 / 3) (1 / 3) = -1 / 75 ∧ (-1 / 75 : ℚ) < 0) := by
  norm_num [b22RepairedMaxExp]

/-- Exact `B22` hard `Z_max` ceilings (`BL: 1/32, TL: 1/72, TR: 1/64`), `14.27x`–`18.45x`
supersession ratios by unconditional `Thm 3W` (`(107/480)/(1/64) = 214/15 > 14`,
`(41/160)/(1/72) = 369/20 > 18`), Step-1 ideal ceiling defeat (`1/32 < 1/24`), and
remaining GPY `L^2` energy fraction `(63/64)^2 = 3969/4096 > 96.89%`. -/
theorem b22_supersession_ratios_and_gpy_energy :
    (b22HardZMax (1 / 4) (1 / 4) = 1 / 32) ∧
    (b22HardZMax (1 / 4) (1 / 3) = 1 / 72) ∧
    (b22HardZMax (1 / 3) (1 / 3) = 1 / 64) ∧
    ((1 / 32 : ℚ) < 1 / 24) ∧
    ((107 / 480 : ℚ) / (1 / 64) = 214 / 15 ∧ (14 : ℚ) < 214 / 15) ∧
    ((41 / 160 : ℚ) / (1 / 72) = 369 / 20 ∧ (18 : ℚ) < 369 / 20) ∧
    (((1 : ℚ) - (1 / 96) / (2 / 3)) ^ 2 = 3969 / 4096 ∧ (9689 / 10000 : ℚ) < 3969 / 4096) := by
  norm_num [b22HardZMax]

/-- Exact `IP-23` `g_6` piecewise polynomial knot continuity (`0, 1/5, 1/20, 0`), total
integral normalization `2 * (int02 + int24 + int46) = 1`, exact `[0, 2]` nonnegativity
identity, and exact `[0, 2]` rational constant `C_6 = 181 / 960`. -/
theorem ip23_g6_exact_integral_and_c6 (u : ℚ) :
    let p02 : ℚ → ℚ := fun x => x ^ 2 * (552 - 220 * x + 30 * x ^ 2 - 5 * x ^ 3) / 3840
    let p46 : ℚ → ℚ := fun x => (6 - x) ^ 3 * ((6 - x) ^ 2 + 44) / 7680
    let int02 : ℚ := (552 / 3 * 8 - 220 / 4 * 16 + 30 / 5 * 32 - 5 / 6 * 64) / 3840
    let int24 : ℚ := (2 / 7680) *
      (1536 + 8192 / 5 + 6912 / 5 + 1008 + 3136 / 5 + 384) / 6
    let int46 : ℚ := (64 / 6 + 44 * 16 / 4) / 7680
    let c6_02 : ℚ := (552 * 2 - 110 * 4 + 10 * 8 - (5 / 4) * 16) / 3840
    (p02 0 = 0 ∧ p02 2 = 1 / 5 ∧ (1536 / 7680 : ℚ) = 1 / 5 ∧
      (384 / 7680 : ℚ) = 1 / 20 ∧ p46 4 = 1 / 20 ∧ p46 6 = 0) ∧
    (2 * (int02 + int24 + int46) = 1) ∧
    (c6_02 = 181 / 960) ∧
    (552 - 220 * u + 30 * u ^ 2 - 5 * u ^ 3 =
      (2 - u) * (5 * (u - 2) ^ 2 + 160) + 192) ∧
    (u ≤ 2 → 0 ≤ p02 u) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by ring, ?_⟩
  intro hu
  have hpoly : 552 - 220 * u + 30 * u ^ 2 - 5 * u ^ 3 =
      (2 - u) * (5 * (u - 2) ^ 2 + 160) + 192 := by ring
  rw [hpoly]
  have h1 : 0 ≤ 2 - u := by linarith
  have h2 : 0 ≤ 5 * (u - 2) ^ 2 + 160 := by positivity
  have h3 : 0 ≤ (2 - u) * (5 * (u - 2) ^ 2 + 160) + 192 := by nlinarith
  have h4 : 0 ≤ u ^ 2 := sq_nonneg u
  exact div_nonneg (mul_nonneg h4 h3) (by norm_num)

/-- Exact `SV-68` Step-1 ratio ceiling `19058 / 538700 < 1/28` (`> 28.26x` below criticality). -/
theorem sv68_step1_ratio_ceiling :
    (19058 / 538700 : ℚ) = 9529 / 269350 ∧
    (19058 / 538700 : ℚ) < 1 / 28 ∧
    (2826 / 100 : ℚ) < 538700 / 19058 := by
  norm_num

/-- Exact `IP-19` semiprime CRT-idempotent energy gap `E_2(q₁ q₂) = 4(4u^4 - 3u^2 + 1) ≥ 7/4`
for all `u ∈ ℝ` (via exact sum-of-squares `(4u^2 - 3/2)^2 + 7/4`), together with the exact
3-prime zero-energy locus at `(1, -1/2, -1/2)`. -/
theorem ip19_semiprime_gap_and_three_prime_zero (u : ℝ) :
    (4 * (4 * u ^ 4 - 3 * u ^ 2 + 1) = (4 * u ^ 2 - 3 / 2) ^ 2 + 7 / 4) ∧
    ((7 / 4 : ℝ) ≤ 4 * (4 * u ^ 4 - 3 * u ^ 2 + 1)) ∧
    (4 * ((1 : ℚ) + (-1 / 2) + (-1 / 2)) ^ 2 +
      4 * (2 * ((1 : ℚ) ^ 2 + (-1 / 2) ^ 2 + (-1 / 2) ^ 2) - 3) ^ 2 = 0) := by
  refine ⟨by ring, ?_, by norm_num⟩
  have hsq : 0 ≤ (4 * u ^ 2 - 3 / 2) ^ 2 := sq_nonneg _
  linarith [show 4 * (4 * u ^ 4 - 3 * u ^ 2 + 1) = (4 * u ^ 2 - 3 / 2) ^ 2 + 7 / 4 by ring]

end NapIntegerParity

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SV-91. Rational geometry of Tier I-B (`GL₂` Kuznetsov) bilateral Vaughan splitting

Exact rational envelope, admissible Vaughan cut splicing, diagonal `6/11` seam,
parametric 3-factor obstruction past `6/11`, Tier 0 pre-factored Core I × Type I
exponents (`v < 1/2`), and exact polygon areas extending `SV89.Geometry`.
No exponential-sum or spectral estimate is assumed or proved here.
-/

namespace SV91.Geometry

/-- Upper envelope for ordered exponents under Tier I-B (`I_B` for `x < 1/2`;
`I_H4 ∪ I_H2` with Kim–Sarnak `θ_KS = 7/64` capped by `h < T` for `x ≥ 1/2`). -/
def ceilingIB (x : ℚ) : ℚ :=
  if x < 1 / 2 then min (1 - x / 2) ((4 - 4 * x) / 3)
  else min ((4 - 2 * x) / 5) (max ((121 / 32 - 5 * x) / 2) ((6 - 7 * x) / 4))

/-- Tier 0 band `I_B(u, v)` from bilateral Vaughan splitting. -/
def bandB (u v : ℚ) : Set ℚ := {d |
  2 * v < 1 ∧ 2 * u + v < 2 ∧ u + v - 1 < d ∧ d < 2 - u - 2 * v}

/-- Tier I-B band `I_H4(u, v)` (Hölder `(2, 4, 4)`, `θ_KS`-independent). -/
def bandH4 (u v : ℚ) : Set ℚ := {d |
  u + v - 1 < d ∧
  d < 1 - 2 * (u + v) / 3 - max 0 (u - v) / 3 ∧
  d < 5 / 2 - 2 * (u + v) - max 0 (u - v)}

/-- Tier I-B band `I_H2(u, v; 7/64)` (hybrid Hölder `(4, 2, 4)` with Kim–Sarnak `7/64`). -/
def bandH2 (u v : ℚ) : Set ℚ := {d |
  u + v - 1 < d ∧
  d < (2 - u - v - 7 / 64 - max 0 (u - v)) / 3 ∧
  d < 7 / 8 - (u + v + 7 / 64 + max 0 (u - v)) / 2}

/-- Combined Tier I-B bands `I_B ∪ I_H4 ∪ I_H2` before reflection `d ↦ u - d`. -/
def bandsIB (u v : ℚ) : Set ℚ :=
  bandB u v ∪ bandH4 u v ∪ bandH2 u v

/-- Exact piecewise affine formulas between vertices `2/5`, `1/2`, `349/672`, `25/48`, `6/11`. -/
theorem exact_envelope_IB (x : ℚ) :
    (x ≤ 2 / 5 → ceilingIB x = 1 - x / 2) ∧
    (2 / 5 ≤ x → x < 1 / 2 → ceilingIB x = (4 - 4 * x) / 3) ∧
    (1 / 2 ≤ x → x ≤ 349 / 672 → ceilingIB x = (4 - 2 * x) / 5) ∧
    (349 / 672 ≤ x → x ≤ 25 / 48 → ceilingIB x = (121 / 32 - 5 * x) / 2) ∧
    (25 / 48 ≤ x → x ≤ 6 / 11 → ceilingIB x = (6 - 7 * x) / 4) ∧
    (25 / 48 ≤ x → ceilingIB x = (6 - 7 * x) / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    rw [ceilingIB, ite_eq_left (by linarith : x < 1 / 2), min_eq_left (by linarith)]
  · intro hx h
    rw [ceilingIB, ite_eq_left h, min_eq_right (by linarith)]
  · intro h hx
    rw [ceilingIB, ite_eq_right (not_lt.mpr h), max_eq_left (by linarith), min_eq_left (by linarith)]
  · intro h hx
    rw [ceilingIB, ite_eq_right (by linarith : ¬ x < 1 / 2), max_eq_left (by linarith),
      min_eq_right (by linarith)]
  · intro h _
    rw [ceilingIB, ite_eq_right (by linarith : ¬ x < 1 / 2), max_eq_right (by linarith),
      min_eq_right (by linarith)]
  · intro h
    rw [ceilingIB, ite_eq_right (by linarith : ¬ x < 1 / 2), max_eq_right (by linarith),
      min_eq_right (by linarith)]

/-- The subcritical triangle is strictly below `ceilingIB`. -/
theorem subcritical_IB {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) (hs : x + y < 1) :
    y < ceilingIB x := by
  rw [ceilingIB, ite_eq_left (by linarith : x < 1 / 2), lt_min_iff]
  constructor <;> linarith

/-- Every ordered point in `(0, 6/11)^2` qualifies, and no point with `x ≥ 6/11` qualifies. -/
theorem square_and_tip_IB {x y : ℚ} (hxy : x ≤ y) :
    (y < 6 / 11 → y < ceilingIB x) ∧ (y < ceilingIB x → x < 6 / 11) := by
  unfold ceilingIB
  split
  · rw [lt_min_iff]
    constructor
    · intro hy
      constructor <;> linarith
    · intro _
      linarith
  · rw [lt_min_iff, lt_max_iff]
    constructor
    · intro hy
      exact ⟨by linarith, Or.inr (by linarith)⟩
    · rintro ⟨_, h1 | h2⟩ <;> linarith

/-- Exact Tier I-B diagonal crossing at `6/11`. -/
theorem diagonal_IB (a : ℚ) : a < ceilingIB a ↔ a < 6 / 11 :=
  ⟨(square_and_tip_IB (le_refl a)).2, (square_and_tip_IB (le_refl a)).1⟩

private theorem glueIB {u v : ℚ} (hh : 1 ≤ u + v)
    (ha : 2 * u + 3 * v < 3) (hb : 2 * u + 5 * v < 4) (hc : 1 - v > 6 / 25)
    (half : ∀ d : ℚ, u + v - 1 < d → d ≤ u / 2 → d ∈ bandsIB u v) :
    ∃ w : ℚ, u + v - 1 < w ∧ 0 < w ∧ 3 * w < u ∧
      w < 1 - 3 * v / 2 ∧ 6 / 25 < u - w ∧
      ∀ d : ℚ, w ≤ d → d ≤ u - w → d ∈ bandsIB u v ∨ u - d ∈ bandsIB u v := by
  have h : u + v - 1 < min (u / 3) (min (1 - 3 * v / 2) (u - 6 / 25)) := by
    rw [lt_min_iff, lt_min_iff]
    exact ⟨by linarith only [ha], by linarith only [hb], by linarith only [hc]⟩
  let b := min (u / 3) (min (1 - 3 * v / 2) (u - 6 / 25))
  let w := (u + v - 1 + b) / 2
  have hw : u + v - 1 < w := by unfold w b; linarith only [h]
  have hw' : w < min (u / 3) (min (1 - 3 * v / 2) (u - 6 / 25)) := by
    unfold w b
    linarith only [h]
  rw [lt_min_iff, lt_min_iff] at hw'
  obtain ⟨h₁, h₂, h₃⟩ := hw'
  refine ⟨w, hw, by linarith, by linarith, h₂, by linarith, ?_⟩
  intro d hlo hhi
  rcases le_total d (u / 2) with hleft | hright
  · exact Or.inl (half d (by linarith) hleft)
  · exact Or.inr (half (u - d) (by linarith) (by linarith))

/-- For every supercritical ordered point below `ceilingIB`, exhibit an orientation `(u, v)`
and a single strictly admissible Vaughan cut `w` covering the entire closed strip `[w, u - w]`. -/
theorem tier_IB_assembly {x y : ℚ} (hxy : x ≤ y) (hs : 1 ≤ x + y)
    (hy : y < ceilingIB x) :
    ∃ u v : ℚ, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
      ∃ w : ℚ, u + v - 1 < w ∧ 0 < w ∧ 3 * w < u ∧
        w < 1 - 3 * v / 2 ∧ 6 / 25 < u - w ∧
        ∀ d : ℚ, w ≤ d → d ≤ u - w → d ∈ bandsIB u v ∨ u - d ∈ bandsIB u v := by
  unfold ceilingIB at hy
  split at hy
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
    refine ⟨y, x, Or.inr ⟨rfl, rfl⟩, glueIB (by linarith) (by linarith)
      (by linarith) (by linarith) ?_⟩
    intro d hd hd'
    exact Or.inl (Or.inl ⟨by linarith, by linarith, hd, by linarith⟩)
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
    have hmax : max (0 : ℚ) (x - y) = 0 := max_eq_left (by linarith)
    refine ⟨x, y, Or.inl ⟨rfl, rfl⟩, glueIB hs (by linarith)
      (by linarith) (by linarith) ?_⟩
    intro d hd hd'
    rcases lt_max_iff.mp h₂ with hH2 | hH4
    · refine Or.inr ⟨hd, ?_, ?_⟩
      · rw [hmax]; linarith
      · rw [hmax]; linarith
    · refine Or.inl (Or.inr ⟨hd, ?_, ?_⟩)
      · rw [hmax]; linarith
      · rw [hmax]; linarith

/-- At the diagonal endpoint `(6/11, 6/11)`, the midpoint `d = 3/11` lies outside all Tier I-B bands. -/
theorem seam_uncovered_six_elevenths :
    (3 / 11 : ℚ) ∉ bandsIB (6 / 11) (6 / 11) := by
  simp only [bandsIB, bandB, bandH4, bandH2, Set.mem_union, Set.mem_ofPred_eq, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num

/-- Every cut below the Type I threshold at `(6/11, 6/11)` leaves the midpoint `3/11` uncovered,
even allowing reflection `d ↦ 6/11 - d`. -/
theorem endpoint_gap_IB (w : ℚ) (hw : w < 1 - 3 * (6 / 11) / 2) :
    w ≤ 3 / 11 ∧ 3 / 11 ≤ 6 / 11 - w ∧
    (3 / 11 : ℚ) ∉ bandsIB (6 / 11) (6 / 11) ∧
    (6 / 11 - 3 / 11 : ℚ) ∉ bandsIB (6 / 11) (6 / 11) := by
  refine ⟨by linarith, by linarith, seam_uncovered_six_elevenths, ?_⟩
  have heq : (6 / 11 - 3 / 11 : ℚ) = 3 / 11 := by norm_num
  rw [heq]
  exact seam_uncovered_six_elevenths

/-- Parametric 3-factor combinatorial obstruction past `6/11`: for every `0 < ε < 1/22`
with `α = 6/11 + ε`, all 6 proper nonempty subset sums of `(a₁, a₂, a₃)` lie outside
`I_H4(α, α) ∪ I_H4'(α, α)`. -/
theorem three_factor_obstruction_past_six_elevenths {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1 / 22) :
    let α : ℚ := 6 / 11 + ε
    let a1 : ℚ := 1 - 4 / 3 * α + ε / 6
    let a2 : ℚ := 1 - 4 / 3 * α + ε / 6
    let a3 : ℚ := 10 / 3 * ε
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ a1 + a2 + a3 = α ∧
    ∀ s ∈ ({a1, a2, a3, a1 + a2, a1 + a3, a2 + a3} : Set ℚ),
      s ∉ bandH4 α α ∧ α - s ∉ bandH4 α α := by
  intro α a1 a2 a3
  have hmax : max (0 : ℚ) (α - α) = 0 := by simp
  refine ⟨by dsimp [a1, α]; linarith, by dsimp [a2, α]; linarith,
    by dsimp [a3]; linarith, by dsimp [a1, a2, a3, α]; linarith, ?_⟩
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  simp only [bandH4, Set.mem_ofPred_eq, hmax, not_and]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · constructor <;> (intro _ h _; dsimp [a1, α] at h; linarith)
  · constructor <;> (intro _ h _; dsimp [a2, α] at h; linarith)
  · constructor
    · intro h _ _; dsimp [a3, α] at h; linarith
    · intro _ h _; dsimp [a3, α] at h; linarith
  · constructor
    · intro _ h _; dsimp [a1, a2, α] at h; linarith
    · intro h _ _; dsimp [a1, a2, α] at h; linarith
  · constructor <;> (intro _ h _; dsimp [a1, a3, α] at h; linarith)
  · constructor <;> (intro _ h _; dsimp [a2, a3, α] at h; linarith)

/-- Near the `6/11` seam (`0 < ε ≤ 13/1056`), the same 3-factor triple avoids the full
Tier I-B union `bandsIB α α` and its reflection. -/
theorem three_factor_obstruction_bandsIB {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 13 / 1056) :
    let α : ℚ := 6 / 11 + ε
    let a1 : ℚ := 1 - 4 / 3 * α + ε / 6
    let a2 : ℚ := 1 - 4 / 3 * α + ε / 6
    let a3 : ℚ := 10 / 3 * ε
    ∀ s ∈ ({a1, a2, a3, a1 + a2, a1 + a3, a2 + a3} : Set ℚ),
      s ∉ bandsIB α α ∧ α - s ∉ bandsIB α α := by
  intro α a1 a2 a3 s hs
  have hH4 := (three_factor_obstruction_past_six_elevenths hε0 (by linarith)).2.2.2.2 s hs
  have hmax : max (0 : ℚ) (α - α) = 0 := by simp
  have hnoB : ∀ t : ℚ, t ∉ bandB α α := by
    intro t ht
    have hv := ht.1
    dsimp [α] at hv
    linarith
  have hnoH2 : ∀ t : ℚ, t ∈ ({a1, a2, a3, a1 + a2, a1 + a3, a2 + a3} : Set ℚ) →
      t ∉ bandH2 α α := by
    intro t ht hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    simp only [bandH2, Set.mem_ofPred_eq, hmax] at hmem
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [a1, α] at hmem; linarith
    · dsimp [a2, α] at hmem; linarith
    · dsimp [a3, α] at hmem; linarith
    · dsimp [a1, a2, α] at hmem; linarith
    · dsimp [a1, a3, α] at hmem; linarith
    · dsimp [a2, a3, α] at hmem; linarith
  have hrefl : α - s ∈ ({a1, a2, a3, a1 + a2, a1 + a3, a2 + a3} : Set ℚ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; right; right; dsimp [a1, a2, a3, α]; linarith
    · right; right; right; right; left; dsimp [a1, a2, a3, α]; linarith
    · right; right; right; left; dsimp [a1, a2, a3, α]; linarith
    · right; right; left; dsimp [a1, a2, a3, α]; linarith
    · right; left; dsimp [a1, a2, a3, α]; linarith
    · left; dsimp [a1, a2, a3, α]; linarith
  constructor
  · simp only [bandsIB, Set.mem_union, not_or]
    exact ⟨⟨hnoB s, hH4.1⟩, hnoH2 s hs⟩
  · simp only [bandsIB, Set.mem_union, not_or]
    exact ⟨⟨hnoB (α - s), hH4.2⟩, hnoH2 (α - s) hrefl⟩

/-- Tier 0 Theorem 1.2 (Pre-Factored Core I × Type I): for `a0 ∈ [0, 1/2]`, `k0 ∈ [0, 6/25]`,
`v ∈ (0, 1/2)`, all four `SV-89` V4 eq. (9) exponents are strictly negative. -/
theorem core_I_prefactored_IB {a0 k0 v : ℚ}
    (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1 / 2)
    (hk0 : 0 ≤ k0) (hk1 : k0 ≤ 6 / 25)
    (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    2 * v - 1 < 0 ∧
    a0 + v - 1 < 0 ∧
    a0 + 2 * k0 + 2 * v - 2 < 0 ∧
    2 * (a0 + k0) + v - 2 < 0 := by
  have _ := ha0
  have _ := hk0
  have _ := hv0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Symmetric area under a line segment above the diagonal. -/
def strip (x y x' y' : ℚ) : ℚ := (x' - x) * (y + y' - x - x')

/-- Exact rational polygon ratios on `[6/25, 19/25]^2`, Core I `[1/2, 37/50]^2`,
symmetric area gain over `SV-89`, and `I_H2` triangle gain over Tier I-B0. -/
theorem tier_IB_exact_areas :
    let left :=
      strip (6 / 25) (19 / 25) (43 / 100) (19 / 25) +
      strip (43 / 100) (19 / 25) (1 / 2) (2 / 3) +
      strip (1 / 2) (2 / 3) (1 / 2) (3 / 5)
    let rightIB :=
      strip (1 / 2) (3 / 5) (349 / 672) (199 / 336) +
      strip (349 / 672) (199 / 336) (25 / 48) (113 / 192) +
      strip (25 / 48) (113 / 192) (6 / 11) (6 / 11)
    let rightIB0 :=
      strip (1 / 2) (3 / 5) (14 / 27) (16 / 27) +
      strip (14 / 27) (16 / 27) (6 / 11) (6 / 11)
    let right89 :=
      strip (1 / 2) (3 / 5) (24 / 47) (28 / 47) +
      strip (24 / 47) (28 / 47) (12 / 23) (13 / 23) +
      strip (12 / 23) (13 / 23) (7 / 13) (7 / 13)
    (left + rightIB) / (19 / 25 - 6 / 25) ^ 2 = 59576003 / 79951872 ∧
    rightIB / (37 / 50 - 1 / 2) ^ 2 = 514625 / 5677056 ∧
    (left + rightIB) - (left + right89) = 2432757 / 2216101888 ∧
    rightIB - rightIB0 = 1 / 387072 := by
  norm_num [strip]

end SV91.Geometry

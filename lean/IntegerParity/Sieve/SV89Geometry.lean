import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SV-89. Rational geometry of bilateral Vaughan splitting

The paper on reciprocal energy, §§1, 3–4. We verify the linear inequalities,
the existence of a cut working on the *whole* closed Type II strip, and
the normalized polygon sums. No exponential-sum estimate is assumed or proved.
-/

namespace SV89.Geometry

/-- Upper envelope for ordered exponents. Above the diagonal crossing
the affine continuation automatically fails the strict test. -/
def ceiling (x : ℚ) : ℚ :=
  if x < 1 / 2 then min (1 - x / 2) ((4 - 4 * x) / 3)
  else if x ≤ 12 / 23 then min ((4 - 2 * x) / 5) ((8 - 11 * x) / 4)
  else (7 - 8 * x) / 5

/-- The four intervals used in the gluing step, in the order B, 2, E, A.
Both competing lower bounds and the side conditions are retained. -/
def bands (u v : ℚ) : Set ℚ := {d |
  (2 * v < 1 ∧ 2 * u + v < 2 ∧ u + v - 1 < d ∧ d < 2 - u - 2 * v) ∨
  (u + v - 1 < d ∧ d < 4 - 5 * u - 2 * v) ∨
  (4 * u + 3 * v < 4 ∧ u + v - 1 < d ∧ u + 3 * v - 2 < d ∧
    d < 4 - 3 * u - 4 * v) ∨
  (4 * u + 3 * v < 4 ∧ 2 * (u + v - 1) < d ∧ 2 * u + 4 * v - 3 < d ∧
    d < 3 - 2 * u - 3 * v)}

/-- Endpoints of the active affine pieces, including the vertical jump at 1/2. -/
theorem exact_envelope (x : ℚ) :
    (x ≤ 2 / 5 → ceiling x = 1 - x / 2) ∧
    (2 / 5 ≤ x → x < 1 / 2 → ceiling x = (4 - 4 * x) / 3) ∧
    (1 / 2 ≤ x → x ≤ 24 / 47 → ceiling x = (4 - 2 * x) / 5) ∧
    (24 / 47 ≤ x → x ≤ 12 / 23 → ceiling x = (8 - 11 * x) / 4) ∧
    (12 / 23 < x → ceiling x = (7 - 8 * x) / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    rw [ceiling, ite_eq_left (by linarith : x < 1 / 2), min_eq_left (by linarith)]
  · intro hx h
    rw [ceiling, ite_eq_left h, min_eq_right (by linarith)]
  · intro h hx
    rw [ceiling, ite_eq_right (not_lt.mpr h), ite_eq_left (by linarith : x ≤ 12 / 23),
      min_eq_left (by linarith)]
  · intro h hx
    rw [ceiling, ite_eq_right (by linarith : ¬ x < 1 / 2), ite_eq_left hx, min_eq_right (by linarith)]
  · intro hx
    rw [ceiling, ite_eq_right (by linarith : ¬ x < 1 / 2), ite_eq_right (not_le.mpr hx)]

/-- The subcritical triangle is included without any Type II argument. -/
theorem subcritical {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) (hs : x + y < 1) :
    y < ceiling x := by
  rw [ceiling, ite_eq_left (by linarith : x < 1 / 2), lt_min_iff]
  constructor <;> linarith

/-- Every ordered point in a strictly smaller square qualifies.
The reverse inequality uses only the four affine comparisons. -/
theorem square_and_tip {x y : ℚ} (hxy : x ≤ y) :
    (y < 7 / 13 → y < ceiling x) ∧ (y < ceiling x → x < 7 / 13) := by
  unfold ceiling
  split
  · rw [lt_min_iff]
    constructor
    · intro hy
      constructor <;> linarith
    · intro _
      linarith
  · split
    · rw [lt_min_iff]
      constructor
      · intro hy
        constructor <;> linarith
      · intro _
        linarith
    · constructor <;> intro hy <;> linarith

theorem diagonal (a : ℚ) : a < ceiling a ↔ a < 7 / 13 := by
  exact ⟨(square_and_tip (le_refl a)).2, (square_and_tip (le_refl a)).1⟩

private theorem glue {u v : ℚ} (hh : 1 ≤ u + v)
    (ha : 2 * u + 3 * v < 3) (hb : 2 * u + 5 * v < 4) (hc : 1 - v > 6 / 25)
    (half : ∀ d : ℚ, u + v - 1 < d → d ≤ u / 2 → d ∈ bands u v) :
    ∃ w : ℚ, u + v - 1 < w ∧ 0 < w ∧ 3 * w < u ∧
      w < 1 - 3 * v / 2 ∧ 6 / 25 < u - w ∧
      ∀ d : ℚ, w ≤ d → d ≤ u - w → d ∈ bands u v ∨ u - d ∈ bands u v := by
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

/-- For a supercritical point, exhibit the orientation and a single
strictly admissible Vaughan cut covering every split in its closed strip. -/
theorem six_region_assembly {x y : ℚ} (hxy : x ≤ y) (hs : 1 ≤ x + y)
    (hy : y < ceiling x) :
    ∃ u v : ℚ, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
      ∃ w : ℚ, u + v - 1 < w ∧ 0 < w ∧ 3 * w < u ∧
        w < 1 - 3 * v / 2 ∧ 6 / 25 < u - w ∧
        ∀ d : ℚ, w ≤ d → d ≤ u - w → d ∈ bands u v ∨ u - d ∈ bands u v := by
  unfold ceiling at hy
  split at hy
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
    refine ⟨y, x, Or.inr ⟨rfl, rfl⟩, glue (by linarith) (by linarith)
      (by linarith) (by linarith) ?_⟩
    intro d hd hd'
    exact Or.inl ⟨by linarith, by linarith, hd, by linarith⟩
  · split at hy
    · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
      refine ⟨x, y, Or.inl ⟨rfl, rfl⟩, glue hs (by linarith)
        (by linarith) (by linarith) ?_⟩
      intro d hd hd'
      exact Or.inr (Or.inl ⟨hd, by linarith⟩)
    · refine ⟨y, x, Or.inr ⟨rfl, rfl⟩, glue (by linarith) (by linarith)
        (by linarith) (by linarith) ?_⟩
      intro d hd hd'
      by_cases h₂ : d < 4 - 5 * y - 2 * x
      · exact Or.inr (Or.inl ⟨hd, h₂⟩)
      by_cases hE : d < 4 - 3 * y - 4 * x
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hd, by linarith, hE⟩))
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))

/-- At the diagonal endpoint every cut below the Type I threshold leaves
a genuine missing exponent, even allowing reflection in all four bands. -/
theorem endpoint_gap (w : ℚ) (hw : w < 1 - 3 * (7 / 13) / 2) :
    w ≤ 3 / 13 ∧ 3 / 13 ≤ 7 / 13 - w ∧
    (3 / 13 : ℚ) ∉ bands (7 / 13) (7 / 13) ∧
    (7 / 13 - 3 / 13 : ℚ) ∉ bands (7 / 13) (7 / 13) := by
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> norm_num [bands]

/-- Symmetric area under a line segment, above the diagonal. -/
def strip (x y x' y' : ℚ) : ℚ := (x' - x) * (y + y' - x - x')

/-- Sum over the closure vertices. The vertical segment contributes zero.
The gain uses the old vertex, not three collinear new points. -/
theorem polygon_fractions :
    let right := strip (1/2) (3/5) (24/47) (28/47) +
      strip (24/47) (28/47) (12/23) (13/23) + strip (12/23) (13/23) (7/13) (7/13)
    let left := strip (6/25) (19/25) (43/100) (19/25) +
      strip (43/100) (19/25) (1/2) (2/3) + strip (1/2) (2/3) (1/2) (3/5)
    let gain : ℚ := (26/49 - 12/23) * (53/95 - 21/38)
    (left + right) / (19/25 - 6/25)^2 = 21120641/28499484 ∧
    right / (37/50 - 1/2)^2 = 144875/2023632 ∧ gain = 1/21413 ∧
    (left + right - gain) / (19/25 - 6/25)^2 = 854727577/1153609548 ∧
    (right - gain) / (37/50 - 1/2)^2 = 1932625/27304368 := by
  norm_num [strip]

end SV89.Geometry

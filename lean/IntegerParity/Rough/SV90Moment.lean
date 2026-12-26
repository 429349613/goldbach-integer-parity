import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
SV-90 W25-5, B1 (2) and B5 (11), real weights. The sums include row and
column coincidences. No estimate about the primes is an input here.
-/

noncomputable section
open Finset

namespace SV90.Moment

variable {ι η κ : Type*}

def area (U : Finset ι) (V : Finset η) : ℝ := U.card * (V.card : ℝ)

def mass (U : Finset ι) (V : Finset η) (W : ι → η → ℝ) : ℝ :=
  ∑ p ∈ U, ∑ m ∈ V, W p m

def gram (U : Finset ι) (V : Finset η) (W : ι → η → ℝ) : ℝ :=
  ∑ t ∈ U ×ˢ U, (∑ m ∈ V, W t.1 m * W t.2 m) ^ 2

/-- Sum of squared row sums divided by the row length. Dividing by area
gives the mean of the squared row averages. -/
def rowEnergy (U : Finset ι) (V : Finset η) (W : ι → η → ℝ) : ℝ :=
  (∑ p ∈ U, (∑ m ∈ V, W p m) ^ 2) / V.card

private theorem cs_one (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, v i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, v i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v

private theorem column_expansion (U : Finset ι) (V : Finset η) (W : ι → η → ℝ) :
    (∑ m ∈ V, (∑ p ∈ U, W p m) ^ 2) =
    ∑ t ∈ U ×ˢ U, ∑ m ∈ V, W t.1 m * W t.2 m := by
  rw [sum_comm (s := U ×ˢ U)]
  refine sum_congr rfl ?_
  intro m _
  rw [sq, sum_product, sum_mul_sum]

/-- B1 (2) raised to the fourth power, without singular values. -/
theorem rectangle_fourth (U : Finset ι) (V : Finset η) (W : ι → η → ℝ) :
    mass U V W ^ 4 ≤ area U V ^ 2 * gram U V W := by
  let g : ι × ι → ℝ := fun t => ∑ m ∈ V, W t.1 m * W t.2 m
  have h₁ : mass U V W ^ 2 ≤ (V.card : ℝ) * ∑ t ∈ U ×ˢ U, g t := by
    unfold mass
    rw [sum_comm]
    have hc := cs_one V (fun m => ∑ p ∈ U, W p m)
    rw [column_expansion U V W] at hc
    exact hc
  have h₂ : (∑ t ∈ U ×ˢ U, g t) ^ 2 ≤ (U.card : ℝ) ^ 2 * gram U V W := by
    have hc := cs_one (U ×ˢ U) g
    rw [card_product, Nat.cast_mul, ← sq] at hc
    exact hc
  calc
    mass U V W ^ 4 = (mass U V W ^ 2) ^ 2 := by ring
    _ ≤ ((V.card : ℝ) * ∑ t ∈ U ×ˢ U, g t) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (V.card : ℝ) ^ 2 * (∑ t ∈ U ×ˢ U, g t) ^ 2 := mul_pow _ _ _
    _ ≤ (V.card : ℝ) ^ 2 * ((U.card : ℝ) ^ 2 * gram U V W) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = area U V ^ 2 * gram U V W := by unfold area; ring

/-- Area-weighted averaging over arbitrary nonempty rectangles.
The right side has one power of each area in its denominator. -/
theorem fourth_clamp (s : Finset κ) (U : κ → Finset ι) (V : κ → Finset η)
    (W : κ → ι → η → ℝ) (ha : ∀ i ∈ s, 0 < area (U i) (V i)) :
    (∑ i ∈ s, |mass (U i) (V i) (W i)|) ^ 4 ≤
      (∑ i ∈ s, area (U i) (V i)) ^ 3 *
        ∑ i ∈ s, gram (U i) (V i) (W i) / area (U i) (V i) := by
  let A := fun i => area (U i) (V i)
  let B := fun i => |mass (U i) (V i) (W i)|
  let Q := fun i => gram (U i) (V i) (W i)
  have hA : ∀ i ∈ s, 0 ≤ A i := fun i hi => (ha i hi).le
  have hQ : ∀ i ∈ s, 0 ≤ Q i / A i := by
    intro i hi
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (hA i hi)
  have h₁ : (∑ i ∈ s, B i) ^ 2 ≤ (∑ i ∈ s, A i) * ∑ i ∈ s, B i ^ 2 / A i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hA
      (fun i hi => div_nonneg (sq_nonneg _) (hA i hi)) ?_
    intro i hi
    rw [mul_div_cancel₀ _ (ha i hi).ne']
  have h₂ : (∑ i ∈ s, B i ^ 2 / A i) ^ 2 ≤ (∑ i ∈ s, A i) * ∑ i ∈ s, Q i / A i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hA hQ ?_
    intro i hi
    have hpos : 0 < A i := ha i hi
    rw [mul_div_cancel₀ _ hpos.ne', div_pow, div_le_iff₀ (pow_pos hpos 2), mul_comm (Q i)]
    dsimp [B]
    rw [sq_abs, ← pow_mul]
    exact rectangle_fourth (U i) (V i) (W i)
  calc
    (∑ i ∈ s, B i) ^ 4 = ((∑ i ∈ s, B i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, A i) * ∑ i ∈ s, B i ^ 2 / A i) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (∑ i ∈ s, A i) ^ 2 * (∑ i ∈ s, B i ^ 2 / A i) ^ 2 := mul_pow _ _ _
    _ ≤ (∑ i ∈ s, A i) ^ 2 * ((∑ i ∈ s, A i) * ∑ i ∈ s, Q i / A i) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = (∑ i ∈ s, A i) ^ 3 * ∑ i ∈ s, Q i / A i := by ring

/-- Independent second-moment route, applied separately to each band. -/
theorem second_clamp (s : Finset κ) (U : κ → Finset ι) (V : κ → Finset η)
    (W : κ → ι → η → ℝ) (hv : ∀ i ∈ s, 0 < (V i).card) :
    (∑ i ∈ s, |mass (U i) (V i) (W i)|) ^ 2 ≤
      (∑ i ∈ s, area (U i) (V i)) * ∑ i ∈ s, rowEnergy (U i) (V i) (W i) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s ?_ ?_ ?_
  · intro i _
    unfold area
    positivity
  · intro i _
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  · intro i hi
    have hm : (↑(V i).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hv i hi)).ne'
    rw [sq_abs, area, rowEnergy, mul_assoc, mul_div_cancel₀ _ hm]
    exact cs_one (U i) (fun p => ∑ m ∈ V i, W i p m)

/-- The actual area-weighted fourth statistic of B5 (12). -/
def fourthMean (s : Finset κ) (U : κ → Finset ι) (V : κ → Finset η)
    (W : κ → ι → η → ℝ) (C μ : ℝ) : ℝ :=
  (∑ i ∈ s, gram (U i) (V i) (W i) / area (U i) (V i)) /
    (C * μ ^ 4 * ∑ i ∈ s, area (U i) (V i))

/-- A finite version of B5 (13) at u = 153/20. The stated sieve,
volume, local-factor and error envelopes are external inputs.
The fourth-mean upper bound is the unproved arithmetic hypothesis.
All numerical rounding below goes outwards. -/
theorem fourth_bridge (s : Finset κ) (U : κ → Finset ι) (V : κ → Finset η)
    (W : κ → ι → η → ℝ) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 < area (U i) (V i))
    {S E H C μ : ℝ} (hH : 0 < H) (hμ : 0 < μ)
    (hC : 0 < C) (hCup : C ≤ 1010960 / 1000000)
    (hS : 415403 / 100000 * H ≤ S) (hE : E ≤ 1 / 100000 * H)
    (hT : μ * (∑ i ∈ s, area (U i) (V i)) ≤ 329517 / 100000 * H)
    (hQ : fourthMean s U V W C μ < 2498 / 1000) :
    8 / 100000 * H < S - (∑ i ∈ s, |mass (U i) (V i) (W i)|) - E := by
  let T := ∑ i ∈ s, area (U i) (V i)
  let Q := ∑ i ∈ s, gram (U i) (V i) (W i) / area (U i) (V i)
  let B := ∑ i ∈ s, |mass (U i) (V i) (W i)|
  have ht : 0 < T := sum_pos ha hs
  have hq : Q ≤ 2498 / 1000 * (C * μ ^ 4 * T) :=
    (div_lt_iff₀ (mul_pos (mul_pos hC (pow_pos hμ 4)) ht)).mp hQ |>.le
  have hnum : 2498 / 1000 * C ≤ (1260613 / 1000000 : ℝ) ^ 4 := by
    linarith only [hCup]
  have hcost : B ≤ 1260613 / 1000000 * (μ * T) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
    calc
      B ^ 4 ≤ T ^ 3 * Q := fourth_clamp s U V W ha
      _ ≤ T ^ 3 * (2498 / 1000 * (C * μ ^ 4 * T)) :=
        mul_le_mul_of_nonneg_left hq (pow_nonneg ht.le _)
      _ = (2498 / 1000 * C) * (μ * T) ^ 4 := by ring
      _ ≤ (1260613 / 1000000) ^ 4 * (μ * T) ^ 4 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (1260613 / 1000000 * (μ * T)) ^ 4 := (mul_pow _ _ _).symm
  change μ * T ≤ _ at hT
  change 8 / 100000 * H < S - B - E
  linarith only [hS, hE, hT, hH, hcost]

end SV90.Moment

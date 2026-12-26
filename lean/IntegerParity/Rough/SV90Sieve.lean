import IntegerParity.Rough.SV90LPF
import IntegerParity.Rough.SV90Bands
import IntegerParity.Rough.SV90Moment

/-!
SV-90. Finite, conditional bounds for the number of ordered prime pairs.
Every term in the sieve, the rectangle or row bill, and the leftover
mass has an explicit support. Analytic bounds on the sieve, the volume,
the leftover mass and the indicated moments are inputs, not conclusions.
-/

noncomputable section
open Finset
open scoped Classical

namespace SV90.Sieve

def ordered (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 + t.2 = N

def sieve (N : ℕ) : ℝ := ∑ b ∈ LPF.rough N, Bands.weight (N - b)

def genuine (N : ℕ) : Finset ℕ := (LPF.primes N).filter fun q => (N - q).Prime

def pairMass (N : ℕ) : ℝ := ∑ q ∈ genuine N, Bands.weight (N - q)

def cell (N : ℕ) (t : ℕ × ℕ) : ℝ := Bands.weight (N - t.1 * t.2)

/-- Proper prime powers in the prime-complement sum, plus every omitted
composite cell. The von Mangoldt function vanishes off prime powers. -/
def loss (N : ℕ) (covered : Finset (ℕ × ℕ)) : ℝ :=
  (∑ q ∈ (LPF.primes N).filter (fun q => ¬ (N - q).Prime), Bands.weight (N - q)) +
  ∑ t ∈ LPF.cells N \ covered, cell N t

/-- Exact budget with no assumption on the weights of omitted cells. -/
theorem budget {N : ℕ} {covered : Finset (ℕ × ℕ)} (h : covered ⊆ LPF.cells N) :
    pairMass N = sieve N - (∑ t ∈ covered, cell N t) - loss N covered := by
  have hcomp : (∑ t ∈ LPF.cells N \ covered, cell N t) + (∑ t ∈ covered, cell N t) =
      ∑ t ∈ LPF.cells N, cell N t := sum_sdiff h
  have hmain : (∑ q ∈ LPF.primes N, Bands.weight (N - q)) =
      sieve N - (∑ t ∈ LPF.cells N, cell N t) := LPF.weighted_decomposition N Bands.weight
  have hpr : pairMass N +
      (∑ q ∈ (LPF.primes N).filter (fun q => ¬ (N - q).Prime), Bands.weight (N - q)) =
      ∑ q ∈ LPF.primes N, Bands.weight (N - q) :=
    sum_filter_add_sum_filter_not (LPF.primes N) (fun q => (N - q).Prime)
      (fun q => Bands.weight (N - q))
  unfold loss
  linarith only [hcomp, hmain, hpr]

/-- Each retained genuine prime contributes at most log N and labels
a distinct ordered representation. -/
theorem mass_le_count {N : ℕ} (hN : 1 ≤ N) :
    pairMass N ≤ (ordered N).card * Real.log N := by
  have hinj : (genuine N).card ≤ (ordered N).card := by
    refine card_le_card_of_injOn (fun q => (N - q, q)) ?_ ?_
    · intro q hq
      obtain ⟨hp, hprime⟩ := mem_filter.mp hq
      obtain ⟨hqr, hqprime, _⟩ := mem_filter.mp hp
      have hlt := mem_range.mp hqr
      have hpos := hqprime.pos
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show N - q < N by omega), hqr⟩,
        hprime, hqprime, Nat.sub_add_cancel hlt.le⟩
    · intro p _ q _ h
      exact congrArg Prod.snd h
  calc
    pairMass N ≤ ∑ _q ∈ genuine N, Real.log N := by
      refine sum_le_sum ?_
      intro q hq
      have hp := (mem_filter.mp hq).2
      rw [Bands.weight, hp.minFac_eq, ite_eq_left hp.prime.isPrimePow]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (Nat.sub_le _ _))
    _ = (genuine N).card * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (ordered N).card * Real.log N :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hinj)
        (Real.log_nonneg (Nat.one_le_cast.mpr hN))

def good (N : ℕ) : Finset (ℕ × ℕ) :=
  (LPF.cells N).filter fun t => Nat.Coprime (N - t.1 * t.2) 30

private theorem row_cover (N : ℕ) :
    good N = (Bands.rows N).biUnion (fun p => ({p} : Finset ℕ) ×ˢ Bands.row N p) := by
  ext t
  obtain ⟨p, m⟩ := t
  constructor
  · intro h
    obtain ⟨hc, hadm⟩ := mem_filter.mp h
    obtain ⟨hr, hp, hz, hm, hmin, hprod⟩ := mem_filter.mp hc
    obtain ⟨hpN, hmN⟩ := mem_product.mp hr
    have hrow : m ∈ Bands.row N p :=
      mem_filter.mpr ⟨hmN, hm, hmin, hprod, hadm⟩
    have hsq : p ^ 2 < N := by
      rw [sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left p
        (hmin.trans (Nat.minFac_le (lt_trans Nat.zero_lt_one hm)))) hprod
    have hrows : p ∈ Bands.rows N :=
      mem_filter.mpr ⟨hpN, hp, hz, hsq, card_pos.mpr ⟨m, hrow⟩⟩
    exact mem_biUnion.mpr ⟨p, hrows, mem_product.mpr ⟨mem_singleton_self p, hrow⟩⟩
  · intro h
    obtain ⟨q, hq, hpm⟩ := mem_biUnion.mp h
    obtain ⟨hpq, hm⟩ := mem_product.mp hpm
    have he : p = q := mem_singleton.mp hpq
    subst q
    obtain ⟨hpN, hp, hz, _, _⟩ := mem_filter.mp hq
    obtain ⟨hmN, hm1, hmin, hprod, hadm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hpN, hmN⟩, hp, hz,
      hm1, hmin, hprod⟩, hadm⟩

/-- The full-row convention counts exactly the coprime composite cells,
including repeated prime factors, with empty rows removed. -/
theorem row_identity (N : ℕ) :
    pairMass N = sieve N - Bands.charge N (Bands.rows N) - loss N (good N) := by
  have hd : (Bands.rows N : Set ℕ).PairwiseDisjoint
      (fun p => ({p} : Finset ℕ) ×ˢ Bands.row N p) := by
    intro p _ q _ hne
    refine disjoint_left.mpr ?_
    intro t htp htq
    have hp := mem_singleton.mp (mem_product.mp htp).1
    have hq := mem_singleton.mp (mem_product.mp htq).1
    exact hne (hp.symm.trans hq)
  have he : (∑ t ∈ good N, cell N t) = Bands.charge N (Bands.rows N) := by
    rw [row_cover, sum_biUnion hd]
    refine sum_congr rfl ?_
    intro p _
    rw [sum_product, sum_singleton]
    rfl
  have hsub : good N ⊆ LPF.cells N := filter_subset _ _
  rw [budget hsub, he]

/-- Direct full-row second moment, with the actual number of ordered
prime pairs in the conclusion. -/
theorem direct_pairs {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 415403 / 100000 * H ≤ sieve N)
    (hE : loss N (good N) ≤ 1 / 100000 * H)
    (hT : μ * Bands.size N (Bands.rows N) ≤ 329517 / 100000 * H)
    (hK : Bands.K N (Bands.rows N) μ ≤ 15892 / 10000) :
    1 / 100000 * H < (ordered N).card * Real.log N := by
  apply lt_of_lt_of_le _ (mass_le_count hN)
  rw [row_identity]
  exact Bands.direct_second N hμ hH hS hE hT hK

/-- Separate square-root bounds on the mixed and semiprime rows. -/
theorem split_pairs {N : ℕ} (hN : 1 ≤ N) {μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 415403 / 100000 * H ≤ sieve N)
    (hE : loss N (good N) ≤ 1 / 100000 * H)
    (hT : μ * Bands.size N (Bands.rows N) ≤ 329517 / 100000 * H)
    (hV : μ * Bands.size N (Bands.high N) ≤ 69315 / 100000 * H)
    (hM : Bands.K N (Bands.mixed N) μ ≤ 5 / 4)
    (hP : Bands.K N (Bands.high N) μ ≤ 16 / 5) :
    49 / 10000 * H < (ordered N).card * Real.log N := by
  apply lt_of_lt_of_le _ (mass_le_count hN)
  rw [row_identity]
  exact Bands.split_second N hμ hH hS hE hT hV hM hP

/-- B5 (12) applied to the actual arithmetic rectangles. The coverage
and error hypotheses protect against moving mass to the omitted cells. -/
theorem fourth_pairs {N : ℕ} (hN : 1 ≤ N) {κ : Type*} (s : Finset κ)
    (U V : κ → Finset ℕ) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 < Moment.area (U i) (V i))
    (hd : (s : Set κ).PairwiseDisjoint (fun i => U i ×ˢ V i))
    (hsub : s.biUnion (fun i => U i ×ˢ V i) ⊆ LPF.cells N)
    {H C μ : ℝ} (hH : 0 < H) (hμ : 0 < μ)
    (hC : 0 < C) (hCup : C ≤ 1010960 / 1000000)
    (hS : 415403 / 100000 * H ≤ sieve N)
    (hE : loss N (s.biUnion (fun i => U i ×ˢ V i)) ≤ 1 / 100000 * H)
    (hT : μ * (∑ i ∈ s, Moment.area (U i) (V i)) ≤ 329517 / 100000 * H)
    (hQ : Moment.fourthMean s U V (fun _ p m => Bands.weight (N - p * m)) C μ <
      2498 / 1000) :
    8 / 100000 * H < (ordered N).card * Real.log N := by
  let W := fun (_ : κ) (p m : ℕ) => Bands.weight (N - p * m)
  have hb := Moment.fourth_bridge s U V W hs ha hH hμ hC hCup hS hE hT hQ
  have hbill : (∑ t ∈ s.biUnion (fun i => U i ×ˢ V i), cell N t) ≤
      ∑ i ∈ s, |Moment.mass (U i) (V i) (W i)| := by
    rw [sum_biUnion hd]
    refine sum_le_sum ?_
    intro i _
    rw [sum_product]
    exact le_abs_self (Moment.mass (U i) (V i) (W i))
  apply lt_of_lt_of_le _ (mass_le_count hN)
  rw [budget hsub]
  linarith only [hb, hbill]

end SV90.Sieve

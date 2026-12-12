import IntegerParity.Rough.FiniteLayers

open Finset

namespace FifthRoughLayers

noncomputable def positiveExcess {ι : Type*} (A b : ι → ℝ) (i : ι) : ℝ :=
  max 0 (A i - b i)

theorem positive_excess_energy {ι : Type*} (S : Finset ι) (A b w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    (∑ i ∈ S, positiveExcess A b i)^2 ≤
      (∑ i ∈ S, positiveExcess A b i ^ 2 / w i) * ∑ i ∈ S, w i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hw i hi).le
  · exact fun i hi => (hw i hi).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hw i hi).ne']

theorem fiber_discrepancy_budget {ι : Type*} (S : Finset ι) (A b w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) {E : ℝ} (hE : 0 ≤ E)
    (hVar : (∑ i ∈ S, positiveExcess A b i ^ 2 / w i) * (∑ i ∈ S, w i) ≤ E^2) :
    (∑ i ∈ S, A i) ≤ (∑ i ∈ S, b i) + E := by
  have h := (positive_excess_energy S A b w hw).trans hVar
  have hpos : 0 ≤ ∑ i ∈ S, positiveExcess A b i :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hsum : (∑ i ∈ S, positiveExcess A b i) ≤ E := by nlinarith
  calc
    _ ≤ ∑ i ∈ S, (b i + positiveExcess A b i) := by
      apply Finset.sum_le_sum
      intro i hi
      have := le_max_right (0:ℝ) (A i-b i)
      unfold positiveExcess
      linarith
    _ = (∑ i ∈ S, b i) + ∑ i ∈ S, positiveExcess A b i := Finset.sum_add_distrib
    _ ≤ _ := add_le_add_right hsum _

theorem frozen_point_of_fiber_energy {ι : Type*} (S : Finset ι) (A b w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (N : ℕ) {outside E : ℝ} (hE : 0 ≤ E)
    (hcover : ((layer (carrier N) N 3).card : ℝ) ≤ outside + ∑ i ∈ S, A i)
    (hmain : outside + (∑ i ∈ S, b i) + E ≤ 3/10*(carrier N).card)
    (hVar : (∑ i ∈ S, positiveExcess A b i ^ 2 / w i) * (∑ i ∈ S, w i) ≤ E^2) :
    10*((carrier N).filter (fun p => ArithmeticFunction.cardFactors (N-p)=3)).card ≤
      3*(carrier N).card := by
  have h := fiber_discrepancy_budget S A b w hw hE hVar
  have hz : (10:ℝ) * ((layer (carrier N) N 3).card:ℝ) ≤ 3*(carrier N).card := by linarith
  exact_mod_cast hz

def factorKey (N p : ℕ) : ℕ × ℕ :=
  let m := N-p
  (m.minFac, (m / m.minFac).minFac)

def fiberCount {ι : Type*} [DecidableEq ι] (N : ℕ) (bin : ℕ × ℕ → ι) (j : ι) : ℕ :=
  ((layer (carrier N) N 3).filter fun p => bin (factorKey N p) = j).card

def outsideCount {ι : Type*} [DecidableEq ι] (N : ℕ) (bin : ℕ × ℕ → ι) (B : Finset ι) : ℕ :=
  ((layer (carrier N) N 3).filter fun p => bin (factorKey N p) ∉ B).card

theorem exact_fiber_cover {ι : Type*} [DecidableEq ι] (N : ℕ)
    (bin : ℕ × ℕ → ι) (B : Finset ι) :
    outsideCount N bin B + (∑ j ∈ B, fiberCount N bin j) = (layer (carrier N) N 3).card := by
  let S := layer (carrier N) N 3
  let f := fun p => bin (factorKey N p)
  change (S.filter fun p => f p ∉ B).card + (∑ j ∈ B, (S.filter fun p => f p=j).card) = S.card
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hu : (S.filter fun p => f p ∉ B) ∪ (S.filter fun p => f p ∈ B) = S := by
    ext i; by_cases hi : f i ∈ B <;> simp [hi]
  have hd : Disjoint (S.filter fun p => f p ∉ B) (S.filter fun p => f p ∈ B) := by
    exact Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem frozen_point_of_binned_moment {ι : Type*} [DecidableEq ι]
    (N : ℕ) (bin : ℕ × ℕ → ι) (B : Finset ι) (b w : ι → ℝ)
    (hw : ∀ i ∈ B, 0 < w i) {E : ℝ} (hE : 0 ≤ E)
    (hmain : (outsideCount N bin B : ℝ) + (∑ i ∈ B, b i) + E ≤ 3/10*(carrier N).card)
    (hVar : (∑ i ∈ B, positiveExcess (fun j => fiberCount N bin j) b i ^ 2 / w i) *
      (∑ i ∈ B, w i) ≤ E^2) :
    10*((carrier N).filter (fun p => ArithmeticFunction.cardFactors (N-p)=3)).card ≤
      3*(carrier N).card := by
  apply frozen_point_of_fiber_energy B (fun j => (fiberCount N bin j : ℝ)) b w hw N hE _ hmain hVar
  exact_mod_cast (exact_fiber_cover N bin B).symm.le

theorem pooled_energy_le {ι : Type*} (S : Finset ι) (A b w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hs : S.Nonempty) :
    (max 0 ((∑ i ∈ S, A i) - ∑ i ∈ S, b i))^2 / (∑ i ∈ S, w i) ≤
      ∑ i ∈ S, positiveExcess A b i ^ 2 / w i := by
  have ht : 0 < ∑ i ∈ S, w i := Finset.sum_pos hw hs
  apply (div_le_iff₀ ht).2
  apply le_trans _ (positive_excess_energy S A b w hw)
  apply pow_le_pow_left₀ (le_max_left _ _) _ 2
  apply max_le (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => le_max_right _ _

theorem bernoulli_positive_excess {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1-μ)*(max 0 (0-μ))^2 + μ*(max 0 (1-μ))^2 = μ*(1-μ)^2 := by
  rw [max_eq_left (by linarith : 0-μ≤0), max_eq_right (by linarith : 0≤1-μ)]
  ring

#print axioms frozen_point_of_fiber_energy
#print axioms frozen_point_of_binned_moment
#print axioms pooled_energy_le
#print axioms bernoulli_positive_excess

end FifthRoughLayers

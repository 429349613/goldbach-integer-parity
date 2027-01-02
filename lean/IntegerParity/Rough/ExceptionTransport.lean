import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace RoughExceptionTransport

theorem defect_of_frozen_failure {T M : ℕ} (bad : 3*M < 10*T) :
    M < 5*(4*T-M) := by omega

theorem jump_energy {ι : Type*} [DecidableEq ι] (S U : Finset ι) (hS : S ⊆ U)
    (F : ι → ℝ) (u : ι) (hzero : ∀ v ∈ S, F v = 0) :
    (S.card:ℝ) * (F u)^2 ≤ ∑ v ∈ U, (F u - F v)^2 := by
  calc
    _ = ∑ _v ∈ S, (F u)^2 := by simp
    _ = ∑ v ∈ S, (F u - F v)^2 := by
      apply sum_congr rfl
      intro v hv
      rw [hzero v hv,sub_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)

theorem permitted_shifts {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (H E : Finset β) (ov : β → Finset α) (A B : ℕ)
    (hE : E.card ≤ 2)
    (hcover : L ⊆ H.biUnion ov)
    (hex : ∀ t ∈ H ∩ E, (ov t).card ≤ A)
    (hgen : ∀ t ∈ H \ E, (ov t).card ≤ B) :
    L.card ≤ 2*A + H.card*B := by
  have hf : ∀ t ∈ H, (ov t).card ≤ if t ∈ E then A else B := by
    intro t ht
    by_cases he : t ∈ E
    · simpa [he] using hex t (mem_inter.mpr ⟨ht,he⟩)
    · simpa [he] using hgen t (mem_sdiff.mpr ⟨ht,he⟩)
  calc
    L.card ≤ (H.biUnion ov).card := card_le_card hcover
    _ ≤ ∑ t ∈ H, (ov t).card := card_biUnion_le
    _ ≤ ∑ t ∈ H, if t ∈ E then A else B := sum_le_sum hf
    _ = (H.filter (· ∈ E)).card*A + (H.filter (· ∉ E)).card*B := by
      rw [sum_ite]
      simp
    _ ≤ _ := by
      have h1 : H.filter (· ∈ E) ⊆ E := fun _ hi => (mem_filter.mp hi).2
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ((card_le_card h1).trans hE))
        (Nat.mul_le_mul_right _ (card_filter_le _ _))

theorem many_bad_rows {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b w : ι → ℝ) (C η U gap : ℝ) (hη : 0 ≤ η)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hcap : ∀ i ∈ S, a i ≤ C*w i) (hU : ∑ i ∈ S, w i ≤ U)
    (htot : (∑ i ∈ S, b i)+gap ≤ ∑ i ∈ S, a i) :
    gap - η*U ≤ C * ∑ i ∈ S.filter (fun i => b i + η*w i < a i), w i := by
  classical
  let B := S.filter fun i => b i + η*w i < a i
  have hs (i) (hi : i ∈ S) :
      a i ≤ b i + η*w i + (if i ∈ B then C*w i else 0) := by
    by_cases h : i ∈ B
    · rw [ite_eq_left h]
      exact (hcap _ hi).trans (by linarith [hb _ hi,mul_nonneg hη (hw _ hi)])
    · rw [ite_eq_right h, add_zero]
      have hn : ¬ b i + η*w i < a i := fun hh => h (mem_filter.mpr ⟨hi,hh⟩)
      exact le_of_not_gt hn
  have hsum := sum_le_sum hs
  have hBI : S.filter (· ∈ B) = B :=
    by
      ext i
      simp [B]
  have hBsum : (∑ i ∈ S, if i ∈ B then C*w i else 0) = C * ∑ i ∈ B, w i := by
    rw [←sum_filter, hBI, mul_sum]
  rw [sum_add_distrib,sum_add_distrib, ←mul_sum, hBsum] at hsum
  have hηU := mul_le_mul_of_nonneg_left hU hη
  change gap - η*U ≤ C * ∑ i ∈ B,w i
  linarith

theorem many_pair_boxes {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (h area : ι → ℝ) (num : ι → ℕ) (L D V γ : ℝ)
    (hL : 0 < L) (hD : 0 < D) (hV : 0 < V) (hγ : 0 < γ)
    (htot : γ ≤ ∑ i ∈ J, h i) (hcount : (J.card:ℝ) ≤ D*L)
    (hcap : ∀ i ∈ J, h i ≤ V/L)
    (hrel : ∀ i ∈ J, h i * area i ≤ (num i:ℝ))
    (harea : ∀ i ∈ J, 0 ≤ area i) :
    ∃ bright : Finset ι, bright ⊆ J ∧
      γ*L/(2*V) ≤ (bright.card:ℝ) ∧
      ∀ i ∈ bright, γ/(2*D*L) * area i ≤ (num i:ℝ) := by
  classical
  let τ := γ/(2*D*L)
  let bright := J.filter (fun i => τ < h i)
  have htotal : (∑ i ∈ J, (0:ℝ))+γ ≤ ∑ i ∈ J,h i := by simpa using htot
  have hh := many_bad_rows J h (fun _ => 0) (fun _ => 1) (V/L) τ (D*L) γ
    (by dsimp [τ]; positivity) (by simp) (by simp) (by simpa using hcap)
    (by simpa using hcount) htotal
  have hprod : τ*(D*L)=γ/2 := by dsimp [τ]; field_simp
  rw [hprod] at hh
  have hbound : γ-γ/2 ≤ (V/L)*(bright.card:ℝ) := by simpa [bright] using hh
  refine ⟨bright,filter_subset _ _,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*V)).2
    have hd : γ/2 ≤ (bright.card:ℝ)*V/L := by
      calc
        _ = γ-γ/2 := by ring
        _ ≤ _ := hbound
        _ = _ := by ring
    have hn := (le_div_iff₀ hL).mp hd
    linarith
  · intro i hi
    have hs := mem_filter.mp hi
    exact (mul_le_mul_of_nonneg_right (le_of_lt hs.2) (harea _ hs.1)).trans (hrel _ hs.1)

end RoughExceptionTransport
#print axioms RoughExceptionTransport.many_pair_boxes
#print axioms RoughExceptionTransport.permitted_shifts

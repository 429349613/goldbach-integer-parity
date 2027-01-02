import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

open Finset

namespace FineGrid

theorem icl_trapezoid {f : ℕ → ℤ} {a b C : ℕ} (_ha : a≤b)
    (h : ∀ j∈Icc a b, f j+f (a+b-j) ≤ 2*(C:ℤ)) :
    ∑ j∈Icc a b,f j ≤ ((b+1-a:ℕ):ℤ)*(C:ℤ) := by
  have href : (∑ j∈Icc a b,f (a+b-j)) = ∑ j∈Icc a b,f j := by
    apply sum_bij (fun j _ => a+b-j)
    · intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro j hj k hk hjk
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      change a+b-j = a+b-k at hjk
      omega
    · intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      exact ⟨a+b-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro _ _
      rfl
  have hp := Finset.sum_le_sum h
  rw [sum_add_distrib,href,sum_const,Nat.card_Icc,nsmul_eq_mul] at hp
  linarith

theorem sum_Icc_blocks256 {M : Type*} [AddCommMonoid M] (f : ℕ→M) (i u : ℕ) :
    (∑ j∈Icc i u,f j) =
    ∑ k∈range ((u-i)/256+1), ∑ j∈Icc (i+256*k) (min u (i+256*k+255)), f j := by
  let b := fun j : ℕ => (j-i)/256
  have hm : Set.MapsTo b (Icc i u:Set ℕ) (range ((u-i)/256+1):Set ℕ) := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    apply mem_range.mpr
    dsimp [b]; omega
  rw [←sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun k _ => ?_
  have he : (Icc i u).filter (fun j => b j=k) = Icc (i+256*k) (min u (i+256*k+255)) := by
    ext j
    simp only [mem_filter,mem_Icc,le_min_iff,b]
    omega
  rw [he]

end FineGrid

#print axioms FineGrid.icl_trapezoid
#print axioms FineGrid.sum_Icc_blocks256

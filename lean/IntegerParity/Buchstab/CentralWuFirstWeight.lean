import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped BigOperators

namespace RoughFifthCentralWu

def clean (A z m : ℕ) : Prop :=
  ∀ q, q.Prime → q.Coprime A → q ∣ m → z ≤ q

def marks (A z y m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q => q.Coprime A ∧ z ≤ q ∧ q < y

noncomputable def switched (A z y m : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  let W := marks A z y m
  exact (W ×ˢ (W ×ˢ W)).filter fun v =>
    v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧
    ∀ q, q.Prime → q.Coprime A → q ∣ m → q < v.2.1 → q = v.1

theorem mark_card_le_two_add_switched {A z y m : ℕ} (hm : m ≠ 0)
    (hclean : clean A z m) :
    (marks A z y m).card ≤ 2 + (switched A z y m).card := by
  classical
  let W := marks A z y m
  change W.card ≤ _
  by_cases hW : W.Nonempty
  · let a := W.min' hW
    have ha : a ∈ W := min'_mem W hW
    let V := W.erase a
    have hcardV : V.card + 1 = W.card := card_erase_add_one ha
    by_cases hV : V.Nonempty
    · let b := V.min' hV
      have hb : b ∈ V := min'_mem V hV
      obtain ⟨hba,hbW⟩ := mem_erase.mp hb
      have hab : a < b := lt_of_le_of_ne (min'_le _ b hbW) hba.symm
      let J := V.erase b
      have hcardJ : J.card + 1 = V.card := card_erase_add_one hb
      have hsub : J.image (fun c => (a,b,c)) ⊆ switched A z y m := by
        intro v hv
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
        obtain ⟨hcb,hcV⟩ := mem_erase.mp hc
        have hbc : b < c := lt_of_le_of_ne (min'_le _ c hcV) hcb.symm
        refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr
          ⟨hbW,(mem_erase.mp hcV).2⟩⟩,hab,hbc,?_⟩
        intro q hp hcop hd hqb
        by_contra hqa
        have hby := (mem_filter.mp hbW).2.2.2
        have hqW : q ∈ W := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩,hcop,hclean q hp hcop hd,hqb.trans hby⟩
        have hqV : q ∈ V := mem_erase.mpr ⟨hqa,hqW⟩
        exact (not_lt_of_ge (min'_le _ q hqV)) hqb
      have hi : Function.Injective (fun c : ℕ => (a,b,c)) := by
        intro c d h
        exact congrArg (fun v : ℕ × ℕ × ℕ => v.2.2) h
      have hbound := card_le_card hsub
      rw [card_image_of_injective _ hi] at hbound
      omega
    · have hzero : V = ∅ := not_nonempty_iff_eq_empty.mp hV
      rw [hzero, card_empty] at hcardV
      omega
  · have hzero : W = ∅ := not_nonempty_iff_eq_empty.mp hW
    simp [hzero]

def centralPrimes (N d : ℕ) : Finset ℕ :=
  (Icc (N/3+1) ((2*N-1)/3)).filter fun p => p.Prime ∧ d ∣ N-p

theorem central_first_weight (N d z y : ℕ) (hzy : z ≤ y) :
    letI := Classical.propDecidable
    let P := centralPrimes N d
    2 * (P.filter (fun p => clean (d*N) y (N-p))).card +
        (∑ p ∈ P, if clean (d*N) z (N-p) then (marks (d*N) z y (N-p)).card else 0) ≤
      2 * (P.filter (fun p => clean (d*N) z (N-p))).card +
        ∑ p ∈ P, (switched (d*N) z y (N-p)).card := by
  classical
  dsimp only
  simp only [Finset.card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have hm : N-p ≠ 0 := by omega
  by_cases hy : clean (d*N) y (N-p)
  · have hz : clean (d*N) z (N-p) := fun q hq hc hd => hzy.trans (hy q hq hc hd)
    have he : marks (d*N) z y (N-p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hfac,hcop,_,hqy⟩ := mem_filter.mp hq
      obtain ⟨hqPrime,hd,_⟩ := Nat.mem_primeFactors.mp hfac
      exact (not_le_of_gt hqy) (hy q hqPrime hcop hd)
    simp [hy,hz,he]
  · by_cases hz : clean (d*N) z (N-p)
    · simpa [hy,hz] using mark_card_le_two_add_switched (y:=y) hm hz
    · simp [hy,hz]

#print axioms central_first_weight

noncomputable def leastMarks (A z y m : ℕ) : Finset ℕ := by
  classical
  exact (marks A z y m).filter fun r => clean A r m

theorem least_marks_zero_of_high {A z y m : ℕ} (hy : clean A y m) :
    leastMarks A z y m = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hW,_⟩ := mem_filter.mp hp
  obtain ⟨hfac,hc,_,hpY⟩ := mem_filter.mp hW
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hfac
  exact (not_le_of_gt hpY) (hy p hprime hc hd)

theorem least_marks_single {A z y m : ℕ} (hm : m ≠ 0) (hz : clean A z m)
    (hy : ¬clean A y m) : (leastMarks A z y m).card = 1 := by
  classical
  let W := marks A z y m
  have hn : W.Nonempty := by
    change ¬(∀ q, q.Prime → q.Coprime A → q ∣ m → y ≤ q) at hy
    push Not at hy
    obtain ⟨q,hp,hc,hd,hqy⟩ := hy
    exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩,hc,hz q hp hc hd,hqy⟩⟩
  let r := W.min' hn
  have hr := min'_mem W hn
  have hrc : clean A r m := by
    intro p hp hc hd
    by_contra! hpr
    have hy' := (mem_filter.mp hr).2.2.2
    have hpW : p ∈ W := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩,hc,hz p hp hc hd,hpr.trans hy'⟩
    exact (not_lt_of_ge (min'_le W p hpW)) hpr
  have heq : leastMarks A z y m = {r} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      obtain ⟨hpW,hpc⟩ := mem_filter.mp hp
      have hmin : r ≤ p := min'_le W p hpW
      obtain ⟨hfac,hcop,_⟩ := mem_filter.mp hr
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hfac
      exact (hpc r hprime hcop hd).antisymm hmin
    · rintro rfl
      exact mem_filter.mpr ⟨hr,hrc⟩
  simp [heq]

theorem central_outer_buchstab (N z y : ℕ) (hzy : z ≤ y) :
    letI := Classical.propDecidable
    let P := centralPrimes N 1
    (P.filter (fun p => clean N y (N-p))).card +
        (∑ p ∈ P, (leastMarks N z y (N-p)).card) =
      (P.filter (fun p => clean N z (N-p))).card := by
  classical
  dsimp only
  simp only [card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,hhi⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have hlo := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hm : N-p ≠ 0 := by omega
  by_cases hy : clean N y (N-p)
  · have hz : clean N z (N-p) := fun q hq hc hd => hzy.trans (hy q hq hc hd)
    simp [hy,hz,least_marks_zero_of_high hy]
  · by_cases hz : clean N z (N-p)
    · simp [hy,hz,least_marks_single hm hz hy]
    · have he : leastMarks N z y (N-p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨hrW,hrc⟩ := mem_filter.mp hr
        have hzr := (mem_filter.mp hrW).2.2.1
        exact hz (fun q hq hc hd => hzr.trans (hrc q hq hc hd))
      simp [hy,hz,he]

#print axioms central_outer_buchstab

end RoughFifthCentralWu

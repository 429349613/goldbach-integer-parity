import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
SV-90, W25-5, B1 and B4. The integer inequality N^20 ≤ p^153 encodes
the exact lower endpoint N^(1/7.65). Endpoints with p*m = N and b = 1
are excluded, while the square p = m is retained exactly once.
-/

open Finset

namespace SV90.LPF

def rough (N : ℕ) : Finset ℕ :=
  (range N).filter fun b => 1 < b ∧ N ^ 20 ≤ b.minFac ^ 153

def primes (N : ℕ) : Finset ℕ :=
  (range N).filter fun q => q.Prime ∧ N ^ 20 ≤ q ^ 153

def cells (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter fun t =>
    t.1.Prime ∧ N ^ 20 ≤ t.1 ^ 153 ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ t.1 * t.2 < N

private theorem product_min {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hmin : p ≤ m.minFac) : (p * m).minFac = p := by
  have hpm := Nat.mul_le_mul hp.two_le hm
  have hq := Nat.minFac_prime (show p * m ≠ 1 by omega)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)) ?_
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (p * m)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm.le
  · exact hmin.trans (Nat.minFac_le_of_dvd hq.two_le h)

/-- The product map is invertible on all composite cells, including repeated primes. -/
theorem recover_cell {N p m : ℕ} (h : (p, m) ∈ cells N) :
    ((p * m).minFac, p * m / (p * m).minFac) = (p, m) := by
  obtain ⟨hp, _, hm, hmin, _⟩ := (mem_filter.mp h).2
  rw [product_min hp hm hmin, Nat.mul_div_cancel_left _ hp.pos]

/-- The high band is supported entirely on semiprimes, with p² < N. -/
theorem high_band {N p m : ℕ} (h : (p, m) ∈ cells N) (hc : N ≤ p ^ 3) :
    m.Prime ∧ p ≤ m ∧ p ^ 2 < N := by
  obtain ⟨hp, _, hm, hmin, hpm⟩ := (mem_filter.mp h).2
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  have hle : p ≤ m := hmin.trans (Nat.minFac_le hm0)
  refine ⟨?_, hle, ?_⟩
  · by_contra hn
    have hsq : p ^ 2 ≤ m := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self hm0 hn)
    have hcube : p ^ 3 ≤ p * m := by
      calc
        p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hsq
    exact (not_lt_of_ge (hc.trans hcube)) hpm
  · rw [sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left p hle) hpm

/-- B1 (1), with no distributional inputs and an arbitrary additive weight. -/
theorem weighted_decomposition {A : Type*} [AddCommGroup A] (N : ℕ) (w : ℕ → A) :
    (∑ q ∈ primes N, w (N - q)) =
      (∑ b ∈ rough N, w (N - b)) - ∑ t ∈ cells N, w (N - t.1 * t.2) := by
  have hprime : (rough N).filter Nat.Prime = primes N := by
    ext q
    simp only [rough, primes, mem_filter]
    constructor
    · rintro ⟨⟨hN, _, hq⟩, hp⟩
      exact ⟨hN, hp, by rwa [hp.minFac_eq] at hq⟩
    · rintro ⟨hN, hp, hq⟩
      exact ⟨⟨hN, hp.one_lt, by rwa [hp.minFac_eq]⟩, hp⟩
  have hcomp : (∑ t ∈ cells N, w (N - t.1 * t.2)) =
      ∑ b ∈ (rough N).filter (fun b => ¬ b.Prime), w (N - b) := by
    refine sum_nbij' (fun t => t.1 * t.2) (fun b => (b.minFac, b / b.minFac))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨p, m⟩ h
      obtain ⟨hp, hz, hm, hmin, hpm⟩ := (mem_filter.mp h).2
      have hprod : 2 * 2 ≤ p * m := Nat.mul_le_mul hp.two_le hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpm, ?_, ?_⟩,
        Nat.not_prime_mul hp.ne_one (ne_of_gt hm)⟩
      · exact lt_of_lt_of_le (show 1 < 2 * 2 by decide) hprod
      · change N ^ 20 ≤ (p * m).minFac ^ 153
        rwa [product_min hp hm hmin]
    · intro b hb
      obtain ⟨hr, hnp⟩ := mem_filter.mp hb
      obtain ⟨hbN, hb1, hz⟩ := mem_filter.mp hr
      have hb0 : 0 < b := lt_trans Nat.zero_lt_one hb1
      have hlt := mem_range.mp hbN
      have hp := Nat.minFac_prime (ne_of_gt hb1)
      have hm : 1 < b / b.minFac := hp.one_lt.trans_le (Nat.minFac_le_div hb0 hnp)
      have he : b.minFac * (b / b.minFac) = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((Nat.minFac_le hb0).trans_lt hlt),
        mem_range.mpr ((Nat.div_le_self b b.minFac).trans_lt hlt)⟩,
        hp, hz, hm, ?_, he.trans_lt hlt⟩
      have hd : b / b.minFac ∣ b := ⟨b.minFac, by rw [mul_comm]; exact he.symm⟩
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt hm)).two_le
        (dvd_trans (Nat.minFac_dvd _) hd)
    · rintro ⟨p, m⟩ h
      exact recover_cell h
    · intro b _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd b)
  apply eq_sub_iff_add_eq.mpr
  rw [← hprime, hcomp]
  exact sum_filter_add_sum_filter_not (rough N) Nat.Prime (fun b => w (N - b))

end SV90.LPF

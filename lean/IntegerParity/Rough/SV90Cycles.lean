import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
SV-90, shifted-prime digraph, G1 and the finite part of G2.
Edges go from p to q when q divides N-p. A cycle is represented by its
vertex set, a minimal nonempty set closed under taking a successor.
Uniqueness of the outgoing edge makes cyclic rotations indistinguishable.
No prime-counting asymptotic is used.
-/

open Finset
open scoped Classical

namespace SV90.Graph

def vertices (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N < p ^ 2 ∧ ¬ p ∣ 2 * N

def adj (N p q : ℕ) : ℕ := if q ∣ N - p then 1 else 0

def reps (N : ℕ) : Finset (ℕ × ℕ) :=
  (vertices N ×ˢ vertices N).filter fun t => t.1 + t.2 = N

def upperEdges (N : ℕ) : Finset (ℕ × ℕ) :=
  (vertices N ×ˢ vertices N).filter fun t => t.2 ∣ N - t.1 ∧ N < 2 * t.2

private theorem vlt {N p : ℕ} (hp : p ∈ vertices N) : p < N :=
  mem_range.mp (mem_filter.mp hp).1

private theorem vprime {N p : ℕ} (hp : p ∈ vertices N) : p.Prime :=
  (mem_filter.mp hp).2.1

private theorem large_product {N p q : ℕ} (hp : p ∈ vertices N) (hq : q ∈ vertices N) :
    N < p * q := by
  rcases le_total p q with h | h
  · have hsq := (mem_filter.mp hp).2.2.1
    rw [sq] at hsq
    exact hsq.trans_le (Nat.mul_le_mul_left p h)
  · have hsq := (mem_filter.mp hq).2.2.1
    rw [sq] at hsq
    exact hsq.trans_le (Nat.mul_le_mul_right q h)

/-- Every vertex has outdegree at most one. -/
theorem unique_next {N p q r : ℕ} (hp : p ∈ vertices N) (hq : q ∈ vertices N)
    (hr : r ∈ vertices N) (he : q ∣ N - p) (hf : r ∣ N - p) : q = r := by
  by_contra hn
  have hd := ((Nat.coprime_primes (vprime hq) (vprime hr)).mpr hn).mul_dvd_of_dvd_of_dvd he hf
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (vlt hp)) hd
  have hgt := large_product hq hr
  omega

/-- The exclusion of prime divisors of 2N rules out self-loops. -/
theorem no_loop {N p : ℕ} (hp : p ∈ vertices N) : ¬ p ∣ N - p := by
  intro he
  have hd : p ∣ N := by
    have h := dvd_add he (dvd_refl p)
    rwa [Nat.sub_add_cancel (vlt hp).le] at h
  exact (mem_filter.mp hp).2.2.2 (dvd_mul_of_dvd_right hd 2)

/-- Reciprocal edges coincide exactly with the restricted Goldbach pairs. -/
theorem reciprocal {N p q : ℕ} (hp : p ∈ vertices N) (hq : q ∈ vertices N) :
    q ∣ N - p ∧ p ∣ N - q ↔ p + q = N := by
  constructor
  · rintro ⟨he, hf⟩
    have hn : p ≠ q := by
      intro e
      subst q
      exact no_loop hp he
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (vlt hp)) he
    have hdq : q ∣ N - p - q := Nat.dvd_sub he (dvd_refl q)
    have hdp : p ∣ N - p - q := by
      rw [show N - p - q = N - q - p by omega]
      exact Nat.dvd_sub hf (dvd_refl p)
    have hd := ((Nat.coprime_primes (vprime hp) (vprime hq)).mpr hn).mul_dvd_of_dvd_of_dvd hdp hdq
    have hgt := large_product hp hq
    have hlt := vlt hp
    by_contra hne
    have := Nat.le_of_dvd (show 0 < N - p - q by omega) hd
    omega
  · intro he
    rw [show N - p = q by omega, show N - q = p by omega]
    exact ⟨dvd_refl q, dvd_refl p⟩

/-- Trace of the square of the unweighted adjacency matrix. -/
theorem trace_two (N : ℕ) :
    (∑ p ∈ vertices N, ∑ q ∈ vertices N, adj N p q * adj N q p) = (reps N).card := by
  calc
    _ = ∑ t ∈ vertices N ×ˢ vertices N, if t.1 + t.2 = N then (1 : ℕ) else 0 := by
      rw [sum_product]
      refine sum_congr rfl ?_
      intro p hp
      refine sum_congr rfl ?_
      intro q hq
      change adj N p q * adj N q p = if p + q = N then 1 else 0
      simp only [← reciprocal hp hq]
      by_cases he : q ∣ N - p <;> by_cases hf : p ∣ N - q <;> simp [adj, he, hf]
    _ = (reps N).card := by simp [reps]

private theorem upper_edge {N p q : ℕ} (hp : p ∈ vertices N)
    (he : q ∣ N - p) (hu : N < 2 * q) : p + q = N := by
  obtain ⟨k, hk⟩ := he
  have hlt := vlt hp
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    omega
  have hk2 : k < 2 := by
    by_contra! h
    have hbig := Nat.mul_le_mul_left q h
    rw [Nat.mul_comm q 2] at hbig
    omega
  rw [show k = 1 by omega, mul_one] at hk
  omega

private theorem orientation {N p q : ℕ} (h : (p,q) ∈ reps N) :
    p + q = N ∧ p ≠ q ∧ (q,p) ∈ reps N := by
  obtain ⟨hmem, he⟩ := mem_filter.mp h
  obtain ⟨hp, hq⟩ := mem_product.mp hmem
  change p + q = N at he
  refine ⟨he, ?_, mem_filter.mpr ⟨mem_product.mpr ⟨hq, hp⟩, (Nat.add_comm q p).trans he⟩⟩
  intro e
  subst q
  exact no_loop hp (((reciprocal hp hp).mpr he).1)

/-- The right projection counts precisely one orientation per 2-cycle. -/
theorem right_projection (N : ℕ) : 2 * (upperEdges N).card = (reps N).card := by
  let P := fun t : ℕ × ℕ => N < 2 * t.2
  have hdef : upperEdges N = (reps N).filter P := by
    ext t
    obtain ⟨p, q⟩ := t
    simp only [upperEdges, reps, mem_filter, mem_product, P]
    constructor
    · rintro ⟨⟨hp, hq⟩, he, hu⟩
      exact ⟨⟨⟨hp, hq⟩, upper_edge hp he hu⟩, hu⟩
    · rintro ⟨⟨⟨hp, hq⟩, hsum⟩, hu⟩
      exact ⟨⟨hp, hq⟩, ((reciprocal hp hq).mpr hsum).1, hu⟩
  have hswap : ((reps N).filter P).card = ((reps N).filter (fun t => ¬ P t)).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨p, q⟩ h
      obtain ⟨hr, hu⟩ := mem_filter.mp h
      obtain ⟨he, _, hs⟩ := orientation hr
      refine mem_filter.mpr ⟨hs, ?_⟩
      change N < 2 * q at hu
      change ¬ N < 2 * p
      omega
    · rintro ⟨p, q⟩ h
      obtain ⟨hr, hu⟩ := mem_filter.mp h
      obtain ⟨he, hn, hs⟩ := orientation hr
      refine mem_filter.mpr ⟨hs, ?_⟩
      change ¬ N < 2 * q at hu
      change N < 2 * p
      omega
  rw [hdef]
  have ht := card_filter_add_card_filter_not (s := reps N) P
  omega

/-- The minimal closed supports of cardinality r. -/
noncomputable def cycles (N r : ℕ) : Finset (Finset ℕ) :=
  ((vertices N).powersetCard r).filter fun C =>
    C.Nonempty ∧ (∀ p ∈ C, ∃ q ∈ C, q ∣ N - p) ∧
    ∀ D : Finset ℕ, D ⊆ C → D.Nonempty → (∀ p ∈ D, ∃ q ∈ D, q ∣ N - p) → D = C

private theorem underlying {N r : ℕ} {C : Finset ℕ} (h : C ∈ cycles N r) :
    C ⊆ vertices N ∧ C.card = r := mem_powersetCard.mp (mem_filter.mp h).1

/-- Different cycles share no vertex, even at different periods. -/
theorem cycle_disjoint {N r s : ℕ} {C D : Finset ℕ}
    (hc : C ∈ cycles N r) (hd : D ∈ cycles N s) (hne : C ≠ D) : Disjoint C D := by
  refine disjoint_left.mpr ?_
  intro x hxc hxd
  have hne' : (C ∩ D).Nonempty := ⟨x, mem_inter.mpr ⟨hxc, hxd⟩⟩
  have hclosed : ∀ p ∈ C ∩ D, ∃ q ∈ C ∩ D, q ∣ N - p := by
    intro p hp
    obtain ⟨hpc, hpd⟩ := mem_inter.mp hp
    obtain ⟨q, hq, he⟩ := (mem_filter.mp hc).2.2.1 p hpc
    obtain ⟨t, ht, hf⟩ := (mem_filter.mp hd).2.2.1 p hpd
    have eq := unique_next ((underlying hc).1 hpc) ((underlying hc).1 hq)
      ((underlying hd).1 ht) he hf
    subst t
    exact ⟨q, mem_inter.mpr ⟨hq, ht⟩, he⟩
  have ec := (mem_filter.mp hc).2.2.2 _ inter_subset_left hne' hclosed
  have ed := (mem_filter.mp hd).2.2.2 _ inter_subset_right hne' hclosed
  exact hne (ec.symm.trans ed)

private theorem predecessor {N r p : ℕ} {C : Finset ℕ}
    (hc : C ∈ cycles N r) (hp : p ∈ C) : ∃ q ∈ C, p ∣ N - q := by
  by_contra! h
  obtain ⟨q, hq, he⟩ := (mem_filter.mp hc).2.2.1 p hp
  have hqp : q ≠ p := by
    intro e
    subst q
    exact h p hp he
  have hne : (C.erase p).Nonempty := ⟨q, mem_erase.mpr ⟨hqp, hq⟩⟩
  have hclosed : ∀ x ∈ C.erase p, ∃ y ∈ C.erase p, y ∣ N - x := by
    intro x hx
    have hxc := (mem_erase.mp hx).2
    obtain ⟨y, hy, hf⟩ := (mem_filter.mp hc).2.2.1 x hxc
    refine ⟨y, mem_erase.mpr ⟨?_, hy⟩, hf⟩
    intro ey
    subst y
    exact h x hxc hf
  have eq := (mem_filter.mp hc).2.2.2 _ (erase_subset p C) hne hclosed
  exact notMem_erase p C (eq.symm ▸ hp)

private theorem not_pair {N r p q : ℕ} {C : Finset ℕ}
    (hc : C ∈ cycles N r) (hr : 3 ≤ r) (hp : p ∈ C) (hq : q ∈ C) : p + q ≠ N := by
  intro he
  have h := (reciprocal ((underlying hc).1 hp) ((underlying hc).1 hq)).mpr he
  have hsub : ({p, q} : Finset ℕ) ⊆ C := by
    intro x hx
    rcases mem_insert.mp hx with hxp | hxq
    · exact hxp.symm ▸ hp
    · exact (mem_singleton.mp hxq).symm ▸ hq
  have heq : ({p, q} : Finset ℕ) = C := by
    refine (mem_filter.mp hc).2.2.2 _ hsub (insert_nonempty p {q}) ?_
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨q, by simp, h.1⟩
    · exact ⟨p, by simp, h.2⟩
  have hcard := (underlying hc).2
  rw [← heq] at hcard
  have hbound := card_insert_le p ({q} : Finset ℕ)
  rw [card_singleton] at hbound
  omega

/-- On an even target, every vertex in a primitive cycle of length ≥ 3
is strictly below N/3. -/
theorem long_vertex {N r p : ℕ} {C : Finset ℕ} (hN : Even N)
    (hc : C ∈ cycles N r) (hr : 3 ≤ r) (hp : p ∈ C) : 3 * p < N := by
  obtain ⟨q, hq, k, hk⟩ := predecessor hc hp
  have hv := (underlying hc).1 hq
  have hqN := vlt hv
  have hpos := (vprime hv).pos
  have hq2 : q ≠ 2 := by
    intro h
    exact (mem_filter.mp hv).2.2.2 (h.symm ▸ dvd_mul_right 2 N)
  have hodd := (vprime hv).eq_two_or_odd.resolve_left hq2
  have hsum := not_pair hc hr hp hq
  obtain ⟨n, hn⟩ := hN
  have hk3 : 3 ≤ k := by
    by_contra! h
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [h0, mul_zero] at hk
      omega
    · rw [h1, mul_one] at hk
      omega
    · rw [h2, Nat.mul_comm p 2] at hk
      omega
  have hle := Nat.mul_le_mul_left p hk3
  rw [Nat.mul_comm p 3] at hle
  omega

/-- A finite packing bound on the number of primitive r-cycles. -/
theorem cycle_packing {N r : ℕ} (hN : Even N) (hr : 3 ≤ r) :
    r * (cycles N r).card ≤ ((vertices N).filter fun p => 3 * p < N).card := by
  have hd : (cycles N r : Set (Finset ℕ)).PairwiseDisjoint (fun C => C) := by
    intro C hc D hd hne
    exact cycle_disjoint hc hd hne
  have hsub : (cycles N r).biUnion (fun C => C) ⊆
      (vertices N).filter (fun p => 3 * p < N) := by
    intro p hp
    obtain ⟨C, hc, hpc⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(underlying hc).1 hpc, long_vertex hN hc hr hpc⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hd, sum_congr rfl (fun C hc => (underlying hc).2), sum_const,
    nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at hcard
  exact hcard

end SV90.Graph

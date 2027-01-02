import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace FifthRoughMobius

def cutoff (D u : ℕ) : ℤ := ∑ d ∈ u.divisors.filter (fun d => d ≤ D), moebius d

theorem prime_cutoff {D u : ℕ} (hu : u.Prime) (hD : 1 ≤ D) (hlt : D<u) :
    cutoff D u = 1 := by
  have hset : u.divisors.filter (fun d => d ≤ D) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨hd,hle⟩
      rcases (Nat.dvd_prime hu).mp hd.1 with h|h <;> omega
    · rintro rfl
      exact ⟨⟨one_dvd _, hu.ne_zero⟩, hD⟩
  simp [cutoff,hset]

theorem semiprime_cutoff {D s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hD : 1 ≤ D) (hlarge : D<t) :
    cutoff D (s*t) = if D<s then 1 else 0 := by
  have hset : (s*t).divisors.filter (fun d => d ≤ D) = ({1,s} : Finset ℕ).filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert,mem_singleton]
    constructor
    · rintro ⟨hd,hdD⟩
      have hdpos := Nat.pos_of_dvd_of_pos hd.1 (Nat.mul_pos hs.pos ht.pos)
      have hcop := (ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdpos (hdD.trans_lt hlarge))).symm
      exact ⟨(Nat.dvd_prime hs).mp (hcop.dvd_of_dvd_mul_right hd.1),hdD⟩
    · rintro ⟨rfl|rfl,h⟩
      · exact ⟨⟨one_dvd _,mul_ne_zero hs.ne_zero ht.ne_zero⟩,h⟩
      · exact ⟨⟨dvd_mul_right _ _,mul_ne_zero hs.ne_zero ht.ne_zero⟩,h⟩
  rw [cutoff,hset]
  by_cases small : D<s
  · have hf : ({s}:Finset ℕ).filter (fun d => d ≤ D) = ∅ := by ext d; simp; omega
    simp [Finset.filter_insert, hD, small, hf]
  · have hf : ({s}:Finset ℕ).filter (fun d => d ≤ D) = {s} := by ext d; simp; omega
    simp [Finset.filter_insert, hD, small, hf, hs.ne_one.symm, moebius_apply_prime hs]

theorem cutoff_sum {ι : Type*} (S : Finset ι) (u D : ι → ℕ)
    (hD : ∀ p∈S, 1 ≤ D p)
    (htype : ∀ p∈S, ((u p).Prime ∧ D p < u p) ∨
      ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≤ t ∧ u p=s*t ∧ D p < t) :
    ∑ p ∈ S, cutoff (D p) (u p) =
      ((S.filter (fun p => (u p).Prime)).card:ℤ) +
      (S.filter (fun p => ¬(u p).Prime ∧ D p < (u p).minFac)).card := by
  have hpt (p : ι) (hp : p∈S) : cutoff (D p) (u p) =
      (if (u p).Prime then 1 else 0) +
      (if ¬(u p).Prime ∧ D p < (u p).minFac then 1 else 0) := by
    obtain ⟨hpr,hlt⟩|⟨s,t,hs,ht,hst,hprod,hlt⟩ := htype p hp
    · simp [prime_cutoff hpr (hD p hp) hlt,hpr]
    · have hn : ¬(s*t).Prime := Nat.not_prime_mul hs.ne_one ht.ne_one
      have hmin : (s*t).minFac=s := by
        have hsprod := Nat.mul_le_mul hs.two_le ht.two_le
        have hminp := Nat.minFac_prime (show s*t≠1 by omega)
        have hle : (s*t).minFac ≤ s := Nat.minFac_le_of_dvd hs.two_le (dvd_mul_right _ _)
        rcases hminp.dvd_mul.mp (Nat.minFac_dvd (s*t)) with h|h
        · exact (Nat.prime_dvd_prime_iff_eq hminp hs).mp h
        · have := (Nat.prime_dvd_prime_iff_eq hminp ht).mp h
          omega
      rw [hprod,semiprime_cutoff hs ht (hD p hp) hlt,hmin]
      simp [hn]
  simpa [Finset.sum_add_distrib,Finset.sum_boole] using (sum_congr (s₂:=S) rfl hpt)

theorem exact_triple_count {ι : Type*} (S : Finset ι) (u D : ι → ℕ)
    (hD : ∀ p∈S, 1 ≤ D p)
    (htype : ∀ p∈S, ((u p).Prime ∧ D p < u p) ∨
      ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≤ t ∧ u p=s*t ∧ D p < t) :
    ((S.filter (fun p => ¬(u p).Prime)).card:ℤ) =
      S.card - (∑ p ∈ S, cutoff (D p) (u p)) +
      (S.filter (fun p => ¬(u p).Prime ∧ D p < (u p).minFac)).card := by
  have hb := cutoff_sum S u D hD htype
  have hsplit := card_filter_add_card_filter_not (fun p => (u p).Prime) (s:=S)
  omega

end FifthRoughMobius

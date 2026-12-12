import IntegerParity.Rough.FiniteLayers

open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace FifthRoughLayers

def largestPrime (m : ℕ) := if h : m.primeFactors.Nonempty then m.primeFactors.max' h else 1

private theorem min_mem {m : ℕ} (hm : 1 < m) : m.minFac ∈ m.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩

private theorem max_mem {m : ℕ} (hm : 1 < m) : largestPrime m ∈ m.primeFactors := by
  have h : m.primeFactors.Nonempty := ⟨m.minFac,min_mem hm⟩
  simpa [largestPrime,h] using m.primeFactors.max'_mem h

theorem two_occupied_iff {m : ℕ} (hm : 1 < m) (h2 : cardFactors m=2)
    (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (hW : admissible W) :
    (bandPrimes W m).Nonempty ↔ W m m.minFac := by
  refine ⟨?_,fun h => ⟨_,mem_filter.mpr ⟨min_mem hm,h⟩⟩⟩
  rintro ⟨r,hr⟩
  obtain ⟨hrm,hw⟩ := mem_filter.mp hr
  obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hrm
  obtain ⟨htp,hrs⟩ := band_semiprime_lower_factor hm hrp hd h2 (hW m r hw).2
  have hdmin := Nat.minFac_dvd m
  have hmin := Nat.minFac_prime (show m≠1 by omega)
  have hmul : m.minFac ∣ r*(m/r) := by
    simpa only [Nat.mul_div_cancel' hd] using hdmin
  obtain h|h := hmin.dvd_mul.mp hmul
  · have he := (Nat.prime_dvd_prime_iff_eq hmin hrp).mp h
    simpa only [he] using hw
  · have he := (Nat.prime_dvd_prime_iff_eq hmin htp).mp h
    have hu := Nat.minFac_le_of_dvd hrp.two_le hd
    omega

theorem three_occupied_iff {m : ℕ} (hm : 1 < m) (hrough : m < m.minFac^5) (h3 : cardFactors m=3)
    (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (hW : admissible W) :
    (bandPrimes W m).Nonempty ↔ W m (largestPrime m) := by
  refine ⟨?_,fun h => ⟨_,mem_filter.mpr ⟨max_mem hm,h⟩⟩⟩
  rintro ⟨r,hr⟩
  obtain ⟨hrm,hw⟩ := mem_filter.mp hr
  obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hrm
  have hmax := max_mem hm
  obtain ⟨hsp,hsd,_⟩ := Nat.mem_primeFactors.mp hmax
  have hmul : largestPrime m ∣ r*(m/r) := by
    simpa only [Nat.mul_div_cancel' hd] using hsd
  obtain h|h := hsp.dvd_mul.mp hmul
  · have he := (Nat.prime_dvd_prime_iff_eq hsp hrp).mp h
    simpa only [he] using hw
  · have hlt := band_triple_largest_factor hm hrp hd hrough h3 (hW m r hw).1 _ hsp h
    have hler : r ≤ largestPrime m := by
      rw [largestPrime, dite_eq_left (show m.primeFactors.Nonempty from ⟨r,hrm⟩)]
      exact Finset.le_max' _ _ hrm
    omega

theorem marked_count {N : ℕ} {S : Finset ℕ} (hS : S ⊆ carrier N)
    (W : ℕ → ℕ → Prop) [∀ m r, Decidable (W m r)] (hW : admissible W) :
    ∑ p ∈ S, (bandPrimes W (N-p)).card =
      (S.filter (fun p => cardFactors (N-p)=2 ∧ W (N-p) (N-p).minFac)).card +
      (S.filter (fun p => cardFactors (N-p)=3 ∧ W (N-p) (largestPrime (N-p)))).card := by
  rw [band_sum_exact hS W hW]
  congr 1 <;> apply congrArg Finset.card <;> ext p <;> simp only [occupied,mem_filter]
  · exact and_congr_right fun hp => and_congr_right fun h2 =>
      two_occupied_iff (rough_of_mem (hS hp)).1 h2 W hW
  · exact and_congr_right fun hp => and_congr_right fun h3 =>
      three_occupied_iff (rough_of_mem (hS hp)).1 (rough_of_mem (hS hp)).2 h3 W hW

end FifthRoughLayers

import IntegerParity.Rough.FrozenMinimumFiber

open Finset ArithmeticFunction FifthRoughMobius
open scoped BigOperators Classical
namespace FifthRoughLayers

theorem cutoff_range {u : ℕ} (hu : u≠0) (D : ℕ) :
    cutoff D u = ∑ d ∈ Icc 1 D, if d ∣ u then moebius d else 0 := by
  have hset : u.divisors.filter (fun d => d ≤ D) = (Icc 1 D).filter (fun d => d ∣ u) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hcap⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hu),hcap⟩,hd⟩
    · rintro ⟨⟨_,hd⟩,hdv⟩; exact ⟨⟨hdv,hu⟩,hd⟩
  rw [cutoff,hset,Finset.sum_filter]

theorem cutoff_progressions {N r : ℕ} (D : ℕ) {S : Finset ℕ}
    (hS : S ⊆ completeFiber N r) :
    ∑ p ∈ S, cutoff D (cofactor r (N-p)) =
      ∑ d ∈ Icc 1 D, moebius d * ((S.filter (fun p => p ≡ N [MOD r*d])).card:ℤ) := by
  have hinner (p : ℕ) (hp : p∈S) : cutoff D (cofactor r (N-p)) =
      ∑ d ∈ Icc 1 D, if p ≡ N [MOD r*d] then moebius d else 0 := by
    obtain ⟨hpC,hr,_⟩ := mem_filter.mp (hS hp)
    have hm := (rough_of_mem hpC).1
    have hd : r ∣ N-p := hr ▸ Nat.minFac_dvd (N-p)
    have he : r*cofactor r (N-p)=N-p := Nat.mul_div_cancel' hd
    have hupos : cofactor r (N-p)≠0 := by intro h; rw [h,mul_zero] at he; omega
    rw [cutoff_range hupos]
    apply sum_congr rfl
    intro d _
    have hpn := (mem_range.mp (mem_filter.mp hpC).1).le
    simp only [cofactor,Nat.dvd_div_iff_mul_dvd hd,Nat.modEq_iff_dvd' hpn]
  calc
    _ = ∑ p ∈ S, ∑ d ∈ Icc 1 D, if p ≡ N [MOD r*d] then moebius d else 0 := sum_congr rfl hinner
    _ = ∑ d ∈ Icc 1 D, ∑ p ∈ S, if p ≡ N [MOD r*d] then moebius d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter]
      simp [mul_comm]

theorem whole_fiber_progressions (N r D : ℕ) (hD : 1 ≤ D) (hr4 : N ≤ r^4)
    (hcut : 3*r*D^2 ≤ N) :
    let S := completeFiber N r
    ((layer S N 3).card:ℤ) = S.card -
      (∑ d ∈ Icc 1 D, moebius d * ((S.filter (fun p => p ≡ N [MOD r*d])).card:ℤ)) +
      (S.filter (fun p => ¬(cofactor r (N-p)).Prime ∧ D < (cofactor r (N-p)).minFac)).card := by
  have h := whole_fiber_balance N r D hD hr4 hcut
  dsimp only at h ⊢
  rwa [cutoff_progressions D (Finset.Subset.rfl (s:=completeFiber N r))] at h

def siftedPrimeAP (N r d : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    p ≡ N [MOD r*d] ∧ ∀ s ∈ range r, s.Prime → ¬ p ≡ N [MOD s])

theorem counted_progressions_eq_sieve {N r : ℕ} (hrp : r.Prime) (hR : 3*r ≤ N)
    (hrough : N < r^5) (d : ℕ) :
    (completeFiber N r).filter (fun p => p ≡ N [MOD r*d]) = siftedPrimeAP N r d := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpF,hd⟩ := mem_filter.mp hp
    obtain ⟨hpC,hmin,_⟩ := mem_filter.mp hpF
    obtain ⟨hpN,hpp,h1,h2,_,_⟩ := mem_filter.mp hpC
    have hpN' := (mem_range.mp hpN).le
    refine mem_filter.mpr ⟨hpN,hpp,h1,h2,hd,?_⟩
    intro s hs hsp hm
    have hsm := (Nat.modEq_iff_dvd' hpN').mp hm
    have hle := Nat.minFac_le_of_dvd hsp.two_le hsm
    have hsr := mem_range.mp hs
    omega
  · intro hp
    obtain ⟨hpN,hpp,h1,h2,hd,hsift⟩ := mem_filter.mp hp
    have hpn := (mem_range.mp hpN).le
    have hdiv := (Nat.modEq_iff_dvd' hpn).mp hd
    have hrm := dvd_trans (dvd_mul_right r d) hdiv
    have hm : r < N-p := by omega
    have hm2 : 1 < N-p := hrp.one_lt.trans hm
    have mp := Nat.minFac_prime (show N-p≠1 by omega)
    have hmin : (N-p).minFac=r := by
      refine le_antisymm (Nat.minFac_le_of_dvd hrp.two_le hrm) (le_of_not_gt ?_)
      intro hsmall
      exact hsift _ (mem_range.mpr hsmall) mp ((Nat.modEq_iff_dvd' hpn).mpr (Nat.minFac_dvd _))
    have hnp : ¬(N-p).Prime := fun h => by have := h.minFac_eq; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpN,hpp,h1,h2,hm2,hmin ▸ hrough⟩,hmin,hnp⟩,hd⟩

theorem prime_and_tail {N r D : ℕ} (hD : 1 ≤ D) (hr4 : N ≤ r^4) (hcut : 3*r*D^2 ≤ N)
    (hrp : r.Prime) (hR : 3*r ≤ N) :
    let S := completeFiber N r
    (layer S N 3).card = (∑ s ∈ (Icc r D).filter Nat.Prime, (siftedPrimeAP N r s).card) +
      (S.filter (fun p => ¬(cofactor r (N-p)).Prime ∧ D < (cofactor r (N-p)).minFac)).card := by
  let S := completeFiber N r
  let A (d : ℕ) := S.filter (fun p => p ≡ N [MOD r*d])
  have hD2 : D<r^2 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    have hr := hrp.two_le
    have hu : r^4 ≤ D^2 := by nlinarith only [hsq]
    have hh := Nat.mul_le_mul (show 2 ≤ 3*r by omega) hu
    have hp := pow_pos (n:=4) hrp.pos
    omega
  have rough : N<r^5 := hr4.trans_lt (Nat.pow_lt_pow_right hrp.one_lt (by decide))
  have hz (d : ℕ) (hd : d∈Icc 1 D) (hd1 : d≠1) (hout : ¬(r≤d ∧ d.Prime)) : A d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpF,hcong⟩ := mem_filter.mp hp
    obtain ⟨hpC,hmin,_⟩ := mem_filter.mp hpF
    have hpn := (mem_range.mp (mem_filter.mp hpC).1).le
    have hdv := dvd_trans (dvd_mul_left d r) ((Nat.modEq_iff_dvd' hpn).mp hcong)
    obtain ⟨hdpos,hdl⟩ := mem_Icc.mp hd
    have hdlower := Nat.minFac_le_of_dvd (show 2≤d by omega) hdv
    have hrle : r≤d := hmin ▸ hdlower
    have hnp : ¬d.Prime := fun hp => hout ⟨hrle,hp⟩
    have hΩ := cardFactors_pos_iff_one_lt.mpr (show 1<d by omega)
    have hΩ1 : cardFactors d≠1 := fun h => hnp (cardFactors_eq_one_iff_prime.mp h)
    have hb := pow_cardFactors_le r (cardFactors d) d (by omega) rfl
      (fun q hq hdiv => hmin ▸ Nat.minFac_le_of_dvd hq.two_le (dvd_trans hdiv hdv))
    have h2 := Nat.pow_le_pow_right hrp.pos (show 2≤cardFactors d by omega)
    omega
  have hA1 : A 1=S := by
    apply filter_eq_self.mpr
    intro p hp
    obtain ⟨hpC,hmin,_⟩ := mem_filter.mp hp
    have hpn := (mem_range.mp (mem_filter.mp hpC).1).le
    rw [mul_one, Nat.modEq_iff_dvd' hpn, ←hmin]
    exact Nat.minFac_dvd _
  have hacc : ∑ d ∈ Icc 1 D, moebius d * ((A d).card:ℤ) =
      S.card - ∑ d ∈ (Icc r D).filter Nat.Prime, ((A d).card:ℤ) := by
    have haux (d : ℕ) (hd : d∈Icc 1 D) : moebius d * ((A d).card:ℤ) =
        (if d=1 then (S.card:ℤ) else 0) - (if r≤d ∧ d.Prime then ((A d).card:ℤ) else 0) := by
      by_cases hone : d=1
      · subst d; simp [hA1, Nat.not_prime_one]
      · by_cases hg : r≤d ∧ d.Prime
        · simp [moebius_apply_prime hg.2,hone,hg]
        · simp [hz d hd hone hg,hone,hg]
    rw [sum_congr rfl haux, sum_sub_distrib, ← sum_filter]
    have hI : (Icc 1 D).filter (fun d => r≤d ∧ d.Prime) = (Icc r D).filter Nat.Prime := by
      ext d
      simp only [mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨_,hd⟩,hr,hp⟩; exact ⟨⟨hr,hd⟩,hp⟩
      · rintro ⟨⟨hr,hd⟩,hp⟩; exact ⟨⟨hp.one_lt.le,hd⟩,hr,hp⟩
    rw [← sum_filter, hI]
    have hsing : (Icc 1 D).filter (fun d => d=1) = {1} := by
      ext x; simp only [mem_filter,mem_Icc,mem_singleton]; omega
    simp [hsing]
  have hroot := whole_fiber_progressions N r D hD hr4 hcut
  dsimp only at hroot
  change ((layer S N 3).card:ℤ) = S.card - (∑ d ∈ Icc 1 D, moebius d * ((A d).card:ℤ)) + _ at hroot
  rw [hacc] at hroot
  simp only [sub_sub_cancel] at hroot
  have hsame (d : ℕ) : A d=siftedPrimeAP N r d := counted_progressions_eq_sieve hrp hR rough d
  simp_rw [hsame] at hroot
  exact_mod_cast hroot

end FifthRoughLayers

import IntegerParity.Rough.FiniteLayers
import IntegerParity.Rough.CofactorMobius

open Finset ArithmeticFunction FifthRoughMobius
open scoped BigOperators Classical
namespace FifthRoughLayers

def cofactor (r m : ℕ) := m/r

def minimumFiber (N r D : ℕ) := (carrier N).filter (fun p =>
  (N-p).minFac = r ∧ ¬(N-p).Prime ∧
  let u := cofactor r (N-p)
  if u.Prime then D < u else D < u/u.minFac)

private theorem cofactor_structure {m r : ℕ} (hm : 1 < m) (hr : m.minFac=r)
    (hc : ¬m.Prime) (hr4 : m < r^4) :
    (cofactor r m).Prime ∨
      ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≤ t ∧ cofactor r m=s*t ∧
        (cofactor r m).minFac=s ∧ cofactor r m / (cofactor r m).minFac=t := by
  let u := cofactor r m
  have hrp : r.Prime := hr ▸ Nat.minFac_prime (show m≠1 by omega)
  have rd : r ∣ m := hr ▸ Nat.minFac_dvd m
  have he : r*u=m := Nat.mul_div_cancel' rd
  have hu0 : u≠0 := by intro h; rw [h,mul_zero] at he; omega
  have hi : 1<u := by
    by_cases h : u=1
    · rw [h,mul_one] at he
      exact False.elim (hc (he ▸ hrp))
    · exact lt_of_le_of_ne (Nat.pos_of_ne_zero hu0) (Ne.symm h)
  by_cases hu : u.Prime
  · exact Or.inl hu
  right
  have hprod := cardFactors_mul hrp.ne_zero hu0
  rw [he,cardFactors_apply_prime hrp] at hprod
  have hu2 : cardFactors u=2 := by
    have hpos := cardFactors_pos_iff_one_lt.mpr hi
    have hnot : cardFactors u≠1 := fun h => hu (cardFactors_eq_one_iff_prime.mp h)
    have hpow := pow_cardFactors_le r (cardFactors m) m (by omega) rfl
      (fun p hp hpm => hr ▸ Nat.minFac_le_of_dvd hp.two_le hpm)
    by_contra! hh
    have hge : 4 ≤ cardFactors m := by omega
    have := Nat.pow_le_pow_right hrp.pos hge
    omega
  let s := u.minFac
  let t := u/s
  have hsp : s.Prime := Nat.minFac_prime (show u≠1 by omega)
  have hst : s*t=u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have ht0 : t≠0 := by intro h; rw [h,mul_zero] at hst; omega
  have hΩ := cardFactors_mul hsp.ne_zero ht0
  rw [hst,hu2,cardFactors_apply_prime hsp] at hΩ
  have htp := cardFactors_eq_one_iff_prime.mp (show cardFactors t=1 by omega)
  exact ⟨s,t,hsp,htp,Nat.minFac_le_of_dvd htp.two_le ⟨s, by rw [←hst,mul_comm]⟩,hst.symm,rfl,rfl⟩

theorem frozen_fiber_balance (N r D : ℕ) (hD : 1 ≤ D) (hr4 : N ≤ r^4) :
    let S := minimumFiber N r D
    ((layer S N 3).card:ℤ) = S.card - (∑ p ∈ S, cutoff D (cofactor r (N-p))) +
      (S.filter (fun p => ¬(cofactor r (N-p)).Prime ∧ D < (cofactor r (N-p)).minFac)).card := by
  let S := minimumFiber N r D
  let u := fun p => cofactor r (N-p)
  have hraw (p : ℕ) (hp : p ∈ S) :
      ((u p).Prime ∧ D < u p) ∨ ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≤ t ∧ u p=s*t ∧ D<t := by
    obtain ⟨hpC,hr,hc,hd⟩ := mem_filter.mp hp
    have hm := (rough_of_mem hpC).1
    have hpp := (mem_filter.mp hpC).2.1
    have hpN := mem_range.mp (mem_filter.mp hpC).1
    have hm4 : N-p < r^4 := lt_of_lt_of_le (Nat.sub_lt (by omega) hpp.pos) hr4
    rcases cofactor_structure hm hr hc hm4 with hu|⟨s,t,hs,ht,hst,hprod,_,hquot⟩
    · exact Or.inl ⟨hu, by simpa only [hu,ite_true] using hd⟩
    · have hnp : ¬(cofactor r (N-p)).Prime := by rw [hprod]; exact Nat.not_prime_mul hs.ne_one ht.ne_one
      exact Or.inr ⟨s,t,hs,ht,hst,hprod, by simpa only [hnp, ite_false, hquot] using hd⟩
  have hs : layer S N 3 = S.filter (fun p => ¬(u p).Prime) := by
    ext p
    simp only [layer,mem_filter]
    apply and_congr_right
    intro hp
    obtain ⟨hpC,hr,_,_⟩ := mem_filter.mp hp
    have hm := (rough_of_mem hpC).1
    have rp : r.Prime := hr ▸ Nat.minFac_prime (show N-p≠1 by omega)
    have he : r*(u p)=N-p := Nat.mul_div_cancel' (hr ▸ Nat.minFac_dvd (N-p))
    have hu : u p ≠ 0 := by intro h; rw [h,mul_zero] at he; omega
    have hcount := cardFactors_mul rp.ne_zero hu
    rw [he,cardFactors_apply_prime rp] at hcount
    rcases hraw p hp with ⟨hpr,_⟩ | ⟨s,t,hsp,htp,_,hprod,_⟩
    · simp only [cardFactors_apply_prime hpr] at hcount
      simp [hcount,hpr]
    · rw [hprod,cardFactors_mul hsp.ne_zero htp.ne_zero,cardFactors_apply_prime hsp,
        cardFactors_apply_prime htp] at hcount
      simp [hcount,hprod, Nat.not_prime_mul hsp.ne_one htp.ne_one]
  change ((layer S N 3).card:ℤ) = _
  rw [hs]
  exact exact_triple_count S u (fun _ => D) (fun _ _ => hD) hraw

def completeFiber (N r : ℕ) := (carrier N).filter (fun p => (N-p).minFac=r ∧ ¬(N-p).Prime)

theorem whole_fiber_balance (N r D : ℕ) (hD : 1 ≤ D) (hr4 : N ≤ r^4) (hcut : 3*r*D^2 ≤ N) :
    let S := completeFiber N r
    ((layer S N 3).card:ℤ) = S.card - (∑ p ∈ S, cutoff D (cofactor r (N-p))) +
      (S.filter (fun p => ¬(cofactor r (N-p)).Prime ∧ D < (cofactor r (N-p)).minFac)).card := by
  have hS : minimumFiber N r D = completeFiber N r := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpC,hr,hcomp,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpC,hr,hcomp⟩
    · intro hp
      obtain ⟨hpC,hr,hcomp⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hpC,hr,hcomp,?_⟩
      have ⟨hm,_⟩ := rough_of_mem hpC
      obtain ⟨hpN,hpp,_,hcentral,_,_⟩ := mem_filter.mp hpC
      have hpN' := mem_range.mp hpN
      have hm4 : N-p < r^4 := lt_of_lt_of_le (Nat.sub_lt (by omega) hpp.pos) hr4
      let u := cofactor r (N-p)
      have he : r*u=N-p := Nat.mul_div_cancel' (hr ▸ Nat.minFac_dvd (N-p))
      have hd : D^2 < u := by
        by_contra! h
        have hp := Nat.mul_le_mul_left r h
        rw [he] at hp
        nlinarith only [hcut,hcentral,hp,Nat.sub_add_cancel hpN'.le]
      by_cases hup : (cofactor r (N-p)).Prime
      · have hD2 : D ≤ D^2 := by nlinarith [Nat.mul_le_mul_left D hD]
        simpa only [hup,ite_true] using hD2.trans_lt hd
      · obtain hu|⟨s,t,_,_,hst,hmul,_,ht⟩ := cofactor_structure hm hr hcomp hm4
        · exact False.elim (hup hu)
        · have hdt : D<t := by
            by_contra! hbad
            have hprod := Nat.mul_le_mul (hst.trans hbad) hbad
            change D^2 < cofactor r (N-p) at hd
            rw [hmul] at hd
            nlinarith only [hd,hprod]
          simpa only [hup,ite_false,ht] using hdt
  simpa only [←hS] using frozen_fiber_balance N r D hD hr4

end FifthRoughLayers

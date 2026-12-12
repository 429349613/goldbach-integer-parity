import IntegerParity.Boxes.TripleEdgeCount

open Finset
open scoped Classical

namespace TripleEdgeCount

def good (N : ℕ) (z : Triple) : Prop :=
  z.1≤z.2.1 ∧ N<3*z.1*z.2.1*z.2.2 ∧ 3*z.1*z.2.1*z.2.2<2*N

def spec (N : ℕ) (ε : ℝ) (z : Triple) : Prop :=
  1≤z.1 ∧ 1≤z.2.1 ∧ z.2.1<z.2.2 ∧ (z.1:ℝ)≤(N:ℝ)^(1/3:ℝ) ∧
  (z.1:ℝ)≤(1+ε)*z.2.1 ∧ (N:ℝ)≤3*(z.1:ℝ)*z.2.1*z.2.2*(1+ε) ∧
    3*(z.1:ℝ)*z.2.1*z.2.2≤2*(N:ℝ)*(1+ε)

private theorem scaled_slab (S : Finset Triple) {A B N : ℕ} (hA : A≤N) (hB : B≤N)
    (x w : ℝ) (hw : 0≤w)
    (hS : ∀ z∈S, z.1∈Icc 1 A ∧ z.2.1∈Icc 1 B ∧
      x≤3*(z.1:ℝ)*z.2.1*z.2.2 ∧ 3*(z.1:ℝ)*z.2.1*z.2.2≤x+w) :
    (S.card:ℝ) ≤ w*(1+Real.log N)^2+(A:ℝ)*B := by
  apply slab S hA hB w hw (fun r s => x/(3*(r:ℝ)*s))
  intro z hz
  obtain ⟨hr,hs,h1,h2⟩ := hS z hz
  have hr0 : 0<(z.1:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
  have hs0 : 0<(z.2.1:ℝ) := by exact_mod_cast (mem_Icc.mp hs).1
  refine ⟨hr,hs,(div_le_iff₀ (by positivity)).mpr (by linarith only [h1]),?_⟩
  have hu : (z.2.2:ℝ) ≤ (x+w)/(3*(z.1:ℝ)*z.2.1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h2])
  apply hu.trans
  field_simp
  linarith only [hw]

theorem trim (S : Finset Triple) {N : ℕ} (hN : 2≤N) {ε : ℝ} (hε : 0≤ε) (he : ε ≤ 1/2)
    (hS : ∀ z∈S, spec N ε z) :
    (S.card:ℝ) ≤ ((S.filter (good N)).card:ℝ) +
      (10*ε*N*(1+Real.log N)^2+2*(N:ℝ)^(5/6:ℝ)) := by
  classical
  let A := ⌊(N:ℝ)^(1/3:ℝ)⌋₊
  let B := ⌊(N:ℝ)^(1/2:ℝ)⌋₊
  let lo := S.filter fun z => 3*z.1*z.2.1*z.2.2≤N
  let hi := S.filter fun z => 2*N≤3*z.1*z.2.1*z.2.2
  let rev := S.filter fun z => z.2.1<z.1
  let G := S.filter (good N)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hA : A≤N := Nat.floor_le_of_le (by simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/3:ℝ)≤1))
  have hB : B≤N := Nat.floor_le_of_le (by simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/2:ℝ)≤1))
  have hAB : (A:ℝ)*B ≤ (N:ℝ)^(5/6:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(1/3:ℝ)*(N:ℝ)^(1/2:ℝ) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [←Real.rpow_add hn0]; norm_num
  have haux (z : Triple) (hz : z∈S) :
      z.1∈Icc 1 A ∧ z.2.1∈Icc 1 B ∧ (z.1:ℝ)*z.2.1*z.2.2≤N := by
    obtain ⟨hr,hs,hst,hroof,hpair,hl,hu⟩ := hS z hz
    have h1 : (1:ℝ)≤z.1 := by exact_mod_cast hr
    have hst' : (z.2.1:ℝ)≤z.2.2 := by exact_mod_cast hst.le
    have hprod : (z.1:ℝ)*z.2.1*z.2.2≤N := by
      nlinarith only [hu,mul_le_mul_of_nonneg_right he hn0.le]
    have hsq : (z.2.1:ℝ)^2 ≤ N := by
      have h := mul_le_mul_of_nonneg_right h1 (show 0≤(z.2.1:ℝ)*z.2.2 by positivity)
      have h' := mul_le_mul_of_nonneg_left hst' (Nat.cast_nonneg z.2.1 : (0:ℝ)≤_)
      nlinarith only [hprod,h,h']
    have hss := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity),Real.sqrt_eq_rpow] at hss
    exact ⟨mem_Icc.mpr ⟨hr,Nat.le_floor hroof⟩,mem_Icc.mpr ⟨hs,Nat.le_floor hss⟩,hprod⟩
  have hlo := scaled_slab lo hA hB (N-ε*N) (ε*N) (by positivity) (by
    intro z hz
    obtain ⟨hz0,hrow⟩ := mem_filter.mp (show z∈lo from hz)
    obtain ⟨hr,hs,hp⟩ := haux z hz0
    have htop : 3*(z.1:ℝ)*z.2.1*z.2.2 ≤ N := by exact_mod_cast hrow
    have hbot := (hS z hz0).2.2.2.2.2.1
    exact ⟨hr,hs,by nlinarith only [hbot,mul_le_mul_of_nonneg_right htop hε],by linarith⟩)
  have hhi := scaled_slab hi hA hB (2*N) (2*ε*N) (by positivity) (by
    intro z hz
    obtain ⟨hz0,hrow⟩ := mem_filter.mp (show z∈hi from hz)
    obtain ⟨hr,hs,hp⟩ := haux z hz0
    have hbot : 2*(N:ℝ)≤3*(z.1:ℝ)*z.2.1*z.2.2 := by exact_mod_cast hrow
    exact ⟨hr,hs,hbot,by nlinarith only [(hS z hz0).2.2.2.2.2.2]⟩)
  have hrev := inversions rev hε (by linarith) (by
    intro z hz
    obtain ⟨hz0,hrvs⟩ := mem_filter.mp (show z∈rev from hz)
    obtain ⟨hr,hs,hp⟩ := haux z hz0
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hS z hz0
    exact ⟨mem_Icc.mpr ⟨h1,(mem_Icc.mp hr).2.trans hA⟩,h2,by omega,hrvs,h5,hp⟩)
  have hsub : S ⊆ ((G∪lo)∪hi)∪rev := by
    intro z hz
    simp only [G,lo,hi,rev,good,mem_union,mem_filter,hz,true_and]
    omega
  have hcard : S.card≤G.card+lo.card+hi.card+rev.card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
  have hreal : (S.card:ℝ)≤(G.card:ℝ)+lo.card+hi.card+rev.card := by exact_mod_cast hcard
  have hh := Real.log_nonneg hn
  have hL : 1+Real.log N ≤ (1+Real.log N)^2 := by nlinarith [sq_nonneg (Real.log N)]
  have hL' := mul_le_mul_of_nonneg_left hL (show 0≤2*ε*(N:ℝ) by positivity)
  change (S.card:ℝ) ≤ (G.card:ℝ)+_
  nlinarith only [hreal,hlo,hhi,hrev,hAB,hL',
    mul_nonneg (show 0≤ε*(N:ℝ) by positivity) (sq_nonneg (1+Real.log N))]

end TripleEdgeCount

#print axioms TripleEdgeCount.trim

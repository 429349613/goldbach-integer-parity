import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset

namespace TripleEdgeCount
abbrev Triple := ℕ × ℕ × ℕ

private theorem nat_interval {S : Finset ℕ} {a b : ℝ} (hab : a≤b)
    (hs : ∀ n∈S, a≤(n:ℝ) ∧ (n:ℝ)≤b) : (S.card:ℝ) ≤ b-a+1 := by
  classical
  by_cases ne : S.Nonempty
  · let l := S.min' ne
    let u := S.max' ne
    have hlu : l≤u := S.min'_le _ (S.max'_mem ne)
    have hsub : S⊆Icc l u := fun n hn => mem_Icc.mpr ⟨S.min'_le _ hn,S.le_max' _ hn⟩
    have hh : (S.card:ℝ) ≤ (u:ℝ)+1-l := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have hc := (Nat.cast_le (α:=ℝ)).mpr this
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
      exact hc
    linarith only [hh,(hs l (S.min'_mem ne)).1,(hs u (S.max'_mem ne)).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp; linarith

private theorem by_rows (S : Finset Triple) (A : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → ℕ → ℝ)
    (hmap : ∀ z∈S, z.1∈A ∧ z.2.1∈B z.1)
    (hf : ∀ r∈A, ∀ s∈B r, ∀ T : Finset ℕ, (∀ t∈T,(r,s,t)∈S) → (T.card:ℝ)≤C r s) :
    (S.card:ℝ) ≤ ∑ r∈A, ∑ s∈B r,C r s := by
  classical
  have hm : Set.MapsTo Prod.fst (S:Set Triple) (A:Set ℕ) := fun z hz => (hmap z hz).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_le_sum
  intro r hr
  let F := S.filter fun z => z.1=r
  have hm2 : Set.MapsTo (fun z : Triple => z.2.1) (F:Set Triple) (B r:Set ℕ) := by
    intro z hz
    obtain ⟨h0,h1⟩ := mem_filter.mp (show z∈F from hz)
    simpa [h1] using (hmap z h0).2
  change (F.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hm2,Nat.cast_sum]
  apply sum_le_sum
  intro s hs
  let G := F.filter fun z => z.2.1=s
  let g := fun z : Triple => z.2.2
  have hG (z : Triple) (hz : z∈G) : z=(r,s,g z) ∧ z∈S := by
    obtain ⟨h0,h1⟩ := mem_filter.mp hz
    obtain ⟨h2,h3⟩ := mem_filter.mp h0
    exact ⟨Prod.ext h3 (Prod.ext h1 rfl),h2⟩
  have hi : Set.InjOn g (G:Set Triple) := by
    intro z hz y hy h
    exact (hG z hz).1.trans ((congrArg (fun q : ℕ => (r,s,q)) h).trans (hG y hy).1.symm)
  change (G.card:ℝ) ≤ _
  rw [← card_image_of_injOn hi]
  apply hf r hr s hs
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact (hG z hz).1 ▸ (hG z hz).2

private theorem harmonic_cap {A N : ℕ} (h : A≤N) :
    ∑ r∈Icc 1 A,(1:ℝ)/r ≤ 1+Real.log N := by
  calc
    _ ≤ ∑ r∈Icc 1 N,(1:ℝ)/r := sum_le_sum_of_subset_of_nonneg
      (fun r hr => mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans h⟩)
      (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log N

theorem slab (S : Finset Triple) {A B N : ℕ} (hA : A≤N) (hB : B≤N)
    (w : ℝ) (hw : 0≤w) (a : ℕ→ℕ→ℝ)
    (hS : ∀ z∈S, z.1∈Icc 1 A ∧ z.2.1∈Icc 1 B ∧
      a z.1 z.2.1 ≤ (z.2.2:ℝ) ∧ (z.2.2:ℝ) ≤ a z.1 z.2.1+w*(1/(z.1:ℝ))*(1/(z.2.1:ℝ))) :
    (S.card:ℝ) ≤ w*(1+Real.log N)^2+(A:ℝ)*B := by
  let H := fun k : ℕ => ∑ j∈Icc 1 k,(1:ℝ)/j
  have h := by_rows S (Icc 1 A) (fun _ => Icc 1 B)
    (fun r s => w*(1/(r:ℝ))*(1/(s:ℝ))+1) (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1⟩)
    (by
      intro r hr s hs T hT
      have hi := nat_interval (S:=T) (a:=a r s) (b:=a r s+w*(1/(r:ℝ))*(1/(s:ℝ)))
        (le_add_of_nonneg_right (by positivity))
        (fun t ht => (hS _ (hT t ht)).2.2)
      linarith)
  have heq (r : ℕ) : (∑ s∈Icc 1 B, (w*(1/(r:ℝ))*(1/(s:ℝ))+1)) =
      w*(1/(r:ℝ))*H B+B := by simp [H,Finset.mul_sum,Finset.sum_add_distrib,Nat.card_Icc]
  simp_rw [heq] at h
  rw [sum_add_distrib] at h
  have hj : ∑ r∈Icc 1 A,w*(1/(r:ℝ))*H B = w*H A*H B := by
    rw [← sum_mul, ← mul_sum]
  rw [hj] at h
  simp only [sum_const,Nat.card_Icc,Nat.add_one_sub_one,nsmul_eq_mul] at h
  have h0 : 0≤H B := sum_nonneg fun _ _ => by positivity
  have hl : 0≤1+Real.log N := h0.trans (harmonic_cap hB)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_cap hA) hw) (harmonic_cap hB)
    h0 (mul_nonneg hw hl)
  change w*H A*H B ≤ _ at hprod
  nlinarith only [h,hprod]

private theorem order_band_count (N r : ℕ) {ε : ℝ} (hε : 0≤ε) :
    (((Icc 1 N).filter (fun s : ℕ => s<r ∧ (r:ℝ)≤(1+ε)*s)).card:ℝ) ≤ ε*r := by
  let B := (Icc 1 N).filter (fun s : ℕ => s<r ∧ (r:ℝ)≤(1+ε)*s)
  have hc : B.card ≤ (Icc 1 ⌊ε*r⌋₊).card := by
    apply card_le_card_of_injOn (fun s : ℕ => r-s)
    · intro s hs
      obtain ⟨_,hsr,hm⟩ := mem_filter.mp (show s∈B from hs)
      apply mem_Icc.mpr
      refine ⟨by change 1≤r-s; omega,Nat.le_floor ?_⟩
      rw [Nat.cast_sub hsr.le]
      have hs' : (s:ℝ)≤r := by exact_mod_cast hsr.le
      nlinarith only [hm,mul_le_mul_of_nonneg_left hs' hε]
    · intro s hs t ht h
      have hs' := (mem_filter.mp (show s∈B from hs)).2.1
      have ht' := (mem_filter.mp (show t∈B from ht)).2.1
      dsimp at h; omega
  simp only [Nat.card_Icc,Nat.add_one_sub_one] at hc
  exact (show (B.card:ℝ) ≤ (⌊ε*r⌋₊:ℕ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))

theorem inversions (S : Finset Triple) {N : ℕ} {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1)
    (hS : ∀ z∈S, z.1∈Icc 1 N ∧ 1≤z.2.1 ∧ 1≤z.2.2 ∧ z.2.1<z.1 ∧
      (z.1:ℝ)≤(1+ε)*z.2.1 ∧ (z.1:ℝ)*z.2.1*z.2.2≤N) :
    (S.card:ℝ) ≤ 2*ε*N*(1+Real.log N) := by
  let B := fun r => (Icc 1 N).filter (fun s : ℕ => s<r ∧ (r:ℝ)≤(1+ε)*s)
  have h := by_rows S (Icc 1 N) B (fun r _ => 2*(N:ℝ)/(r:ℝ)^2)
    (by
      intro z hz
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS z hz
      exact ⟨h1,mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,h4.le.trans (mem_Icc.mp h1).2⟩,h4,h5⟩⟩)
    (by
      intro r hr s hs T hT
      let H := 2*(N:ℝ)/(r:ℝ)^2
      have hsub : T ⊆ Icc 1 ⌊H⌋₊ := by
        intro t ht
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS _ (hT t ht)
        have hr1 : 0 < (r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
        have hsr : (r:ℝ) ≤ 2*s := by
          have he := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg s : (0:ℝ)≤s)
          change (r:ℝ)≤(1+ε)*s at h5
          nlinarith only [he,h5]
        change (r:ℝ)*s*t≤N at h6
        refine mem_Icc.mpr ⟨h3,Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos hr1)).mpr ?_)⟩
        nlinarith only [h6,mul_le_mul_of_nonneg_right hsr
          (show 0≤(r:ℝ)*t by positivity)]
      have hc := card_le_card hsub
      simp only [Nat.card_Icc,Nat.add_one_sub_one] at hc
      exact (show (T.card:ℝ)≤(⌊H⌋₊:ℕ) by exact_mod_cast hc).trans (Nat.floor_le (by dsimp [H]; positivity)))
  apply h.trans
  calc
    _ ≤ ∑ r∈Icc 1 N,(2*ε*(N:ℝ))*(1/(r:ℝ)) := by
      apply sum_le_sum; intro r hr
      rw [sum_const,nsmul_eq_mul]
      have hr0 : 0<(r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
      calc
        _ ≤ (ε*r)*(2*(N:ℝ)/(r:ℝ)^2) := mul_le_mul_of_nonneg_right (order_band_count N r hε) (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_cap (le_refl N)) (by positivity)

end TripleEdgeCount

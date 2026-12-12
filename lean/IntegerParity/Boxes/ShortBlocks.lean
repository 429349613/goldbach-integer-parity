import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Finset Real
namespace RoughShortBlocks
noncomputable section

def ell (N : ℕ) : ℝ := log N
def seed (N : ℕ) : ℝ := (N:ℝ)^(1/5:ℝ)
def roof (N : ℕ) : ℝ := (N:ℝ)^(1/3:ℝ)
def step (N : ℕ) : ℝ := 1 / (4*(ell N)^20)
def edge (N i : ℕ) : ℝ := seed N * (1+step N)^i
def L (N i : ℕ) : ℕ := ⌊edge N i⌋₊
def U (N i : ℕ) : ℕ := min (L N (i+1)) ⌊roof N⌋₊
def M (N i : ℕ) : ℕ := (2*N)/(3*L N i)
def count (N : ℕ) : ℕ := ⌈8*(ell N)^21⌉₊
def boxes (N : ℕ) : Finset ℕ := (range (count N)).filter (fun i => L N i < U N i)

structure Ready (N : ℕ) : Prop where
  large : 8 ≤ N
  log_large : 2 ≤ ell N
  seed_large : 8*(ell N)^40 ≤ seed N

theorem eventually_ready : ∀ᶠ N : ℕ in atTop, Ready N := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2:ℝ))
  have h := ((isLittleO_log_rpow_rpow_atTop (40:ℝ) (by norm_num : (0:ℝ)<1/5)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := (1/8:ℝ)) (by norm_num)
  filter_upwards [hl,h,eventually_ge_atTop 8] with N hn hpow h8
  refine ⟨h8,hn,?_⟩
  change ‖(log (N:ℝ))^(40:ℝ)‖ ≤ (1/8)*‖(N:ℝ)^(1/5:ℝ)‖ at hpow
  rw [show (40:ℝ)=(40:ℕ) by norm_num,Real.rpow_natCast] at hpow
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(log (N:ℝ))^40),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hpow
  dsimp [ell,seed]
  linarith

private theorem step_bounds {N : ℕ} (h : Ready N) : 0 < step N ∧ step N ≤ 1/4 := by
  have h1 : 1 ≤ (ell N)^20 := one_le_pow₀ (by linarith [h.log_large])
  unfold step
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

private theorem edge_mono {N : ℕ} (h : Ready N) : Monotone (edge N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [(step_bounds h).1]) hij)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private theorem hit_last {N : ℕ} (h : Ready N) : roof N ≤ edge N (count N) := by
  have hs := step_bounds h
  have he : 0 < ell N := by linarith [h.log_large]
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by have := h.large; omega)
  have hseed : 1 ≤ seed N := Real.one_le_rpow hn (by norm_num)
  have hlog : step N/2 ≤ log (1+step N) := by
    have hl := Real.one_sub_inv_le_log_of_pos (by linarith [hs.1] : 0<1+step N)
    suffices ht : step N/2 ≤ 1-(1+step N)⁻¹ by exact ht.trans hl
    rw [inv_eq_one_div]
    have hp : 0<1+step N := by linarith [hs.1]
    field_simp
    nlinarith only [hs.1.le, mul_nonneg hs.1.le (show 0≤1-step N by linarith [hs.2])]
  have hj := Nat.le_ceil (8*(ell N)^21)
  have hprod := mul_le_mul hj hlog (by linarith [hs.1]) (Nat.cast_nonneg _)
  have hel : 8*(ell N)^21*(step N/2) = ell N := by
    unfold step
    field_simp
    ring
  rw [hel] at hprod
  have hp : (N:ℝ) ≤ (1+step N)^count N := by
    apply (Real.log_le_log_iff (by linarith) (pow_pos (by linarith [hs.1]) _)).mp
    rw [Real.log_pow]
    exact hprod
  calc roof N ≤ (N:ℝ) := by
        simpa [roof] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/3:ℝ) ≤ 1)
       _ ≤ _ := hp.trans (le_mul_of_one_le_left (pow_nonneg (by linarith [hs.1]) _) hseed)

theorem cover {N r : ℕ} (h : Ready N) (hr : seed N < r) (hr' : (r:ℝ) ≤ roof N) :
    ∃! i, i ∈ boxes N ∧ L N i < r ∧ r ≤ U N i := by
  classical
  have hle : r ≤ L N (count N) := Nat.le_floor (hr'.trans (hit_last h))
  have h0 : L N 0 < r := by
    simpa [L,edge] using (Nat.floor_lt (a := seed N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).mpr hr
  have hex : ∃ j, r ≤ L N j := ⟨count N,hle⟩
  let j := Nat.find hex
  have hj : r ≤ L N j := Nat.find_spec hex
  have hjs : j ≤ count N := Nat.find_min' hex hle
  have hj0 : j≠0 := by intro hz; rw [hz] at hj; omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hL : L N i < r := by
    exact Nat.lt_of_not_ge (Nat.find_min hex (show i<j by omega))
  have hU : r ≤ U N i := le_min (by simpa [hi] using hj) (Nat.le_floor hr')
  have hm : Monotone (L N) := fun _ _ hab => Nat.floor_mono (edge_mono h hab)
  refine ⟨i,⟨mem_filter.mpr ⟨mem_range.mpr (by omega),lt_of_lt_of_le hL hU⟩,hL,hU⟩,?_⟩
  rintro k ⟨_,hk1,hk2⟩
  have hrk : r ≤ L N (k+1) := hk2.trans (min_le_left ..)
  have hri : r ≤ L N (i+1) := hU.trans (min_le_left ..)
  rcases lt_trichotomy k i with hki|hki|hki
  · exact (Nat.not_lt_of_ge (hrk.trans (hm hki)) hL).elim
  · exact hki
  · exact (Nat.not_lt_of_ge (hri.trans (hm hki)) hk1).elim

theorem box_count {N : ℕ} (h : Ready N) : ((boxes N).card:ℝ) ≤ 9*(ell N)^22 := by
  have hn : (boxes N).card ≤ count N := (card_filter_le ..).trans_eq (card_range _)
  have he : 1 ≤ ell N := by linarith [h.log_large]
  have hh : 1 ≤ (ell N)^21 := one_le_pow₀ he
  have hpow := pow_le_pow_right₀ he (by decide : 21 ≤ 22)
  have hc := Nat.ceil_lt_add_one (a := 8*(ell N)^21) (by positivity)
  exact (show ((boxes N).card:ℝ) ≤ count N by exact_mod_cast hn).trans (by
    dsimp [count]; linarith)

theorem geometry {N i : ℕ} (h : Ready N) (hi : i ∈ boxes N) :
    0 < L N i ∧
    (M N i : ℝ)*U N i ≤ N ∧ (ell N)^40 ≤ M N i ∧ (ell N)^40 ≤ U N i ∧
    (N:ℝ)^(1/8:ℝ)/2 ≤ ((L N i+1:ℕ):ℝ) ∧
    (U N i:ℝ) ≤ ((L N i+1:ℕ):ℝ)*(1+(ell N)^(-(20:ℝ))) ∧
    (U N i:ℝ) ≤ (N:ℝ)^(1/2:ℝ)*(1+(ell N)^(-(20:ℝ))) := by
  obtain ⟨_,hi⟩ := mem_filter.mp hi
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by have := h.large; omega)
  have he0 := (step_bounds h).1
  have he1 := (step_bounds h).2
  have hseed0 := Real.rpow_nonneg (Nat.cast_nonneg N) (1/5:ℝ)
  have hroof0 := Real.rpow_nonneg (Nat.cast_nonneg N) (1/3:ℝ)
  have hseed : seed N ≤ edge N i := by simpa [edge] using (edge_mono h (Nat.zero_le i))
  have hround : edge N i < (L N i:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog1 : 1 ≤ ell N := by linarith [h.log_large]
  have hlg : 1 ≤ (ell N)^40 := one_le_pow₀ hlog1
  have hlarge : 5 ≤ (L N i:ℝ) := by linarith [h.seed_large]
  have hL : 0 < L N i := by exact_mod_cast (show (0:ℝ)<L N i by linarith)
  have hlogL : (ell N)^40 ≤ (L N i:ℝ) := by linarith [h.seed_large]
  have hLU : (L N i:ℝ) ≤ U N i := by exact_mod_cast hi.le
  have hUr : (U N i:ℝ) ≤ roof N := (show (U N i:ℝ) ≤ ⌊roof N⌋₊ by
    exact_mod_cast min_le_right (L N (i+1)) ⌊roof N⌋₊).trans (Nat.floor_le hroof0)
  have hLr := hLU.trans hUr
  have hLsq := mul_le_mul hLr hLr (Nat.cast_nonneg _) hroof0
  have hr3 : (roof N)^3 = N := by
    rw [roof, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  have hquad : (L N i)*(3*L N i) ≤ 2*N := by
    exact_mod_cast (show (L N i:ℝ)*(3*(L N i:ℝ)) ≤ 2*(N:ℝ) by
      nlinarith only [hr3,hLsq,mul_nonneg (sq_nonneg (roof N))
        (show 0≤2*roof N-3 by linarith)])
  have hLM : L N i ≤ M N i := (Nat.le_div_iff_mul_le (by omega : 0<3*L N i)).mpr hquad
  have hUsucc : (U N i:ℝ) ≤ edge N i*(1+step N) := by
    have h1 : U N i ≤ L N (i+1) := min_le_left ..
    have h2 : (L N (i+1):ℝ) ≤ edge N (i+1) :=
      Nat.floor_le (by dsimp [edge]; exact mul_nonneg hseed0 (pow_nonneg (by linarith) _))
    calc (U N i:ℝ) ≤ L N (i+1) := by exact_mod_cast h1
         _ ≤ _ := by simpa [edge,pow_succ,mul_assoc] using h2
  have hUb : (U N i:ℝ) ≤ ((L N i:ℝ)+1)*(1+step N) :=
    hUsucc.trans (mul_le_mul_of_nonneg_right hround.le (by linarith))
  have hUn : 2*U N i ≤ 3*L N i := by
    have hb := mul_le_mul_of_nonneg_left he1 (show 0≤(L N i:ℝ)+1 by positivity)
    exact_mod_cast (show 2*(U N i:ℝ)≤3*(L N i:ℝ) by nlinarith)
  have hmp := Nat.div_mul_le_self (2*N) (3*L N i)
  change M N i*(3*L N i) ≤ 2*N at hmp
  have hmU : M N i * U N i ≤ N := by
    have hh := (Nat.mul_le_mul_left (M N i) hUn).trans hmp
    rwa [show M N i*(2*U N i)=2*(M N i*U N i) by ring,Nat.mul_le_mul_left_iff
      (by decide : 0<2)] at hh
  have hinv : (ell N)^(-(20:ℝ)) = 4*step N := by
    rw [Real.rpow_neg (by linarith),show (20:ℝ)=(20:ℕ) by norm_num,Real.rpow_natCast,step]
    field_simp
  have hlow := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/8:ℝ) ≤ 1/5)
  change _ ≤ seed N at hlow
  refine ⟨hL, by exact_mod_cast hmU,
    hlogL.trans (by exact_mod_cast hLM), hlogL.trans hLU,?_,?_,?_⟩
  · push_cast
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1/8:ℝ)]
  · push_cast
    rw [hinv]
    exact hUb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hS := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/3:ℝ)≤1/2)
    rw [hinv]
    exact (hUr.trans hS).trans (le_mul_of_one_le_right (by positivity) (by linarith))

def pairFactors (N i : ℕ) : Finset ℕ := Icc (L N i+1) (M N i)
def products (N i : ℕ) : Finset ℕ :=
  (range (M N i+1)).filter (fun d => N ≤ 3*U N i*d)

theorem triple_mem {N r s t i : ℕ} (h : Ready N) (hi : i∈boxes N)
    (hr : L N i < r ∧ r ≤ U N i) (hrs : r<s) (hst : s<t)
    (hlo : N ≤ 3*(r*s*t)) (hhi : 3*(r*s*t) ≤ 2*N) :
    s∈pairFactors N i ∧ t∈pairFactors N i ∧ s*t∈products N i ∧ s*t≤M N i := by
  have hL := (geometry h hi).1
  have hdl : N ≤ 3*U N i*(s*t) := calc
    N ≤ 3*r*(s*t) := by simpa [mul_assoc] using hlo
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr.2)
  have hdu : (s*t)*(3*L N i) ≤ 2*N := calc
    _ ≤ (s*t)*(3*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr.1.le)
    _ = 3*(r*s*t) := by ring
    _ ≤ _ := hhi
  have hd : s*t ≤ M N i := (Nat.le_div_iff_mul_le (by omega)).mpr hdu
  have hs : 1≤s := by omega
  have ht : 1≤t := by omega
  have hsm : s ≤ M N i := (Nat.le_mul_of_pos_right _ ht).trans hd
  have htm : t ≤ M N i := (Nat.le_mul_of_pos_left _ hs).trans hd
  exact ⟨mem_Icc.mpr ⟨by omega,hsm⟩,mem_Icc.mpr ⟨by omega,htm⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),hdl⟩,hd⟩

theorem unique_sorted {s t s' t' : ℕ} (hs : s.Prime) (_ht : t.Prime)
    (hs' : s'.Prime) (ht' : t'.Prime) (h1 : s<t) (h2 : s'<t') (he : s*t=s'*t') :
    s=s' ∧ t=t' := by
  have hd : s ∣ s'*t' := he ▸ dvd_mul_right _ _
  rcases hs.dvd_mul.mp hd with hd|hd
  · have h := (Nat.prime_dvd_prime_iff_eq hs hs').mp hd
    subst s'
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hs.pos he⟩
  · have h := (Nat.prime_dvd_prime_iff_eq hs ht').mp hd
    subst t'
    rw [Nat.mul_comm s' s] at he
    have ht'' := Nat.eq_of_mul_eq_mul_left hs.pos he
    omega

theorem root_bounds {N r s t : ℕ} (hrough : N < r^5) (hs : r ≤ s) (ht : s ≤ t)
    (hhi : 3*(r*s*t) ≤ 2*N) : seed N < r ∧ (r:ℝ) ≤ roof N := by
  have hc : r^3 ≤ N := by
    have hx : r*r*r ≤ r*s*t := Nat.mul_le_mul (Nat.mul_le_mul_left r hs) (hs.trans ht)
    rw [show r^3=r*r*r by ring]
    omega
  constructor
  · rw [seed,one_div,Real.rpow_inv_lt_iff_of_pos (Nat.cast_nonneg N) (Nat.cast_nonneg r)
      (by norm_num : (0:ℝ)<5)]
    exact_mod_cast hrough
  · rw [roof,one_div,Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg r) (Nat.cast_nonneg N)
      (by norm_num : (0:ℝ)<3)]
    exact_mod_cast hc

end
end RoughShortBlocks

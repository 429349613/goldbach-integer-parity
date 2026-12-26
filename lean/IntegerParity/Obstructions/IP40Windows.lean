import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IP-40, §3. Finite estimates for a shared divisor window

Use t = 0,...,M-1 on a translated interval. The residue parameter r is the
reflection center minus the first point of this interval. Divisor cutoffs and
weights are shared by every shift.
-/

noncomputable section

namespace IP40.Windows

open Finset

/-- Normalized interval average. -/
def avg (M : ℕ) (f : ℕ → ℝ) : ℝ := (∑ t ∈ range M, f t) / M

/-- Indicator for d dividing r − t, with signed center and no truncation. -/
def hit (d : ℕ) (r : ℤ) (t : ℕ) : ℝ := if (d : ℤ) ∣ r - (t : ℤ) then 1 else 0

private lemma emod_step {d : ℤ} (hd : 0 < d) (x : ℤ) :
    (x - 1) % d - x % d = if d ∣ x then d - 1 else -1 := by
  have h₁ := Int.emod_nonneg x hd.ne'
  have h₂ := Int.emod_lt_of_pos x hd
  by_cases hx : d ∣ x
  · have he : x - 1 ≡ d - 1 [ZMOD d] :=
      ((Int.modEq_zero_iff_dvd.mpr hx).trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_refl d)).symm).sub_right 1
    rw [ite_eq_left hx, he.eq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_zero_of_dvd hx, sub_zero]
  · have hx' : x % d ≠ 0 := fun h => hx (Int.dvd_iff_emod_eq_zero.mpr h)
    have he := ((Int.mod_modEq x d).symm.sub_right 1).eq
    rw [ite_eq_right hx, he, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

private lemma hit_step {d : ℕ} (hd : 0 < d) (r : ℤ) (t : ℕ) :
    (d : ℝ) * hit d r t - 1 =
      (((r - t - 1) % (d : ℤ) : ℤ) : ℝ) - (((r - t) % (d : ℤ) : ℤ) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ)
    (emod_step (d := (d : ℤ)) (by exact_mod_cast hd) (r - t))
  by_cases hx : (d : ℤ) ∣ r - t
  · simpa [hit, hx] using h.symm
  · simpa [hit, hx] using h.symm

/-- Exact discrepancy in terms of the two endpoint residues. -/
theorem count_identity {d : ℕ} (hd : 0 < d) (r : ℤ) (M : ℕ) :
    (d : ℝ) * (∑ t ∈ range M, hit d r t) - M =
      (((r - M) % (d : ℤ) : ℤ) : ℝ) - ((r % (d : ℤ) : ℤ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, Nat.cast_succ, Nat.cast_succ,
      show r - ((m : ℤ) + 1) = r - m - 1 by ring]
    linarith only [ih, hit_step hd r m]

/-- One residue class costs at most one rounding unit on any interval. -/
theorem single_error {d M : ℕ} (hd : 0 < d) (hM : 0 < M) (r : ℤ) :
    |avg M (hit d r) - 1 / (d : ℝ)| ≤ 1 / (M : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hlo (x : ℤ) : (0 : ℝ) ≤ ((x % (d : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg x hZ.ne'
  have hhi (x : ℤ) : ((x % (d : ℤ) : ℤ) : ℝ) < d := by
    exact_mod_cast Int.emod_lt_of_pos x hZ
  have hdisc : |(d : ℝ) * (∑ t ∈ range M, hit d r t) - M| ≤ d := by
    rw [count_identity hd r M, abs_le]
    constructor <;> linarith only [hlo (r - M), hhi (r - M), hlo r, hhi r]
  have he : avg M (hit d r) - 1 / (d : ℝ) =
      (d * (∑ t ∈ range M, hit d r t) - M) / (M * (d : ℝ)) := by
    unfold avg
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hM' hd')]
  exact (div_le_div_of_nonneg_right hdisc (mul_pos hM' hd').le).trans_eq
    (by field_simp)

/-- Joint density in one full period, including incompatible congruences. -/
def density (d e : ℕ) (b : ℤ) : ℝ :=
  if (Nat.gcd d e : ℤ) ∣ b then 1 / (Nat.lcm d e : ℝ) else 0

private lemma compat {d e : ℕ} {r s n : ℤ}
    (h₁ : (d : ℤ) ∣ r - n) (h₂ : (e : ℤ) ∣ s - n) :
    (Nat.gcd d e : ℤ) ∣ r - s := by
  have ha : (Nat.gcd d e : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.gcd_dvd_left d e
  have hb : (Nat.gcd d e : ℤ) ∣ (e : ℤ) := by exact_mod_cast Nat.gcd_dvd_right d e
  rw [show r - s = (r - n) - (s - n) by ring]
  exact dvd_sub (ha.trans h₁) (hb.trans h₂)

private lemma solve_crt {d e : ℕ} {r s : ℤ} (h : (Nat.gcd d e : ℤ) ∣ r - s) :
    ∃ z : ℤ, (d : ℤ) ∣ r - z ∧ (e : ℤ) ∣ s - z := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.gcd_eq_gcd_ab] at hk
  refine ⟨r - d * (Nat.gcdA d e * k), ⟨Nat.gcdA d e * k, by ring⟩,
    ⟨-(Nat.gcdB d e * k), ?_⟩⟩
  linarith only [hk]

private lemma joint_indicator {d e : ℕ} {r s z : ℤ} (t : ℕ)
    (ha : (d : ℤ) ∣ r - z) (hb : (e : ℤ) ∣ s - z) :
    hit d r t * hit e s t = hit (Nat.lcm d e) z t := by
  have heq : ((d : ℤ) ∣ r - t ∧ (e : ℤ) ∣ s - t) ↔ (Nat.lcm d e : ℤ) ∣ z - t := by
    have hx : ((t : ℤ) ≡ r [ZMOD d] ∧ (t : ℤ) ≡ s [ZMOD e]) ↔
        ((t : ℤ) ≡ z [ZMOD d] ∧ (t : ℤ) ≡ z [ZMOD e]) := by
      have h₁ := Int.modEq_iff_dvd.mpr ha
      have h₂ := Int.modEq_iff_dvd.mpr hb
      exact ⟨fun p => ⟨p.1.trans h₁.symm, p.2.trans h₂.symm⟩,
        fun p => ⟨p.1.trans h₁, p.2.trans h₂⟩⟩
    rw [Int.modEq_and_modEq_iff_modEq_lcm] at hx
    simpa only [Int.modEq_iff_dvd, Int.lcm_def, Int.natAbs_natCast] using hx
  unfold hit
  simp only [← heq]
  by_cases h₁ : (d : ℤ) ∣ r - t <;> simp [h₁]

/-- The pair estimate includes prime powers, common factors and signed shifts. -/
theorem joint_error {d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hM : 0 < M) (r s : ℤ) :
    |avg M (fun t => hit d r t * hit e s t) - density d e (r - s)| ≤ 1 / (M : ℝ) := by
  unfold density
  by_cases h : (Nat.gcd d e : ℤ) ∣ r - s
  · obtain ⟨z, ha, hb⟩ := solve_crt h
    have hfun : (fun t => hit d r t * hit e s t) = hit (Nat.lcm d e) z :=
      funext fun t => joint_indicator t ha hb
    rw [ite_eq_left h, hfun]
    exact single_error (Nat.lcm_pos hd he) hM z
  · have hfun : (fun t => hit d r t * hit e s t) = (fun _ => 0) := by
      funext t
      by_cases h₁ : (d : ℤ) ∣ r - t
      · have h₂ : ¬(e : ℤ) ∣ s - t := fun h₂ => h (compat h₁ h₂)
        simp [hit, h₂]
      · simp [hit, h₁]
    rw [ite_eq_right h, hfun]
    simp only [avg, sum_const_zero, zero_div, sub_zero, abs_zero]
    positivity


section Forms

variable {ι κ : Type*}

/-- Linear combination of functions on the sampling interval. -/
def mix (S : Finset ι) (a : ι → ℝ) (F : ι → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ S, a i * F i t

def total (S : Finset ι) (a : ι → ℝ) : ℝ := ∑ i ∈ S, |a i|

def form (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (K : ι → κ → ℝ) : ℝ := ∑ i ∈ S, a i * ∑ j ∈ T, b j * K i j

def raw (M : ℕ) (f g : ℕ → ℝ) : ℝ := avg M (fun t => f t * g t)

def cov (M : ℕ) (f g : ℕ → ℝ) : ℝ := raw M f g - avg M f * avg M g

private lemma linear_error (S : Finset ι) (a f g : ι → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |f i - g i| ≤ δ) :
    |(∑ i ∈ S, a i * f i) - ∑ i ∈ S, a i * g i| ≤ total S a * δ := by
  rw [← sum_sub_distrib, total, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

private lemma form_error (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (K L : ι → κ → ℝ) (δ : ℝ) (h : ∀ i ∈ S, ∀ j ∈ T, |K i j - L i j| ≤ δ) :
    |form S T a b K - form S T a b L| ≤ total S a * total T b * δ := by
  rw [mul_assoc]
  exact linear_error S a _ _ _ fun i hi => linear_error T b _ _ _ (h i hi)

private lemma avg_mix (M : ℕ) (S : Finset ι) (a : ι → ℝ) (F : ι → ℕ → ℝ) :
    avg M (mix S a F) = ∑ i ∈ S, a i * avg M (F i) := by
  unfold avg mix
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, mul_assoc, div_eq_mul_inv]

private lemma raw_mix (M : ℕ) (S : Finset ι) (a : ι → ℝ) (F : ι → ℕ → ℝ) (g : ℕ → ℝ) :
    raw M (mix S a F) g = ∑ i ∈ S, a i * raw M (F i) g := by
  have he : (fun t => mix S a F t * g t) = mix S a (fun i t => F i t * g t) := by
    funext t
    simp only [mix, sum_mul, mul_assoc]
  rw [raw, he, avg_mix]
  rfl

private lemma cov_mix (M : ℕ) (S : Finset ι) (a : ι → ℝ) (F : ι → ℕ → ℝ) (g : ℕ → ℝ) :
    cov M (mix S a F) g = ∑ i ∈ S, a i * cov M (F i) g := by
  simp only [cov, raw_mix, avg_mix, sum_mul, mul_sub, sum_sub_distrib, mul_assoc]

private lemma raw_symm (M : ℕ) (f g : ℕ → ℝ) : raw M f g = raw M g f := by
  unfold raw
  congr 1
  funext t
  exact mul_comm ..

private lemma cov_symm (M : ℕ) (f g : ℕ → ℝ) : cov M f g = cov M g f := by
  rw [cov, cov, raw_symm M f g, mul_comm (avg M f)]

private lemma raw_form (M : ℕ) (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (F : ι → ℕ → ℝ) (G : κ → ℕ → ℝ) :
    raw M (mix S a F) (mix T b G) = form S T a b (fun i j => raw M (F i) (G j)) := by
  rw [raw_mix, form]
  apply sum_congr rfl
  intro i _
  rw [raw_symm, raw_mix]
  simp_rw [raw_symm M (F i)]

private lemma cov_form (M : ℕ) (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (F : ι → ℕ → ℝ) (G : κ → ℕ → ℝ) :
    cov M (mix S a F) (mix T b G) = form S T a b (fun i j => cov M (F i) (G j)) := by
  rw [cov_mix, form]
  apply sum_congr rfl
  intro i _
  rw [cov_symm, cov_mix]
  simp_rw [cov_symm M (F i)]

end Forms

/-- The common divisor window. In the central range all active moduli are proper divisors. -/
def window (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) : ℕ → ℝ := mix D w (fun d => hit d r)

def rawMain (D E : Finset ℕ) (w v : ℕ → ℝ) (b : ℤ) : ℝ :=
  form D E w v (fun d e => density d e b)

def covMain (D E : Finset ℕ) (w v : ℕ → ℝ) (b : ℤ) : ℝ :=
  form D E w v (fun d e => density d e b - (1 / (d : ℝ)) * (1 / (e : ℝ)))

private lemma hit_avg_le {M : ℕ} (hM : 0 < M) (d : ℕ) (r : ℤ) :
    |avg M (hit d r)| ≤ 1 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [avg, abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ range M, (1 : ℝ) := by
      apply sum_le_sum
      intro t _
      unfold hit
      split <;> simp
    _ = _ := by simp

private lemma error_product {a b x y δ : ℝ} (ha : |a - x| ≤ δ) (hb : |b - y| ≤ δ)
    (ha' : |a| ≤ 1) (hy : |y| ≤ 1) : |a * b - x * y| ≤ δ + δ := by
  rw [show a * b - x * y = a * (b - y) + (a - x) * y by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hb
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans ha

private lemma cov_hit_error {d e M : ℕ} (hd : 0 < d) (he : 0 < e) (hM : 0 < M) (r s : ℤ) :
    |cov M (hit d r) (hit e s) -
      (density d e (r - s) - (1 / (d : ℝ)) * (1 / (e : ℝ)))| ≤ 3 / (M : ℝ) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hy : |1 / (e : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) he'
  have hp := error_product (single_error hd hM r) (single_error he hM s) (hit_avg_le hM d r) hy
  rw [cov, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  have h0 : |raw M (hit d r) (hit e s) - density d e (r - s)| ≤ 1 / (M : ℝ) :=
    joint_error hd he hM r s
  exact (add_le_add h0 hp).trans_eq (by ring)

/-- The rounding error does not depend on the signs of the divisor coefficients. -/
theorem raw_window_error {M : ℕ} (hM : 0 < M) (D E : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hE : ∀ e ∈ E, 0 < e)
    (w v : ℕ → ℝ) (r s : ℤ) :
    |raw M (window D w r) (window E v s) - rawMain D E w v (r - s)| ≤
      total D w * total E v * (1 / (M : ℝ)) := by
  unfold window rawMain
  rw [raw_form]
  exact form_error _ _ _ _ _ _ _ fun d hd e he => joint_error (hD d hd) (hE e he) hM r s

/-- Centering costs at most two additional rounding units per divisor pair. -/
theorem cov_window_error {M : ℕ} (hM : 0 < M) (D E : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hE : ∀ e ∈ E, 0 < e)
    (w v : ℕ → ℝ) (r s : ℤ) :
    |cov M (window D w r) (window E v s) - covMain D E w v (r - s)| ≤
      total D w * total E v * (3 / (M : ℝ)) := by
  unfold window covMain
  rw [cov_form]
  exact form_error _ _ _ _ _ _ _ fun d hd e he => cov_hit_error (hD d hd) (hE e he) hM r s


/-- Diagonal mass visible in two translates whose residue parameters differ by b. -/
def diagMass (P : Finset ℕ) (w : ℕ → ℝ) (b : ℤ) : ℝ :=
  ∑ p ∈ P, w p ^ 2 * (if (p : ℤ) ∣ b then 1 / (p : ℝ) else 0)

/-- Per-pair loss after removal of the diagonal. Coprime off-diagonal pairs cost zero. -/
def localLoss (p d : ℕ) : ℝ :=
  if p = d then (1 / (p : ℝ)) * (1 / (p : ℝ))
  else if Nat.gcd p d = 1 then 0
  else 1 / (Nat.lcm p d : ℝ) + (1 / (p : ℝ)) * (1 / (d : ℝ))

def sharedLoss (P D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  form P D (fun p => |w p|) (fun d => |w d|) localLoss

/-- Entire cost of approximating a covariance by the diagonal contribution. -/
def budget (M : ℕ) (P D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  sharedLoss P D w + total P w * total D w * (3 / (M : ℝ))

private def diagEntry (p d : ℕ) (b : ℤ) : ℝ :=
  if p = d then (if (p : ℤ) ∣ b then 1 / (p : ℝ) else 0) else 0

private lemma kernel_error (p d : ℕ) (b : ℤ) :
    |density p d b - (1 / (p : ℝ)) * (1 / (d : ℝ)) - diagEntry p d b| ≤
      localLoss p d := by
  by_cases he : p = d
  · subst d
    have hx : ∀ a c : ℝ, 0 ≤ c → |a - c - a| ≤ c := by
      intro a c hc
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hc]
    simp only [density, diagEntry, localLoss, Nat.lcm_self, Nat.gcd_self, ite_true]
    exact hx _ _ (by positivity)
  by_cases hg : Nat.gcd p d = 1
  · have hl : Nat.lcm p d = p * d := by simpa [hg] using Nat.gcd_mul_lcm p d
    simp [density, localLoss, diagEntry, he, hg, hl, one_div]
    ring
  simp only [density, localLoss, diagEntry, ite_eq_right he, ite_eq_right hg, sub_zero]
  apply (abs_sub _ _).trans
  apply add_le_add
  · split
    · exact le_of_eq (abs_of_nonneg (by positivity))
    · rw [abs_zero]
      positivity
  · exact le_of_eq (abs_of_nonneg (by positivity))

private lemma weighted_error {α : Type*} (S : Finset α) (a f g c : α → ℝ)
    (h : ∀ i ∈ S, |f i - g i| ≤ c i) :
    |(∑ i ∈ S, a i * f i) - ∑ i ∈ S, a i * g i| ≤ ∑ i ∈ S, |a i| * c i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

private lemma diagonal_form (P D : Finset ℕ) (hPD : P ⊆ D) (w : ℕ → ℝ) (b : ℤ) :
    form P D w w (fun p d => diagEntry p d b) = diagMass P w b := by
  unfold form diagMass
  apply sum_congr rfl
  intro p hp
  rw [sum_eq_single_of_mem p (hPD hp)]
  · simp only [diagEntry, ite_true, sq, mul_assoc]
  · intro d _ hd
    simp [diagEntry, Ne.symm hd]

/-- A finite covariance certificate. For prime-power support the off-diagonal
error contains only powers of the same prime. -/
theorem diagonal_error {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r s : ℤ) :
    |cov M (window P w r) (window D w s) - diagMass P w (r - s)| ≤ budget M P D w := by
  have hmain : |covMain P D w w (r - s) - diagMass P w (r - s)| ≤ sharedLoss P D w := by
    rw [← diagonal_form P D hPD]
    unfold covMain sharedLoss form
    exact weighted_error P w _ _ _ fun p _ =>
      weighted_error D w _ _ _ fun d _ => kernel_error p d (r - s)
  have hraw := cov_window_error hM P D (fun p hp => hD p (hPD hp)) hD w w r s
  exact (abs_sub_le _ (covMain P D w w (r - s)) _).trans
    ((add_le_add hraw hmain).trans_eq (add_comm _ _))

def mse (M : ℕ) (f g : ℕ → ℝ) : ℝ := avg M (fun t => (f t - g t) ^ 2)

private lemma mse_eq (M : ℕ) (f g : ℕ → ℝ) :
    mse M f g = raw M f f + raw M g g - 2 * raw M f g := by
  simp only [mse, avg, raw, sub_sq, sum_sub_distrib, sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  simp only [sq]
  ring

private lemma raw_cov_shift (D : Finset ℕ) (w : ℕ → ℝ) (a b : ℤ) :
    rawMain D D w w a - rawMain D D w w b =
      covMain D D w w a - covMain D D w w b := by
  simp only [rawMain, covMain, form, mul_sub, sum_sub_distrib]
  ring

private lemma main_to_diagonal (D : Finset ℕ) (w : ℕ → ℝ) (b : ℤ) :
    |covMain D D w w b - diagMass D w b| ≤ sharedLoss D D w := by
  rw [← diagonal_form D D (Subset.refl _)]
  unfold covMain sharedLoss form
  exact weighted_error D w _ _ _ fun p _ => weighted_error D w _ _ _ fun d _ => kernel_error p d b

/-- The finite 1/4 estimate. Its right side contains only explicit divisor sums,
the shift divisibility loss and the interval length. -/
theorem adjacent_quarter_error {M : ℕ} (hM : 0 < M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r h : ℤ) :
    |mse M (window D w (r + 2 * h)) (window D w r) - 1 / 4| ≤
      2 * |diagMass D w 0 - diagMass D w (2 * h) - 1 / 8| +
        4 * sharedLoss D D w + 4 * (total D w) ^ 2 / (M : ℝ) := by
  have h₁ := raw_window_error hM D D hD hD w w (r + 2 * h) (r + 2 * h)
  have h₂ := raw_window_error hM D D hD hD w w r r
  have h₃ := raw_window_error hM D D hD hD w w (r + 2 * h) r
  rw [sub_self] at h₁ h₂
  rw [add_sub_cancel_left] at h₃
  have h₄ := main_to_diagonal D w 0
  have h₅ := main_to_diagonal D w (2 * h)
  have h₆ := raw_cov_shift D w 0 (2 * h)
  have h₇ := abs_le.mp (le_refl |diagMass D w 0 - diagMass D w (2 * h) - 1 / 8|)
  rw [mse_eq, abs_le, show 4 * (total D w) ^ 2 / (M : ℝ) =
    4 * (total D w * total D w * (1 / (M : ℝ))) by ring]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃,
    abs_le.mp h₄, abs_le.mp h₅, h₆, h₇]

private lemma mse_mean {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) :
    mse M f (fun _ => avg M f) = cov M f f := by
  have h : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc (c : ℝ) : raw M (fun _ => c) (fun _ => c) = c * c := by
    simp only [raw, avg, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hmix (c : ℝ) : raw M f (fun _ => c) = avg M f * c := by
    unfold raw avg
    rw [← sum_mul]
    ring
  rw [mse_eq, hc, hmix, cov]
  ring

/-- The constant predictor gives a matching 1/8 upper bound without pointwise
large-prime-factor substitutions. -/
theorem constant_eighth_error {M : ℕ} (hM : 0 < M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r : ℤ) :
    |mse M (window D w r) (fun _ => avg M (window D w r)) - 1 / 8| ≤
      budget M D D w + |diagMass D w 0 - 1 / 8| := by
  have h := diagonal_error hM D D (Subset.refl _) hD w r r
  rw [sub_self] at h
  rw [mse_mean hM]
  exact (abs_sub_le _ (diagMass D w 0) _).trans (add_le_add h (le_refl _))


/-- Integer shifts in a common window, with index i representing displacement 2i. -/
def shifted (D : Finset ℕ) (w : ℕ → ℝ) (r i : ℤ) : ℕ → ℝ :=
  window D w (r + 2 * i)

def weightSq (S : Finset ℤ) (a : ℤ → ℝ) : ℝ := ∑ i ∈ S, a i ^ 2

/-- Error uniform in the intercept and in all complex predictor coefficients. -/
def floorCost (M : ℕ) (S : Finset ℤ) (P D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  |diagMass P w 0 - 1 / 8| + S.card * (2 * budget M P D w + budget M P P w)

private lemma separated {P : Finset ℕ} {H i j : ℤ} (w : ℕ → ℝ) (r : ℤ)
    (hi : -H ≤ i ∧ i ≤ H) (hj : -H ≤ j ∧ j ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1) :
    diagMass P w (r + 2 * i - (r + 2 * j)) = if i = j then diagMass P w 0 else 0 := by
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_right hij, diagMass]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hbig, hodd⟩ := hP p hp
  have hnd : ¬(p : ℤ) ∣ r + 2 * i - (r + 2 * j) := by
    intro h
    rw [show r + 2 * i - (r + 2 * j) = 2 * (i - j) by ring] at h
    have hd := Int.dvd_of_dvd_mul_right_of_gcd_one h hodd
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  rw [ite_eq_right hnd, mul_zero]

private lemma diagonal_mix (S : Finset ℤ) (a : ℤ → ℝ) (c : ℝ) :
    form S S a a (fun i j => if i = j then c else 0) = weightSq S a * c := by
  rw [form, weightSq, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp only [ite_true, sq, mul_assoc]
  · intro j _ hj
    simp [Ne.symm hj]

private lemma total_square (S : Finset ℤ) (a : ℤ → ℝ) :
    total S a * total S a ≤ S.card * weightSq S a := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |a i|)
  rw [← sq]
  simpa [total, weightSq] using h

/-- Uniform covariance estimate on the whole coefficient space. -/
theorem mixed_covariance {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r H : ℤ) (S : Finset ℤ)
    (hS : ∀ i ∈ S, -H ≤ i ∧ i ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1)
    (a : ℤ → ℝ) :
    |cov M (mix S a (shifted P w r)) (mix S a (shifted D w r)) -
      weightSq S a * diagMass P w 0| ≤
        S.card * weightSq S a * budget M P D w := by
  have hnn : 0 ≤ budget M P D w :=
    (abs_nonneg _).trans (diagonal_error hM P D hPD hD w r r)
  rw [cov_form, ← diagonal_mix]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_square S a) hnn)
  refine form_error S S a a _ _ _ ?_
  intro i hi j hj
  rw [← separated w r (hS i hi) (hS j hj) hP]
  exact diagonal_error hM P D hPD hD w _ _

private lemma mse_nonneg (M : ℕ) (f g : ℕ → ℝ) : 0 ≤ mse M f g :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma shift_intercept {M : ℕ} (hM : 0 < M) (g : ℕ → ℝ) (β : ℝ) :
    mse M g (fun _ => β) = cov M g g + (avg M g - β) ^ 2 := by
  have h : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc : raw M (fun _ => β) (fun _ => β) = β * β := by
    simp only [raw, avg, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hmix : raw M g (fun _ => β) = avg M g * β := by
    unfold raw avg
    rw [← sum_mul]
    ring
  rw [mse_eq, hc, hmix, cov]
  ring

/-- A dual estimate with a centered witness. This keeps β arbitrary, even when
the uncentered residue indicators have nonzero rounding errors. -/
theorem dual_lower {M : ℕ} (hM : 0 < M) (f g : ℕ → ℝ) (β : ℝ) :
    2 * cov M f g - cov M f f ≤ mse M g (fun _ => β) := by
  have hnn := mse_nonneg M (fun t => f t - g t) (fun _ => avg M (fun t => f t - g t))
  rw [mse_mean hM, cov, show raw M (fun t => f t - g t) (fun t => f t - g t) = mse M f g
    from by simp only [raw, mse, sq], mse_eq] at hnn
  have hm : avg M (fun t => f t - g t) = avg M f - avg M g := by
    simp only [avg, sum_sub_distrib, sub_div]
  rw [hm] at hnn
  rw [shift_intercept hM]
  unfold cov
  nlinarith only [hnn, sq_nonneg (avg M g - β)]

/-- The normalized real regression lower bound, without fixing any coefficient. -/
theorem real_lower {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r H : ℤ) (S : Finset ℤ)
    (hS : ∀ i ∈ S, -H ≤ i ∧ i ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1)
    (a : ℤ → ℝ) (β : ℝ) :
    weightSq S a * (1 / 8 - floorCost M S P D w) ≤
      mse M (mix S a (shifted D w r)) (fun _ => β) := by
  have h₁ := (abs_le.mp (mixed_covariance hM P D hPD hD w r H S hS hP a)).1
  have h₂ := (abs_le.mp (mixed_covariance hM P P (Subset.refl _)
    (fun p hp => hD p (hPD hp)) w r H S hS hP a)).2
  have h₃ := dual_lower hM (mix S a (shifted P w r)) (mix S a (shifted D w r)) β
  have ha : 0 ≤ weightSq S a := sum_nonneg fun _ _ => sq_nonneg _
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (diagMass P w 0 - 1 / 8)) ha
  unfold floorCost
  linarith only [h₁, h₂, h₃, h₄]

/-- Complex squared prediction error for the combined coefficient vector.
Taking a(0)=1 makes the other entries the negatives of the predictors. -/
def risk (M : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) (S : Finset ℤ)
    (a : ℤ → ℂ) (β : ℂ) : ℝ :=
  avg M fun t => ‖(∑ i ∈ S, a i * (shifted D w r i t : ℂ)) - β‖ ^ 2

private lemma risk_eq (M : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) (S : Finset ℤ)
    (a : ℤ → ℂ) (β : ℂ) :
    risk M D w r S a β =
      mse M (mix S (fun i => (a i).re) (shifted D w r)) (fun _ => β.re) +
      mse M (mix S (fun i => (a i).im) (shifted D w r)) (fun _ => β.im) := by
  simp only [risk, Complex.sq_norm, Complex.normSq_apply]
  simp only [mse, mix, avg,
    Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, sq, sum_add_distrib, add_div]

/-- All complex coefficients and the intercept may depend on the center. -/
theorem complex_lower {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r H : ℤ) (S : Finset ℤ)
    (hS : ∀ i ∈ S, -H ≤ i ∧ i ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1)
    (a : ℤ → ℂ) (β : ℂ) :
    (∑ i ∈ S, ‖a i‖ ^ 2) * (1 / 8 - floorCost M S P D w) ≤ risk M D w r S a β := by
  have h : (∑ i ∈ S, ‖a i‖ ^ 2) =
      weightSq S (fun i => (a i).re) + weightSq S (fun i => (a i).im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [weightSq, sum_add_distrib, sq]
  rw [h, add_mul, risk_eq]
  exact add_le_add (real_lower hM P D hPD hD w r H S hS hP _ _)
    (real_lower hM P D hPD hD w r H S hS hP _ _)

/-- IP-40 finite full-neighborhood floor for every reoptimized complex predictor. -/
theorem prediction_eighth_floor {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r H : ℤ) (S : Finset ℤ)
    (hS : ∀ i ∈ S, -H ≤ i ∧ i ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1)
    (a : ℤ → ℂ) (β : ℂ) (h0 : 0 ∈ S) (ha : a 0 = 1) :
    1 / 8 - floorCost M S P D w ≤ risk M D w r S a β := by
  by_cases h : 0 ≤ 1 / 8 - floorCost M S P D w
  · have h₁ : 1 ≤ ∑ i ∈ S, ‖a i‖ ^ 2 := by
      simpa [ha] using single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) h0
    exact (le_mul_of_one_le_left h h₁).trans (complex_lower hM P D hPD hD w r H S hS hP a β)
  · exact (not_le.mp h).le.trans (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg M))


/-- The actual optimization set, with arbitrary intercept and a center coefficient of one. -/
def scores (M : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) (S : Finset ℤ) : Set ℝ :=
  {x | ∃ (a : ℤ → ℂ) (β : ℂ), a 0 = 1 ∧ risk M D w r S a β = x}

/-- The exact infimum over complex predictors. -/
def optimum (M : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) (S : Finset ℤ) : ℝ :=
  sInf (scores M D w r S)

private lemma constant_score (M : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (r : ℤ) (S : Finset ℤ)
    (h0 : 0 ∈ S) (c : ℝ) :
    mse M (window D w r) (fun _ => c) ∈ scores M D w r S := by
  refine ⟨(fun i => if i = 0 then 1 else 0), (c : ℂ), by simp, ?_⟩
  unfold risk mse
  congr 1
  funext t
  have h : (∑ i ∈ S, (if i = 0 then (1 : ℂ) else 0) * (shifted D w r i t : ℂ)) =
      (window D w r t : ℂ) := by
    simp [h0, shifted]
  rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Two-sided comparison to 1/8 for the true infimum, with all finite errors exposed. -/
theorem optimum_bounds {M : ℕ} (hM : 0 < M) (P D : Finset ℕ) (hPD : P ⊆ D)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) (r H : ℤ) (S : Finset ℤ) (h0 : 0 ∈ S)
    (hS : ∀ i ∈ S, -H ≤ i ∧ i ≤ H)
    (hP : ∀ p ∈ P, 2 * H < (p : ℤ) ∧ Int.gcd (p : ℤ) 2 = 1) :
    1 / 8 - floorCost M S P D w ≤ optimum M D w r S ∧
    optimum M D w r S ≤ 1 / 8 + (budget M D D w + |diagMass D w 0 - 1 / 8|) := by
  have hmem := constant_score M D w r S h0 (avg M (window D w r))
  have hbound : 1 / 8 - floorCost M S P D w ∈ lowerBounds (scores M D w r S) := by
    rintro _ ⟨a, β, ha, rfl⟩
    exact prediction_eighth_floor hM P D hPD hD w r H S hS hP a β h0 ha
  refine ⟨le_csInf ⟨_, hmem⟩ hbound, (csInf_le ⟨_, hbound⟩ hmem).trans ?_⟩
  linarith only [(abs_le.mp (constant_eighth_error hM D hD w r)).2]

end IP40.Windows

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Finset BigOperators

namespace T4Variance

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

theorem merge_reflect (N : ℕ) (U L : Finset ℕ) (hL : ∀ x ∈ L, 2 * x < N)
    (hU : L ∪ L.image (fun x => N - x) ⊆ U)
    (c Λ s : ℕ → ℝ)
    (hs0 : ∀ x ∈ U, x ∉ L ∪ L.image (fun x => N - x) → s x = 0)
    (hsym : ∀ x ∈ L, s (N - x) = - s x) :
    (∑ x ∈ U, c x * (Λ x * (1 + s x))) - ∑ x ∈ U, c x * Λ x
      = ∑ x ∈ L, s x * (c x * Λ x - c (N - x) * Λ (N - x)) := by
  have h1 : (∑ x ∈ U, c x * (Λ x * (1 + s x))) - ∑ x ∈ U, c x * Λ x
      = ∑ x ∈ U, c x * Λ x * s x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have h2 : ∑ x ∈ L ∪ L.image (fun x => N - x), c x * Λ x * s x = ∑ x ∈ U, c x * Λ x * s x :=
    Finset.sum_subset hU (fun x hx hx' => by rw [hs0 x hx hx']; ring)
  rw [h1, ← h2]
  have hdisj : Disjoint L (L.image (fun x => N - x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := hL y hy; have := hL (N - y) hx; omega
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (fun x => N - x) (L : Set ℕ) := by
    intro x hx y hy hxy
    have := hL x hx; have := hL y hy; simp only at hxy; omega
  rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [hsym x hx]; ring

theorem dev_zero_of_vanish (N : ℕ) (U L : Finset ℕ) (hL : ∀ x ∈ L, 2 * x < N)
    (hU : L ∪ L.image (fun x => N - x) ⊆ U) (c Λ s : ℕ → ℝ)
    (hs0 : ∀ x ∈ U, x ∉ L ∪ L.image (fun x => N - x) → s x = 0)
    (hsym : ∀ x ∈ L, s (N - x) = - s x)
    (hc : ∀ x ∈ L, c x = 0 ∧ c (N - x) = 0) :
    (∑ x ∈ U, c x * (Λ x * (1 + s x))) - ∑ x ∈ U, c x * Λ x = 0 := by
  rw [merge_reflect N U L hL hU c Λ s hs0 hsym]
  exact Finset.sum_eq_zero (fun x hx => by rw [(hc x hx).1, (hc x hx).2]; ring)

lemma merged_sq_le_two (u v : ℝ) : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u + v)]

lemma merged_sq_le_of_nonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u - v) ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [mul_nonneg hu hv]

theorem merge_reflect_center (N : ℕ) (U L : Finset ℕ) (z : ℕ) (hz : z ∈ U)
    (hL : ∀ x ∈ L, 2 * x < N) (hU : L ∪ L.image (fun x => N - x) ⊆ U)
    (hzL : z ∉ L ∪ L.image (fun x => N - x))
    (c Λ s : ℕ → ℝ)
    (hs0 : ∀ x ∈ U, x ∉ L ∪ L.image (fun x => N - x) → s x = 0)
    (hsym : ∀ x ∈ L, s (N - x) = - s x) :
    (∑ x ∈ U, c x * (if x = z then 0 else Λ x * (1 + s x))) - ∑ x ∈ U, c x * Λ x
      = (∑ x ∈ L, s x * (c x * Λ x - c (N - x) * Λ (N - x))) - c z * Λ z := by
  have hsz : s z = 0 := hs0 z hz hzL
  have hpt : ∀ x ∈ U, c x * (if x = z then 0 else Λ x * (1 + s x))
      = c x * (Λ x * (1 + s x)) - (if x = z then c z * Λ z else 0) := by
    intro x _
    by_cases h : x = z
    · rw [h]; simp [hsz]
    · simp [h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', ite_eq_left hz]
  rw [← merge_reflect N U L hL hU c Λ s hs0 hsym]
  ring

lemma pair_product_zero (u v : ℝ) (b : Bool) : (u * (1 + sgn b)) * (v * (1 - sgn b)) = 0 := by
  cases b <;> simp [sgn]

section Cube
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def X (b : ι → ℝ) (ε : ι → Bool) : ℝ := ∑ j, sgn (ε j) * b j

def flipAt (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun ε := Function.update ε i (!ε i)
  invFun ε := Function.update ε i (!ε i)
  left_inv ε := by
    funext k; by_cases h : k = i
    · subst h; simp
    · simp [h]
  right_inv ε := by
    funext k; by_cases h : k = i
    · subst h; simp
    · simp [h]

lemma sum_sgn_mul_sgn_ne (i j : ι) (hij : i ≠ j) :
    ∑ ε : ι → Bool, sgn (ε i) * sgn (ε j) = 0 := by
  have h := Equiv.sum_comp (flipAt i) (fun ε => sgn (ε i) * sgn (ε j))
  have hji : j ≠ i := fun h => hij h.symm
  have key : ∀ ε : ι → Bool, sgn ((flipAt i ε) i) * sgn ((flipAt i ε) j)
      = -(sgn (ε i) * sgn (ε j)) := by
    intro ε
    simp only [flipAt, Equiv.coe_fn_mk, Function.update_apply, ite_true, hji, ite_false, sgn_not]
    ring
  simp only [key, Finset.sum_neg_distrib] at h
  linarith

lemma sum_sgn_mul_sgn (i j : ι) :
    ∑ ε : ι → Bool, sgn (ε i) * sgn (ε j) = if i = j then (2:ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h; simp [sgn_sq, Fintype.card_bool]
  · exact sum_sgn_mul_sgn_ne i j h

theorem second_moment (b : ι → ℝ) :
    ∑ ε : ι → Bool, X b ε ^ 2 = 2 ^ Fintype.card ι * ∑ j, b j ^ 2 := by
  have hexp : ∀ ε : ι → Bool, X b ε ^ 2
      = ∑ i, ∑ j, b i * b j * (sgn (ε i) * sgn (ε j)) := by
    intro ε; rw [X, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  simp_rw [hexp]
  calc ∑ ε : ι → Bool, ∑ i, ∑ j, b i * b j * (sgn (ε i) * sgn (ε j))
      = ∑ i, ∑ j, b i * b j * ∑ ε : ι → Bool, (sgn (ε i) * sgn (ε j)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ i, b i * b i * 2 ^ Fintype.card ι := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp_rw [sum_sgn_mul_sgn]; simp
    _ = 2 ^ Fintype.card ι * ∑ j, b j ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)

theorem fiber_merge {κ : Type*} [Fintype κ] (π : κ → ι) (w : κ → ℝ) (ε : ι → Bool) :
    ∑ k, sgn (ε (π k)) * w k = X (fun i => ∑ k : {k // π k = i}, w k) ε := by
  rw [X, ← Fintype.sum_fiberwise π (fun k => sgn (ε (π k)) * w k)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [k.2]

theorem merged_variance {κ : Type*} [Fintype κ] (π : κ → ι) (w : κ → ℝ) :
    ∑ ε : ι → Bool, (∑ k, sgn (ε (π k)) * w k) ^ 2
      = 2 ^ Fintype.card ι * ∑ i, (∑ k : {k // π k = i}, w k) ^ 2 := by
  simp_rw [fiber_merge π w]; exact second_moment _

theorem shared_coin (L : ℕ) (b : Bool) : (∑ _k : Fin L, sgn b) ^ 2 = (L : ℝ) ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  cases b <;> simp [sgn]

lemma exp_add_exp_neg_le (x : ℝ) : Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at h; linarith

theorem mgf_identity (b : ι → ℝ) (t : ℝ) :
    ∑ ε : ι → Bool, Real.exp (t * X b ε)
      = ∏ j, (Real.exp (t * b j) + Real.exp (-(t * b j))) := by
  have h1 : ∀ ε : ι → Bool, Real.exp (t * X b ε)
      = ∏ j, Real.exp (t * (sgn (ε j) * b j)) := by
    intro ε; rw [X, Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j (c : Bool) => Real.exp (t * (sgn c * b j)))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [sgn, mul_neg]

theorem mgf_le (b : ι → ℝ) (t : ℝ) :
    ∑ ε : ι → Bool, Real.exp (t * X b ε)
      ≤ 2 ^ Fintype.card ι * Real.exp (t ^ 2 * (∑ j, b j ^ 2) / 2) := by
  rw [mgf_identity]
  calc ∏ j, (Real.exp (t * b j) + Real.exp (-(t * b j)))
      ≤ ∏ j : ι, 2 * Real.exp ((t * b j) ^ 2 / 2) :=
        by gcongr with j; exact exp_add_exp_neg_le _
    _ = 2 ^ Fintype.card ι * Real.exp (t ^ 2 * (∑ j, b j ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)

theorem hoeffding_count (b : ι → ℝ) (s t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter (fun ε : ι → Bool => s ≤ X b ε)).card : ℝ) * Real.exp (t * s)
      ≤ 2 ^ Fintype.card ι * Real.exp (t ^ 2 * (∑ j, b j ^ 2) / 2) := by
  refine le_trans ?_ (mgf_le b t)
  calc ((univ.filter (fun ε : ι → Bool => s ≤ X b ε)).card : ℝ) * Real.exp (t * s)
      = ∑ ε ∈ univ.filter (fun ε : ι → Bool => s ≤ X b ε), Real.exp (t * s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ε ∈ univ.filter (fun ε : ι → Bool => s ≤ X b ε), Real.exp (t * X b ε) := by
        refine Finset.sum_le_sum (fun ε hε => ?_)
        rw [Finset.mem_filter] at hε
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hε.2 ht)
    _ ≤ ∑ ε : ι → Bool, Real.exp (t * X b ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)

theorem hoeffding_tail (b : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) (hV : 0 < ∑ j, b j ^ 2) :
    ((univ.filter (fun ε : ι → Bool => s ≤ X b ε)).card : ℝ)
      ≤ 2 ^ Fintype.card ι * Real.exp (-(s ^ 2 / (2 * ∑ j, b j ^ 2))) := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∑ j, b j ^ 2 := ⟨_, rfl⟩
  rw [← hVdef] at hV ⊢
  have hV0 : V ≠ 0 := hV.ne'
  have h := hoeffding_count b s (s / V) (div_nonneg hs hV.le)
  rw [← hVdef] at h
  have e1 : (s / V) * s = s ^ 2 / V := by ring
  have e2 : (s / V) ^ 2 * V / 2 = s ^ 2 / (2 * V) := by field_simp
  rw [e1, e2] at h
  have hexp : Real.exp (-(s ^ 2 / (2 * V))) = Real.exp (s ^ 2 / (2 * V)) / Real.exp (s ^ 2 / V) := by
    rw [← Real.exp_sub]; congr 1; field_simp; ring
  rw [hexp, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h

theorem hoeffding_two_sided (b : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) (hV : 0 < ∑ j, b j ^ 2) :
    ((univ.filter (fun ε : ι → Bool => s ≤ |X b ε|)).card : ℝ)
      ≤ 2 * (2 ^ Fintype.card ι * Real.exp (-(s ^ 2 / (2 * ∑ j, b j ^ 2)))) := by
  have hneg : ∀ ε, X (fun j => - b j) ε = - X b ε := by
    intro ε; simp [X, Finset.sum_neg_distrib]
  have hV' : (∑ j, (- b j) ^ 2) = ∑ j, b j ^ 2 := by simp
  have h1 := hoeffding_tail b s hs hV
  have h2 := hoeffding_tail (fun j => - b j) s hs (by simpa using hV)
  simp only [neg_sq] at h2
  have hsub : univ.filter (fun ε : ι → Bool => s ≤ |X b ε|) ⊆
      univ.filter (fun ε : ι → Bool => s ≤ X b ε) ∪
        univ.filter (fun ε : ι → Bool => s ≤ X (fun j => - b j) ε) := by
    intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hneg] at hε ⊢
    exact le_abs.mp hε
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : ((univ.filter (fun ε : ι → Bool => s ≤ |X b ε|)).card : ℝ)
      ≤ ((univ.filter (fun ε : ι → Bool => s ≤ X b ε)).card : ℝ)
        + ((univ.filter (fun ε : ι → Bool => s ≤ X (fun j => - b j) ε)).card : ℝ) := by
    exact_mod_cast hc
  linarith

theorem exists_good_orientation {μ : Type*} [Fintype μ] (b : μ → ι → ℝ) (s : μ → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hV : ∀ i, 0 < ∑ j, b i j ^ 2)
    (hsum : ∑ i, 2 * Real.exp (-(s i ^ 2 / (2 * ∑ j, b i j ^ 2))) < 1) :
    ∃ ε : ι → Bool, ∀ i, |X (b i) ε| < s i := by
  by_contra hcon
  push Not at hcon
  have hcover : (univ : Finset (ι → Bool)) ⊆
      univ.biUnion (fun i => univ.filter (fun ε : ι → Bool => s i ≤ |X (b i) ε|)) := by
    intro ε _
    obtain ⟨i, hi⟩ := hcon ε
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcardR : ((univ : Finset (ι → Bool)).card : ℝ)
      ≤ ∑ i, ((univ.filter (fun ε : ι → Bool => s i ≤ |X (b i) ε|)).card : ℝ) := by
    exact_mod_cast hcard
  have hU : ((univ : Finset (ι → Bool)).card : ℝ) = 2 ^ Fintype.card ι := by
    simp [Finset.card_univ]
  have hbound : ∑ i, ((univ.filter (fun ε : ι → Bool => s i ≤ |X (b i) ε|)).card : ℝ)
      ≤ ∑ i, 2 * (2 ^ Fintype.card ι * Real.exp (-(s i ^ 2 / (2 * ∑ j, b i j ^ 2)))) :=
    Finset.sum_le_sum (fun i _ => hoeffding_two_sided (b i) (s i) (hs i) (hV i))
  have hfinal : ∑ i, 2 * (2 ^ Fintype.card ι * Real.exp (-(s i ^ 2 / (2 * ∑ j, b i j ^ 2))))
      = 2 ^ Fintype.card ι * ∑ i, 2 * Real.exp (-(s i ^ 2 / (2 * ∑ j, b i j ^ 2))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hpos : (0:ℝ) < 2 ^ Fintype.card ι := by positivity
  nlinarith [mul_lt_mul_of_pos_left hsum hpos]

theorem exists_good_orientation_log {μ : Type*} [Fintype μ] [Nonempty μ] (b : μ → ι → ℝ)
    (hV : ∀ i, 0 < ∑ j, b i j ^ 2) :
    ∃ ε : ι → Bool, ∀ i,
      |X (b i) ε| < Real.sqrt (2 * (∑ j, b i j ^ 2) * Real.log (4 * Fintype.card μ)) := by
  have hM : (0:ℝ) < Fintype.card μ := by exact_mod_cast Fintype.card_pos
  have hM1 : (1:ℝ) ≤ Fintype.card μ := by exact_mod_cast Fintype.card_pos
  have hM0 : (Fintype.card μ : ℝ) ≠ 0 := hM.ne'
  have hlog : 0 ≤ Real.log (4 * Fintype.card μ) := Real.log_nonneg (by linarith)
  apply exists_good_orientation b _ (fun i => Real.sqrt_nonneg _) hV
  have hterm : ∀ i, 2 * Real.exp (-(Real.sqrt (2 * (∑ j, b i j ^ 2)
      * Real.log (4 * Fintype.card μ)) ^ 2 / (2 * ∑ j, b i j ^ 2)))
      = 1 / (2 * Fintype.card μ) := by
    intro i
    have hVi := (hV i).ne'
    rw [Real.sq_sqrt (mul_nonneg (by have := hV i; positivity) hlog)]
    rw [show 2 * (∑ j, b i j ^ 2) * Real.log (4 * Fintype.card μ) / (2 * ∑ j, b i j ^ 2)
        = Real.log (4 * Fintype.card μ) by field_simp]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_lt_one (by positivity)]
  linarith

end Cube
end T4Variance

#print axioms T4Variance.merge_reflect
#print axioms T4Variance.dev_zero_of_vanish
#print axioms T4Variance.merge_reflect_center
#print axioms T4Variance.pair_product_zero
#print axioms T4Variance.second_moment
#print axioms T4Variance.merged_variance
#print axioms T4Variance.shared_coin
#print axioms T4Variance.hoeffding_two_sided
#print axioms T4Variance.exists_good_orientation
#print axioms T4Variance.exists_good_orientation_log

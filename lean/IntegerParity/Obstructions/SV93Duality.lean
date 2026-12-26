import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-93. Polynomial duality, Butterworth rational filtering, Ω-layer vanishing, and PSD kernel compression

Self-contained algebraic, arithmetic, and finite-dimensional linear algebra
foundations backing Track C:
- Exact polynomial duality identity and pointwise upper bracket for lookup MSE;
- Asymmetric Butterworth rational filter bounds and strict monotonicity;
- Prime-factor multiplicity (`Ω`) diagonal vanishing on `(k - 1)`-factor layers;
- Exact kernel identification and Grassmann `Module.finrank` lower bound for a
  symmetric PSD operator compressed to a subspace of codimension `r`.
-/

noncomputable section
open scoped InnerProductSpace

namespace SV93.Duality

/-! ## 1. Polynomial duality bracket for lookup MSE -/

/-- Exact polynomial duality identity underlying Track C Theorem C1.2. -/
theorem polynomial_duality_identity (w a : ℝ) :
    (w - 1 / 2) ^ 2 = (w - a) * (w - 1) + a * w + (1 / 4 - a) := by
  ring

/-- Pointwise upper bound on `e * (w - a) * (w - 1)` for `e ∈ [0, 1]`, `a ∈ (0, 1/2)`, `w ∈ [0, 1]`. -/
theorem polynomial_duality_upper_pointwise {e a w : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    e * ((w - a) * (w - 1)) ≤ if w ≤ a then (w - a) * (w - 1) else 0 := by
  have _ := ha0
  have _ := ha1
  have _ := hw0
  by_cases hwa : w ≤ a
  · rw [ite_eq_left hwa]
    have hnn : 0 ≤ (w - a) * (w - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith
  · rw [ite_eq_right hwa]
    have hgt : a < w := not_le.mp hwa
    have hnp : (w - a) * (w - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith

/-- Combined pointwise polynomial duality inequality on `e * (w - 1/2)^2`. -/
theorem polynomial_duality_bracket_pointwise {e a w : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    e * (w - 1 / 2) ^ 2 ≤
      a * (e * w) + (1 / 4 - a) * e + (if w ≤ a then (w - a) * (w - 1) else 0) := by
  have hid := polynomial_duality_identity w a
  have hup := polynomial_duality_upper_pointwise he0 he1 ha0 ha1 hw0 hw1
  nlinarith

/-- Optimal choice `a = γ / 2` yields the exact Track C Theorem C1.2 upper and lower
quadratic brackets `γ(2 - γ)/8` and `γ²/8`. -/
theorem polynomial_duality_opt_quad (γ : ℝ) :
    (γ / 2) * (γ / 2) + (1 / 4 - γ / 2) * γ + (γ / 2) ^ 2 / 2 = γ * (2 - γ) / 8 ∧
    1 / 8 - (1 - γ) * (2 - (1 - γ)) / 8 = γ ^ 2 / 8 := by
  constructor <;> ring

/-! ## 2. Asymmetric Butterworth rational filter bounds -/

/-- Degree-`k` asymmetric Butterworth rational filter `R_k(t) = 1 / (1 + (t / δ)^k)`. -/
def butterworth (δ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  1 / (1 + (t / δ) ^ k)

/-- Uniform pointwise bounds for `butterworth δ k` on `[0, ∞)`, `[0, δ]`, and `[g, ∞)`. -/
theorem butterworth_bounds {δ g : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδg : δ < g) (hk : 1 ≤ k) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ butterworth δ k t ∧ butterworth δ k t ≤ 1) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ δ → 1 / 2 ≤ butterworth δ k t) ∧
    (∀ t : ℝ, g ≤ t → butterworth δ k t ≤ (δ / g) ^ k) := by
  have _ := hk
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hpow : 0 ≤ (t / δ) ^ k := pow_nonneg (div_nonneg ht hδ.le) k
    have hden : 1 ≤ 1 + (t / δ) ^ k := by linarith
    have hden_pos : 0 < 1 + (t / δ) ^ k := by linarith
    refine ⟨div_nonneg zero_le_one hden_pos.le, ?_⟩
    unfold butterworth
    exact (div_le_one hden_pos).mpr hden
  · intro t ht htδ
    have hq0 : 0 ≤ t / δ := div_nonneg ht hδ.le
    have hq1 : t / δ ≤ 1 := (div_le_one hδ).mpr htδ
    have hpow : (t / δ) ^ k ≤ 1 := by
      simpa using pow_le_pow_left₀ hq0 hq1 k
    have hden_pos : 0 < 1 + (t / δ) ^ k := by linarith [pow_nonneg hq0 k]
    unfold butterworth
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  · intro t hgt
    have hg : 0 < g := hδ.trans hδg
    have hq_le : g / δ ≤ t / δ := div_le_div_of_nonneg_right hgt hδ.le
    have hq_pos : 0 < g / δ := div_pos hg hδ
    have hpow_le : (g / δ) ^ k ≤ (t / δ) ^ k := pow_le_pow_left₀ hq_pos.le hq_le k
    have hpow_pos : 0 < (g / δ) ^ k := pow_pos hq_pos k
    have hstep : 1 / (1 + (t / δ) ^ k) ≤ 1 / (g / δ) ^ k :=
      one_div_le_one_div_of_le hpow_pos (by linarith)
    have hinv : 1 / (g / δ) ^ k = (δ / g) ^ k := by
      rw [one_div, ← inv_pow, inv_div]
    unfold butterworth
    rwa [hinv] at hstep

/-- For `k ≥ 1`, `butterworth δ k` is strictly decreasing on `[0, ∞)`. -/
theorem butterworth_strict_antitone {δ : ℝ} {k : ℕ} (hδ : 0 < δ) (hk : 1 ≤ k)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂) :
    butterworth δ k t₂ < butterworth δ k t₁ := by
  have hq₁ : 0 ≤ t₁ / δ := div_nonneg ht₁ hδ.le
  have hq12 : t₁ / δ < t₂ / δ := div_lt_div_of_pos_right h12 hδ
  have hpow : (t₁ / δ) ^ k < (t₂ / δ) ^ k :=
    pow_lt_pow_left₀ hq12 hq₁ (by omega : k ≠ 0)
  have hden₁ : 0 < 1 + (t₁ / δ) ^ k := by linarith [pow_nonneg hq₁ k]
  unfold butterworth
  exact one_div_lt_one_div_of_lt hden₁ (by linarith)

/-! ## 3. Prime-factor multiplicity (`Ω`) diagonal vanishing on `(k - 1)`-factor layers -/

/-- Multiplying any positive integer `m` by `j ≥ 2` strictly increases the total number
of prime factors counted with multiplicity. -/
theorem omega_mul_gt {m j : ℕ} (hj : 2 ≤ j) (hm : 1 ≤ m) :
    m.primeFactorsList.length + 1 ≤ (j * m).primeFactorsList.length := by
  have hj0 : j ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hperm := Nat.perm_primeFactorsList_mul hj0 hm0
  have hlen : (j * m).primeFactorsList.length =
      j.primeFactorsList.length + m.primeFactorsList.length := by
    rw [hperm.length_eq, List.length_append]
  have hne_nil : j.primeFactorsList ≠ [] := by
    intro hnil
    rcases (Nat.primeFactorsList_eq_nil j).mp hnil with rfl | rfl <;> omega
  have hj_pos : 1 ≤ j.primeFactorsList.length := by
    cases h : j.primeFactorsList with
    | nil => exact False.elim (hne_nil h)
    | cons _ _ => simp
  omega

/-- Track C Step 4 diagonal vanishing: if `n = j * m` with `j ≥ 2`, `m ≥ 1`, and
`Ω(m) = k - 1`, then `Ω(n) ≥ k`, so `n` cannot belong to the `(k - 1)`-factor layer. -/
theorem omega_diagonal_vanishing {m j n k : ℕ}
    (hj : 2 ≤ j) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hn : n = j * m) (hmk : m.primeFactorsList.length = k - 1) :
    k ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≠ k - 1 := by
  have hgt := omega_mul_gt hj hm
  rw [← hn, hmk] at hgt
  omega

/-! ## 4. Finite-dimensional PSD kernel identification and Grassmann lower bound -/

/-- General finite-dimensional Grassmann lower bound: intersecting a subspace `U`
with a subspace `W` of codimension at most `r` loses at most `r` dimensions. -/
theorem submodule_inf_finrank_ge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V) {r : ℕ}
    (hcodim : Module.finrank K (V ⧸ W) ≤ r) :
    Module.finrank K U - r ≤ Module.finrank K ↥(U ⊓ W) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup : Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K V := Submodule.finrank_le (U ⊔ W)
  have hquot := Submodule.finrank_quotient_add_finrank W
  omega

/-- Elementary Cauchy–Schwarz kernel characterization for a symmetric PSD operator on a
real inner product space (no spectral theorem needed): `⟪B₀ x, x⟫ = 0 ↔ B₀ x = 0`. -/
theorem psd_inner_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B₀ : V →ₗ[ℝ] V)
    (hSymm : ∀ x y : V, ⟪B₀ x, y⟫_ℝ = ⟪x, B₀ y⟫_ℝ)
    (hPSD : ∀ x : V, 0 ≤ ⟪B₀ x, x⟫_ℝ) (x : V) :
    ⟪B₀ x, x⟫_ℝ = 0 ↔ B₀ x = 0 := by
  constructor
  · intro hx0
    by_contra hne
    set y := B₀ x
    set a := ⟪y, y⟫_ℝ
    set b := ⟪B₀ y, y⟫_ℝ
    have ha : 0 < a := real_inner_self_pos.mpr hne
    have hb : 0 ≤ b := hPSD y
    have hb1 : 0 < b + 1 := by linarith
    set t : ℝ := -a / (b + 1)
    have hquad : 0 ≤ ⟪B₀ (x + t • y), x + t • y⟫_ℝ := hPSD (x + t • y)
    have hexpand : ⟪B₀ (x + t • y), x + t • y⟫_ℝ =
        ⟪B₀ x, x⟫_ℝ + 2 * t * a + t ^ 2 * b := by
      have h1 : B₀ (x + t • y) = y + t • B₀ y := by
        rw [map_add, map_smul]
      rw [h1, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hxy : ⟪B₀ y, x⟫_ℝ = a := by
        rw [hSymm y x]
      have hxy2 : ⟪y, x⟫_ℝ = ⟪B₀ x, x⟫_ℝ := rfl
      rw [hxy, hxy2]
      ring
    rw [hexpand, hx0, zero_add] at hquad
    have hval : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      dsimp [t]
      field_simp [hb1.ne']
      ring
    rw [hval] at hquad
    have hneg : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith
      · positivity
    linarith
  · intro h0
    rw [h0, inner_zero_left]

/-- Exact kernel identification for compressing a symmetric PSD operator `B₀` to a
subspace `W` via orthogonal projection `P`: `ker(P ∘ B₀ ∘ ι_W)` maps onto `ker B₀ ⊓ W`. -/
theorem psd_compression_ker_map_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B₀ : V →ₗ[ℝ] V) (W : Submodule ℝ V) (P : V →ₗ[ℝ] W)
    (hSymm : ∀ x y : V, ⟪B₀ x, y⟫_ℝ = ⟪x, B₀ y⟫_ℝ)
    (hPSD : ∀ x : V, 0 ≤ ⟪B₀ x, x⟫_ℝ)
    (hProj : ∀ (v : V) (w : W), ⟪(P v : V), (w : V)⟫_ℝ = ⟪v, (w : V)⟫_ℝ) :
    Submodule.map W.subtype (LinearMap.ker (P.comp (B₀.comp W.subtype))) =
      LinearMap.ker B₀ ⊓ W := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.coe_subtype, Submodule.mem_inf]
  constructor
  · rintro ⟨w, hw0, rfl⟩
    refine ⟨?_, w.2⟩
    have hinner : ⟪B₀ (w : V), (w : V)⟫_ℝ = 0 := by
      rw [← hProj (B₀ (w : V)) w, hw0]
      simp
    exact (psd_inner_eq_zero_iff B₀ hSymm hPSD (w : V)).mp hinner
  · rintro ⟨hker, hvW⟩
    refine ⟨⟨v, hvW⟩, ?_, rfl⟩
    simp [hker]

/-- Track C Theorem C2.1(3): compressing a symmetric PSD operator `B₀` on `V` to a
subspace `W ⊆ V` of codimension at most `r` via orthogonal projection `P` satisfies
`finrank (ker (P ∘ B₀ ∘ ι_W)) = finrank (ker B₀ ⊓ W) ≥ finrank (ker B₀) - r`. -/
theorem subspace_kernel_dim_lower {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (B₀ : V →ₗ[ℝ] V) (W : Submodule ℝ V) (P : V →ₗ[ℝ] W)
    (hSymm : ∀ x y : V, ⟪B₀ x, y⟫_ℝ = ⟪x, B₀ y⟫_ℝ)
    (hPSD : ∀ x : V, 0 ≤ ⟪B₀ x, x⟫_ℝ)
    (hProj : ∀ (v : V) (w : W), ⟪(P v : V), (w : V)⟫_ℝ = ⟪v, (w : V)⟫_ℝ)
    {r : ℕ} (hcodim : Module.finrank ℝ (V ⧸ W) ≤ r) :
    Module.finrank ℝ (LinearMap.ker (P.comp (B₀.comp W.subtype))) =
      Module.finrank ℝ ↥(LinearMap.ker B₀ ⊓ W) ∧
    Module.finrank ℝ (LinearMap.ker B₀) - r ≤
      Module.finrank ℝ ↥(LinearMap.ker B₀ ⊓ W) := by
  have hmap := psd_compression_ker_map_eq B₀ W P hSymm hPSD hProj
  have heq : Module.finrank ℝ (LinearMap.ker (P.comp (B₀.comp W.subtype))) =
      Module.finrank ℝ ↥(LinearMap.ker B₀ ⊓ W) := by
    rw [← hmap]
    exact (Submodule.finrank_map_subtype_eq W _).symm
  exact ⟨heq, submodule_inf_finrank_ge (LinearMap.ker B₀) W hcodim⟩

end SV93.Duality

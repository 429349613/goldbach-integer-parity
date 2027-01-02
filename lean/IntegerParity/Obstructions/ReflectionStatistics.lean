import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

open Finset BigOperators

namespace Inverse

theorem no_certificate {X Y : Type*} (D : X → Y) (P : X → Prop) (Φ : Y → Prop)
    (sound : ∀ x, Φ (D x) → P x) (a b : X) (hD : D a = D b) (hb : ¬ P b) : ¬ Φ (D a) :=
  fun h => hb (sound b (hD ▸ h))

theorem twisted_bilinear (S T : Finset ℕ) (α β c lam : ℕ → ℝ)
    (hmul : ∀ m k, lam (m * k) = lam m * lam k) :
    (∑ m ∈ S, ∑ k ∈ T, α m * β k * (c (m * k) * (1 + lam (m * k))))
      = (∑ m ∈ S, ∑ k ∈ T, α m * β k * c (m * k))
        + ∑ m ∈ S, ∑ k ∈ T, (lam m * α m) * (lam k * β k) * c (m * k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hmul]; ring

theorem twist_of_lam (x : ℝ) (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with h | h <;> subst h <;> norm_num

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem orient_kills (b : Bool) : (1 + sgn b) * (1 - sgn b) = 0 := by
  cases b <;> simp [sgn]

theorem avg_generic (m : ℕ) (S : Finset (Fin m)) :
    (∑ ε : Fin m → Bool, ∏ i ∈ S, (1 + sgn (ε i))) = 2 ^ m := by
  have h1 : ∀ ε : Fin m → Bool, (∏ i ∈ S, (1 + sgn (ε i)))
      = ∏ i : Fin m, (if i ∈ S then (1 + sgn (ε i)) else 1) := by
    intro ε
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ S then (1 + sgn b) else 1)]
  have h2 : ∀ i : Fin m, (∑ b : Bool, (if i ∈ S then (1 + sgn b) else (1:ℝ))) = 2 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, sgn]; norm_num
  simp_rw [h2]
  simp

theorem avg_diag (b : Bool) : (1 + sgn b) ^ 2 + (1 + sgn (!b)) ^ 2 = 2 * 2 := by
  cases b <;> simp [sgn] <;> norm_num

theorem pinning (P G : Finset ℕ) (a : ℕ → ℝ) (hGP : G ⊆ P) (hlt : G.card < P.card)
    (hzero : ∀ p ∈ G, a p = 0) (hmass : (∑ p ∈ P, a p) = P.card) :
    (P.card : ℝ) + G.card ≤ ∑ p ∈ P, a p ^ 2 := by
  set R := P \ G with hR
  have hsplit : (∑ p ∈ P, a p) = ∑ p ∈ R, a p := by
    rw [← Finset.sum_sdiff hGP]
    have : (∑ p ∈ G, a p) = 0 := Finset.sum_eq_zero hzero
    rw [this, add_zero]
  have hcs : (∑ p ∈ R, a p) ^ 2 ≤ (R.card : ℝ) * ∑ p ∈ R, a p ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have hRsub : (∑ p ∈ R, a p ^ 2) ≤ ∑ p ∈ P, a p ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
  have hRc : (R.card : ℝ) = P.card - G.card := by
    rw [hR, Finset.card_sdiff_of_subset hGP]
    have : G.card ≤ P.card := le_of_lt hlt
    push_cast [this]; ring
  have hpos : (0:ℝ) < P.card - G.card := by
    have : (G.card : ℝ) < P.card := by exact_mod_cast hlt
    linarith
  set Q := ∑ p ∈ P, a p ^ 2
  have key : (P.card : ℝ) ^ 2 ≤ (P.card - G.card) * Q := by
    have := hcs; rw [← hsplit, hmass, hRc] at this
    nlinarith [mul_le_mul_of_nonneg_left hRsub (le_of_lt hpos)]
  by_contra hcon
  rw [not_le] at hcon
  have hg : (0:ℝ) ≤ G.card := by positivity
  nlinarith [mul_lt_mul_of_pos_left hcon hpos]

open Classical in
noncomputable def fT (T : Set ℕ) (n : ℕ) : ℤ :=
  (-1) ^ (n.factorization.sum fun p k => if p ∈ T then k else 0)

open Classical in
theorem fT_mul (T : Set ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    fT T (m * n) = fT T m * fT T n := by
  unfold fT
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index', pow_add]
  · intro p; simp
  · intro p k₁ k₂; split_ifs <;> simp

open Classical in
theorem fT_prime (T : Set ℕ) {p : ℕ} (hp : p.Prime) : fT T p = if p ∈ T then -1 else 1 := by
  unfold fT
  rw [hp.factorization, Finsupp.sum_single_index]
  · split_ifs <;> simp
  · simp

theorem divisor_sum_inj (a b : ℕ → ℝ)
    (h : ∀ n, 0 < n → (∑ d ∈ n.divisors, a d) = ∑ d ∈ n.divisors, b d) :
    ∀ n, 0 < n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have e := h n hn
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)] at e
    have hp : (∑ d ∈ n.properDivisors, a d) = ∑ d ∈ n.properDivisors, b d := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd' := Nat.mem_properDivisors.mp hd
      exact ih d hd'.2 (Nat.pos_of_dvd_of_pos hd'.1 hn)
    linarith

theorem certificate_excludes_adversary {ι κ : Type*} (s : Finset ι) (J : Finset κ)
    (t a : ι → ℝ) (w : κ → ι → ℝ) (y : κ → ℝ)
    (hmin : ∀ i ∈ s, (∑ j ∈ J, y j * w j i) ≤ t i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hpos : 0 < ∑ j ∈ J, y j * ∑ i ∈ s, w j i * a i) :
    0 < ∑ i ∈ s, t i * a i := by
  have : (∑ j ∈ J, y j * ∑ i ∈ s, w j i * a i) = ∑ i ∈ s, (∑ j ∈ J, y j * w j i) * a i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [this] at hpos
  calc (0:ℝ) < ∑ i ∈ s, (∑ j ∈ J, y j * w j i) * a i := hpos
    _ ≤ ∑ i ∈ s, t i * a i :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hmin i hi) (ha i hi))

end Inverse

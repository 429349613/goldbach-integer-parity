import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace ChenIdentity

open Finset

inductive MpKind
  | one
  | prime
  | comp
  deriving DecidableEq

structure Datum where
  k : ℕ
  v : ℕ
  t : MpKind

structure Datum.Valid (d : Datum) : Prop where
  k0_ne_one : d.k = 0 → d.t ≠ MpKind.one
  v_pos : 1 ≤ d.k → 1 ≤ d.v

noncomputable section

def rk0 (d : Datum) : ℝ := if d.k = 0 ∧ d.t = MpKind.prime then 1 else 0

def P2b (d : Datum) : ℝ := if d.k = 0 ∧ d.t = MpKind.comp then 1 else 0

def P2s (d : Datum) : ℝ := if d.k = 1 ∧ d.v = 1 ∧ d.t = MpKind.prime then 1 else 0

def O3 (d : Datum) : ℝ := if d.k = 1 ∧ d.v = 1 ∧ d.t = MpKind.comp then 1 else 0

def other (d : Datum) : ℝ := if d.k = 1 ∧ (2 ≤ d.v ∨ d.t = MpKind.one) then 1 else 0

def Neg (d : Datum) : ℝ := if 2 ≤ d.k then 1 - (d.k : ℝ) / 2 else 0

theorem pointwise (d : Datum) (hd : d.Valid) :
    1 - (d.k : ℝ) / 2 - O3 d / 2
      = rk0 d + P2s d / 2 + P2b d + Neg d + other d / 2 := by
  obtain ⟨k, v, t⟩ := d
  obtain ⟨h0, hv⟩ := hd
  simp only at h0 hv
  simp only [rk0, P2b, P2s, O3, other, Neg]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · cases t <;> simp_all
    · have hv1 := hv le_rfl
      rcases Nat.lt_or_ge v 2 with hv2 | hv2
      · obtain rfl : v = 1 := by omega
        cases t <;> norm_num
      · have hne : v ≠ 1 := by omega
        cases t <;> simp [hne, hv2] <;> norm_num
  · have h1 : k ≠ 0 := by omega
    have h2 : k ≠ 1 := by omega
    simp [h1, h2, hk]

theorem sum_identity {ι : Type*} (s : Finset ι) (d : ι → Datum) (w : ι → ℝ)
    (hd : ∀ i ∈ s, (d i).Valid) :
    (∑ i ∈ s, w i) - (1 / 2) * (∑ i ∈ s, w i * ((d i).k : ℝ)) - (1 / 2) * (∑ i ∈ s, w i * O3 (d i))
      = (∑ i ∈ s, w i * rk0 (d i)) + (1 / 2) * (∑ i ∈ s, w i * P2s (d i))
        + (∑ i ∈ s, w i * P2b (d i)) + (∑ i ∈ s, w i * Neg (d i))
        + (1 / 2) * (∑ i ∈ s, w i * other (d i)) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := pointwise (d i) (hd i hi)
  linear_combination (w i) * h

theorem one_add_sign_nonneg (l : ℝ) (hl : l = 1 ∨ l = -1) : 0 ≤ 1 + l := by
  rcases hl with rfl | rfl <;> norm_num

theorem sum_identity_twisted {ι : Type*} (s : Finset ι) (d : ι → Datum) (l : ι → ℝ)
    (hd : ∀ i ∈ s, (d i).Valid) :
    (∑ i ∈ s, (1 + l i)) - (1 / 2) * (∑ i ∈ s, (1 + l i) * ((d i).k : ℝ))
        - (1 / 2) * (∑ i ∈ s, (1 + l i) * O3 (d i))
      = (∑ i ∈ s, (1 + l i) * rk0 (d i)) + (1 / 2) * (∑ i ∈ s, (1 + l i) * P2s (d i))
        + (∑ i ∈ s, (1 + l i) * P2b (d i)) + (∑ i ∈ s, (1 + l i) * Neg (d i))
        + (1 / 2) * (∑ i ∈ s, (1 + l i) * other (d i)) :=
  sum_identity s d (fun i => 1 + l i) hd

theorem Neg_nonpos (d : Datum) : Neg d ≤ 0 := by
  unfold Neg
  split_ifs with h
  · have : (2 : ℝ) ≤ d.k := by exact_mod_cast h
    linarith
  · exact le_rfl

theorem other_nonneg (d : Datum) : 0 ≤ other d := by
  unfold other; split_ifs <;> norm_num

theorem sum_Neg_nonpos {ι : Type*} (s : Finset ι) (d : ι → Datum) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : ∑ i ∈ s, w i * Neg (d i) ≤ 0 :=
  Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (Neg_nonpos _)

theorem sum_other_nonneg {ι : Type*} (s : Finset ι) (d : ι → Datum) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ ∑ i ∈ s, w i * other (d i) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (other_nonneg _)

theorem chen_bracket {ι : Type*} (s : Finset ι) (d : ι → Datum) (w : ι → ℝ)
    (hd : ∀ i ∈ s, (d i).Valid) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) - (1 / 2) * (∑ i ∈ s, w i * ((d i).k : ℝ)) - (1 / 2) * (∑ i ∈ s, w i * O3 (d i))
        - (1 / 2) * (∑ i ∈ s, w i * other (d i))
      ≤ (∑ i ∈ s, w i * rk0 (d i)) + (1 / 2) * (∑ i ∈ s, w i * P2s (d i))
        + (∑ i ∈ s, w i * P2b (d i)) := by
  have h := sum_identity s d w hd
  have hN := sum_Neg_nonpos s d w hw
  linarith

def S (z y : ℝ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => z ≤ (p : ℝ) ∧ (p : ℝ) < y)

def vOf (z y : ℝ) (m : ℕ) : ℕ := (S z y m).sup (fun p => m.factorization p)

def mpOf (z y : ℝ) (m : ℕ) : ℕ := m / ∏ p ∈ S z y m, p ^ m.factorization p

def kindOf (n : ℕ) : MpKind :=
  if n = 1 then MpKind.one else if n.Prime then MpKind.prime else MpKind.comp

def ofNat (z y : ℝ) (m : ℕ) : Datum :=
  { k := (S z y m).card, v := vOf z y m, t := kindOf (mpOf z y m) }

@[simp] theorem ofNat_k (z y : ℝ) (m : ℕ) : (ofNat z y m).k = (S z y m).card := rfl

theorem kindOf_ne_one {n : ℕ} (hn : n ≠ 1) : kindOf n ≠ MpKind.one := by
  unfold kindOf; split_ifs <;> simp_all

theorem valid_ofNat (z y : ℝ) (m : ℕ) (hm : 2 ≤ m) : (ofNat z y m).Valid where
  k0_ne_one := by
    intro h
    have hS : S z y m = ∅ := Finset.card_eq_zero.mp h
    have hmp : mpOf z y m = m := by simp [mpOf, hS]
    show kindOf (mpOf z y m) ≠ MpKind.one
    rw [hmp]
    exact kindOf_ne_one (by omega)
  v_pos := by
    intro h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa [ofNat] using h : 0 < (S z y m).card)
    have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hpos : 0 < m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpm))
    have hle : m.factorization p ≤ vOf z y m :=
      Finset.le_sup (f := fun p => m.factorization p) hp
    show 1 ≤ vOf z y m
    omega

theorem pointwise_nat (z y : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    1 - ((S z y m).card : ℝ) / 2 - O3 (ofNat z y m) / 2
      = rk0 (ofNat z y m) + P2s (ofNat z y m) / 2 + P2b (ofNat z y m)
        + Neg (ofNat z y m) + other (ofNat z y m) / 2 := by
  rw [← ofNat_k]
  exact pointwise _ (valid_ofNat z y m hm)

theorem sum_identity_nat (z y : ℝ) (A : Finset ℕ) (hA : ∀ m ∈ A, 2 ≤ m) (w : ℕ → ℝ) :
    (∑ m ∈ A, w m) - (1 / 2) * (∑ m ∈ A, w m * ((S z y m).card : ℝ))
        - (1 / 2) * (∑ m ∈ A, w m * O3 (ofNat z y m))
      = (∑ m ∈ A, w m * rk0 (ofNat z y m)) + (1 / 2) * (∑ m ∈ A, w m * P2s (ofNat z y m))
        + (∑ m ∈ A, w m * P2b (ofNat z y m)) + (∑ m ∈ A, w m * Neg (ofNat z y m))
        + (1 / 2) * (∑ m ∈ A, w m * other (ofNat z y m)) := by
  simp only [← ofNat_k]
  exact sum_identity A (ofNat z y) w fun m hm => valid_ofNat z y m (hA m hm)

example : ¬ (1 - ((⟨0, 0, MpKind.one⟩ : Datum).k : ℝ) / 2 - O3 ⟨0, 0, MpKind.one⟩ / 2
      = rk0 ⟨0, 0, MpKind.one⟩ + P2s ⟨0, 0, MpKind.one⟩ / 2 + P2b ⟨0, 0, MpKind.one⟩
        + Neg ⟨0, 0, MpKind.one⟩ + other ⟨0, 0, MpKind.one⟩ / 2) := by
  simp [rk0, P2s, P2b, O3, Neg, other]

example : 1 - ((⟨1, 2, MpKind.prime⟩ : Datum).k : ℝ) / 2 - O3 ⟨1, 2, MpKind.prime⟩ / 2
      ≠ rk0 ⟨1, 2, MpKind.prime⟩ + P2s ⟨1, 2, MpKind.prime⟩ / 2 + P2b ⟨1, 2, MpKind.prime⟩
        + Neg ⟨1, 2, MpKind.prime⟩ := by
  norm_num [rk0, P2s, P2b, O3, Neg]

end

end ChenIdentity

#print axioms ChenIdentity.pointwise
#print axioms ChenIdentity.sum_identity
#print axioms ChenIdentity.sum_identity_twisted
#print axioms ChenIdentity.sum_Neg_nonpos
#print axioms ChenIdentity.sum_other_nonneg
#print axioms ChenIdentity.chen_bracket
#print axioms ChenIdentity.valid_ofNat
#print axioms ChenIdentity.pointwise_nat
#print axioms ChenIdentity.sum_identity_nat
#print axioms ChenIdentity.one_add_sign_nonneg

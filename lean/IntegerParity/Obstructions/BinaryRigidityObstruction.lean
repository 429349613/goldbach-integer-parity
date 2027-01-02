import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace BinaryRigidityObstruction

def reflCore (N : ℕ) (W : Finset ℕ) : Finset ℕ :=
  W.filter (fun x => x ≤ N ∧ N - x ∈ W)

lemma reflCore_subset (N : ℕ) (W : Finset ℕ) : reflCore N W ⊆ W :=
  Finset.filter_subset _ _

lemma reflCore_closed (N : ℕ) (W : Finset ℕ) {x : ℕ} (hx : x ∈ reflCore N W) :
    x ≤ N ∧ N - x ∈ reflCore N W := by
  rw [reflCore, Finset.mem_filter] at hx
  refine ⟨hx.2.1, ?_⟩
  rw [reflCore, Finset.mem_filter]
  refine ⟨hx.2.2, Nat.sub_le N x, ?_⟩
  simpa [Nat.sub_sub_self hx.2.1] using hx.1

private lemma card_cross_eq_bar
    (N : ℕ) (C P : Finset ℕ)
    (hP : P ⊆ C)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x) :
    (P.filter (fun x => N - x ∈ C \ P)).card =
    ((C \ P).filter (fun x => N - x ∈ P)).card := by
  refine Finset.card_bij (fun x _ => N - x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    have hxC : x ∈ C := hP hx.1
    have hle : x ≤ N := (hC x hxC).1
    exact ⟨hx.2, by simpa [Nat.sub_sub_self hle] using hx.1⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have hle_x : x ≤ N := (hC x (hP hx.1)).1
    have hle_y : y ≤ N := (hC y (hP hy.1)).1
    omega
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hyC : y ∈ C := (Finset.mem_sdiff.mp hy.1).1
    have hle_y : y ≤ N := (hC y hyC).1
    refine ⟨N - y, ?_, Nat.sub_sub_self hle_y⟩
    rw [Finset.mem_filter]
    exact ⟨hy.2, by simpa [Nat.sub_sub_self hle_y] using hy.1⟩

private lemma card_P_decomp
    (N : ℕ) (C P : Finset ℕ)
    (hP : P ⊆ C)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x) :
    P.card =
      (P.filter (fun x => N - x ∈ P)).card +
      (P.filter (fun x => N - x ∈ C \ P)).card := by
  have hunion :
      P = P.filter (fun x => N - x ∈ P) ∪ P.filter (fun x => N - x ∈ C \ P) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hx
      have hNx : N - x ∈ C := (hC x (hP hx)).2.1
      by_cases h : N - x ∈ P
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, hNx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj :
      Disjoint (P.filter (fun x => N - x ∈ P)) (P.filter (fun x => N - x ∈ C \ P)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact (Finset.mem_sdiff.mp hx2.2).2 hx1.2
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

private lemma card_Q_decomp
    (N : ℕ) (C P : Finset ℕ)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x) :
    (C \ P).card =
      ((C \ P).filter (fun x => N - x ∈ C \ P)).card +
      ((C \ P).filter (fun x => N - x ∈ P)).card := by
  set Q := C \ P
  have hunion :
      Q = Q.filter (fun x => N - x ∈ Q) ∪ Q.filter (fun x => N - x ∈ P) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
      have hNx : N - x ∈ C := (hC x hxC).2.1
      by_cases h : N - x ∈ P
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, Finset.mem_sdiff.mpr ⟨hNx, h⟩⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj :
      Disjoint (Q.filter (fun x => N - x ∈ Q)) (Q.filter (fun x => N - x ∈ P)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact (Finset.mem_sdiff.mp hx1.2).2 hx2.2
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

theorem complement_sieve_identity
    (N : ℕ) (C P : Finset ℕ)
    (hP : P ⊆ C)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x) :
    let Q := C \ P
    let G := P.filter (fun x => N - x ∈ P)
    let D2 := Q.filter (fun x => N - x ∈ Q)
    ((C.card : ℤ) - 2 * (Q.card : ℤ) = (G.card : ℤ) - (D2.card : ℤ)) ∧
    (2 * (P.card : ℤ) - (C.card : ℤ) = (G.card : ℤ) - (D2.card : ℤ)) := by
  intro Q G D2
  have hCsplit : C.card = P.card + Q.card := by
    have := Finset.card_sdiff_add_card_eq_card hP
    dsimp only [Q]
    omega
  have hPcard : P.card = G.card + (P.filter (fun x => N - x ∈ Q)).card :=
    card_P_decomp N C P hP hC
  have hQcard : Q.card = D2.card + (Q.filter (fun x => N - x ∈ P)).card :=
    card_Q_decomp N C P hC
  have hcross : (P.filter (fun x => N - x ∈ Q)).card = (Q.filter (fun x => N - x ∈ P)).card :=
    card_cross_eq_bar N C P hP hC
  omega

theorem binary_pigeonhole_ceiling
    (N : ℕ) (C A : Finset ℕ)
    (hA : A ⊆ C)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x)
    (hzero : ∀ x ∈ A, N - x ∉ A) :
    2 * A.card ≤ C.card := by
  let A' : Finset ℕ := A.image (fun x => N - x)
  have hA'card : A'.card = A.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    dsimp only at hxy
    have hle_x : x ≤ N := (hC x (hA hx)).1
    have hle_y : y ≤ N := (hC y (hA hy)).1
    omega
  have hA'sub : A' ⊆ C := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (hC x (hA hx)).2.1
  have hdisj : Disjoint A A' := by
    rw [Finset.disjoint_left]
    intro y hyA hyA'
    rcases Finset.mem_image.mp hyA' with ⟨x, hxA, rfl⟩
    exact hzero x hxA hyA
  have hle : (A ∪ A').card ≤ C.card :=
    Finset.card_le_card (Finset.union_subset hA hA'sub)
  rw [Finset.card_union_of_disjoint hdisj, hA'card] at hle
  omega

theorem max_zero_pair_subset_card
    (N : ℕ) (W A : Finset ℕ)
    (hfix : ∀ x ∈ reflCore N W, N - x ≠ x)
    (hA : A ⊆ W)
    (hzero : ∀ x ∈ A, ∀ y ∈ A, x + y ≠ N) :
    2 * A.card ≤ 2 * W.card - (reflCore N W).card := by
  set C := reflCore N W
  have hCsub : C ⊆ W := reflCore_subset N W
  have hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x := by
    intro x hx
    have hc := reflCore_closed N W hx
    exact ⟨hc.1, hc.2, hfix x hx⟩
  have hAC_zero : ∀ x ∈ A ∩ C, N - x ∉ A ∩ C := by
    intro x hx hNx
    have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
    have hNxA : N - x ∈ A := (Finset.mem_inter.mp hNx).1
    have hle : x ≤ N := (hC x hxC).1
    exact hzero x hxA (N - x) hNxA (by omega)
  have hceil : 2 * (A ∩ C).card ≤ C.card :=
    binary_pigeonhole_ceiling N C (A ∩ C) Finset.inter_subset_right hC hAC_zero
  have hdiff_sub : A \ C ⊆ W \ C := Finset.sdiff_subset_sdiff hA (Subset.refl C)
  have hdiff_le : (A \ C).card ≤ (W \ C).card := Finset.card_le_card hdiff_sub
  have hAsplit : (A \ C).card + (A ∩ C).card = A.card := Finset.card_sdiff_add_card_inter A C
  have hWsplit : (W \ C).card + C.card = W.card := Finset.card_sdiff_add_card_eq_card hCsub
  omega

theorem max_zero_pair_subset_tight
    (N : ℕ) (W : Finset ℕ)
    (hfix : ∀ x ∈ reflCore N W, N - x ≠ x) :
    let C := reflCore N W
    let Astar := (W \ C) ∪ C.filter (fun x => 2 * x < N)
    Astar ⊆ W ∧
    (∀ x ∈ Astar, ∀ y ∈ Astar, x + y ≠ N) ∧
    2 * Astar.card = 2 * W.card - C.card := by
  intro C Astar
  have hCsub : C ⊆ W := reflCore_subset N W
  have hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x := by
    intro x hx
    have hc := reflCore_closed N W hx
    exact ⟨hc.1, hc.2, hfix x hx⟩
  have hsub : Astar ⊆ W := by
    refine Finset.union_subset Finset.sdiff_subset ?_
    exact Subset.trans (Finset.filter_subset _ _) hCsub
  have hzero : ∀ x ∈ Astar, ∀ y ∈ Astar, x + y ≠ N := by
    intro x hx y hy hxy
    have hxW : x ∈ W := hsub hx
    have hyW : y ∈ W := hsub hy
    have hxC : x ∈ C := by
      rw [show C = reflCore N W from rfl, reflCore, Finset.mem_filter]
      exact ⟨hxW, by omega, by simpa [show N - x = y by omega] using hyW⟩
    have hyC : y ∈ C := by
      rw [show C = reflCore N W from rfl, reflCore, Finset.mem_filter]
      exact ⟨hyW, by omega, by simpa [show N - y = x by omega] using hxW⟩
    have hxlt : 2 * x < N := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact False.elim ((Finset.mem_sdiff.mp h1).2 hxC)
      · exact (Finset.mem_filter.mp h2).2
    have hylt : 2 * y < N := by
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact False.elim ((Finset.mem_sdiff.mp h1).2 hyC)
      · exact (Finset.mem_filter.mp h2).2
    omega
  have hhalf : 2 * (C.filter (fun x => 2 * x < N)).card = C.card := by
    set Clt := C.filter (fun x => 2 * x < N)
    set Cgt := C.filter (fun x => N < 2 * x)
    have hbij : Clt.card = Cgt.card := by
      refine Finset.card_bij (fun x _ => N - x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hc := hC x hx.1
        exact ⟨hc.2.1, by omega⟩
      · intro x hx y hy hxy
        rw [Finset.mem_filter] at hx hy
        have hle_x := (hC x hx.1).1
        have hle_y := (hC y hy.1).1
        omega
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hc := hC y hy.1
        refine ⟨N - y, ?_, Nat.sub_sub_self hc.1⟩
        rw [Finset.mem_filter]
        exact ⟨hc.2.1, by omega⟩
    have hunion : C = Clt ∪ Cgt := by
      ext x
      simp only [Clt, Cgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hc := hC x hx
        have hne : 2 * x ≠ N := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint Clt Cgt := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      omega
    have hCeq : C.card = Clt.card + Cgt.card := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    omega
  have hdisjA : Disjoint (W \ C) (C.filter (fun x => 2 * x < N)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_filter.mp hx2).1
  have hAcard : Astar.card = (W \ C).card + (C.filter (fun x => 2 * x < N)).card :=
    Finset.card_union_of_disjoint hdisjA
  have hWsplit : (W \ C).card + C.card = W.card := Finset.card_sdiff_add_card_eq_card hCsub
  exact ⟨hsub, hzero, by omega⟩

def reflSign (P : Finset ℕ) (x : ℕ) : ℤ :=
  if x ∈ P then -1 else 1

def selbergWMinus (N : ℕ) (P : Finset ℕ) (x : ℕ) : ℤ :=
  1 - reflSign P x * reflSign P (N - x)

theorem parity_2d_knife_edge
    (N : ℕ) (C P : Finset ℕ)
    (hP : P ⊆ C)
    (hC : ∀ x ∈ C, x ≤ N ∧ N - x ∈ C ∧ N - x ≠ x) :
    let Q := C \ P
    let G := P.filter (fun x => N - x ∈ P)
    let D2 := Q.filter (fun x => N - x ∈ Q)
    let PN2 := P.filter (fun x => N - x ∈ Q)
    (∀ x ∈ G ∪ D2, selbergWMinus N P x = 0) ∧
    (∑ x ∈ C, reflSign P x * reflSign P (N - x) =
      (G.card : ℤ) - 2 * (PN2.card : ℤ) + (D2.card : ℤ)) ∧
    (∑ x ∈ C, selbergWMinus N P x = 4 * (PN2.card : ℤ)) := by
  intro Q G D2 PN2
  set PN2_bar := Q.filter (fun x => N - x ∈ P)
  have hvanish : ∀ x ∈ G ∪ D2, selbergWMinus N P x = 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxG | hxD
    · rw [Finset.mem_filter] at hxG
      simp [selbergWMinus, reflSign, hxG.1, hxG.2]
    · rw [Finset.mem_filter] at hxD
      have hx_notP : x ∉ P := (Finset.mem_sdiff.mp hxD.1).2
      have hNx_notP : N - x ∉ P := (Finset.mem_sdiff.mp hxD.2).2
      simp [selbergWMinus, reflSign, hx_notP, hNx_notP]
  have hP_union : P = G ∪ PN2 := by
    ext x
    simp only [G, PN2, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hx
      have hNx : N - x ∈ C := (hC x (hP hx)).2.1
      by_cases h : N - x ∈ P
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, hNx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hP_disj : Disjoint G PN2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact (Finset.mem_sdiff.mp hx2.2).2 hx1.2
  have hQ_union : Q = D2 ∪ PN2_bar := by
    ext x
    simp only [D2, PN2_bar, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
      have hNx : N - x ∈ C := (hC x hxC).2.1
      by_cases h : N - x ∈ P
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, Finset.mem_sdiff.mpr ⟨hNx, h⟩⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hQ_disj : Disjoint D2 PN2_bar := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact (Finset.mem_sdiff.mp hx1.2).2 hx2.2
  have hC_union : C = P ∪ Q := by
    ext x
    simp only [Q, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases h : x ∈ P
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | ⟨hx, _⟩)
      · exact hP hx
      · exact hx
  have hC_disj : Disjoint P Q := Finset.disjoint_sdiff
  have hsumG : ∑ x ∈ G, reflSign P x * reflSign P (N - x) = (G.card : ℤ) := by
    calc ∑ x ∈ G, reflSign P x * reflSign P (N - x)
        = ∑ _x ∈ G, (1 : ℤ) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [Finset.mem_filter] at hx
            simp [reflSign, hx.1, hx.2]
      _ = (G.card : ℤ) := by simp
  have hsumPN2 : ∑ x ∈ PN2, reflSign P x * reflSign P (N - x) = -(PN2.card : ℤ) := by
    calc ∑ x ∈ PN2, reflSign P x * reflSign P (N - x)
        = ∑ _x ∈ PN2, (-1 : ℤ) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [Finset.mem_filter] at hx
            have hNx : N - x ∉ P := (Finset.mem_sdiff.mp hx.2).2
            simp [reflSign, hx.1, hNx]
      _ = -(PN2.card : ℤ) := by simp
  have hsumD2 : ∑ x ∈ D2, reflSign P x * reflSign P (N - x) = (D2.card : ℤ) := by
    calc ∑ x ∈ D2, reflSign P x * reflSign P (N - x)
        = ∑ _x ∈ D2, (1 : ℤ) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [Finset.mem_filter] at hx
            have hx_notP : x ∉ P := (Finset.mem_sdiff.mp hx.1).2
            have hNx_notP : N - x ∉ P := (Finset.mem_sdiff.mp hx.2).2
            simp [reflSign, hx_notP, hNx_notP]
      _ = (D2.card : ℤ) := by simp
  have hsumPN2bar : ∑ x ∈ PN2_bar, reflSign P x * reflSign P (N - x) = -(PN2_bar.card : ℤ) := by
    calc ∑ x ∈ PN2_bar, reflSign P x * reflSign P (N - x)
        = ∑ _x ∈ PN2_bar, (-1 : ℤ) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [Finset.mem_filter] at hx
            have hx_notP : x ∉ P := (Finset.mem_sdiff.mp hx.1).2
            simp [reflSign, hx_notP, hx.2]
      _ = -(PN2_bar.card : ℤ) := by simp
  have hcross : PN2.card = PN2_bar.card := card_cross_eq_bar N C P hP hC
  have hsumP :
      ∑ x ∈ P, reflSign P x * reflSign P (N - x) = (G.card : ℤ) - (PN2.card : ℤ) := by
    have h := Finset.sum_union hP_disj (f := fun x => reflSign P x * reflSign P (N - x))
    rw [← hP_union] at h
    rw [h, hsumG, hsumPN2]
    ring
  have hsumQ :
      ∑ x ∈ Q, reflSign P x * reflSign P (N - x) = (D2.card : ℤ) - (PN2_bar.card : ℤ) := by
    have h := Finset.sum_union hQ_disj (f := fun x => reflSign P x * reflSign P (N - x))
    rw [← hQ_union] at h
    rw [h, hsumD2, hsumPN2bar]
    ring
  have hsumLam :
      ∑ x ∈ C, reflSign P x * reflSign P (N - x) =
        (G.card : ℤ) - 2 * (PN2.card : ℤ) + (D2.card : ℤ) := by
    have h := Finset.sum_union hC_disj (f := fun x => reflSign P x * reflSign P (N - x))
    rw [← hC_union] at h
    rw [h, hsumP, hsumQ, hcross]
    ring
  have hCcard : C.card = G.card + 2 * PN2.card + D2.card := by
    have h1 : C.card = P.card + Q.card := by
      have := Finset.card_sdiff_add_card_eq_card hP
      dsimp only [Q]
      omega
    have h2 : P.card = G.card + PN2.card := card_P_decomp N C P hP hC
    have h3 : Q.card = D2.card + PN2_bar.card := card_Q_decomp N C P hC
    omega
  have hsumW : ∑ x ∈ C, selbergWMinus N P x = 4 * (PN2.card : ℤ) := by
    calc ∑ x ∈ C, selbergWMinus N P x
        = ∑ x ∈ C, ((1 : ℤ) - reflSign P x * reflSign P (N - x)) := rfl
      _ = (∑ _x ∈ C, (1 : ℤ)) - ∑ x ∈ C, reflSign P x * reflSign P (N - x) :=
          Finset.sum_sub_distrib _ _
      _ = (C.card : ℤ) - ((G.card : ℤ) - 2 * (PN2.card : ℤ) + (D2.card : ℤ)) := by
          rw [hsumLam]; simp
      _ = 4 * (PN2.card : ℤ) := by
          have hcast : (C.card : ℤ) = (G.card : ℤ) + 2 * (PN2.card : ℤ) + (D2.card : ℤ) := by
            exact_mod_cast hCcard
          linarith
  exact ⟨hvanish, hsumLam, hsumW⟩

def newtonMollifierCoeff (μH : ℕ → ℤ) (n : ℕ) : ℤ :=
  2 * μH n - ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ (n / d₁).divisors, μH d₁ * μH d₂

def IsRough (H n : ℕ) : Prop :=
  1 < n ∧ ∀ d, d ∣ n → 1 < d → H < d

theorem newton_mollifier_blind_on_rough
    (H : ℕ) (μH : ℕ → ℤ)
    (hμ1 : μH 1 = 1)
    (hμ0 : ∀ d, H < d → μH d = 0)
    (n : ℕ) (hn : 1 < n)
    (hrough : ∀ d, d ∣ n → 1 < d → H < d) :
    newtonMollifierCoeff μH n = -1 := by
  have hn0 : n ≠ 0 := by omega
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
  have hμn : μH n = 0 := hμ0 n (hrough n dvd_rfl hn)
  have hinner_one : ∑ d₂ ∈ n.divisors, μH 1 * μH d₂ = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [hμ1]
    · intro d₂ hd₂ hd₂_ne
      have hdvd : d₂ ∣ n := (Nat.mem_divisors.mp hd₂).1
      have hd₂_ne0 : d₂ ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at hdvd
        exact hn0 hdvd
      have hd₂_gt1 : 1 < d₂ := by omega
      simp [hμ0 d₂ (hrough d₂ hdvd hd₂_gt1)]
    · intro habs
      exact False.elim (habs h1mem)
  have hdouble :
      ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ (n / d₁).divisors, μH d₁ * μH d₂ = 1 := by
    rw [Finset.sum_eq_single 1]
    · simpa [Nat.div_one] using hinner_one
    · intro d₁ hd₁ hd₁_ne
      have hdvd : d₁ ∣ n := (Nat.mem_divisors.mp hd₁).1
      have hd₁_ne0 : d₁ ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at hdvd
        exact hn0 hdvd
      have hd₁_gt1 : 1 < d₁ := by omega
      simp [hμ0 d₁ (hrough d₁ hdvd hd₁_gt1)]
    · intro habs
      exact False.elim (habs h1mem)
  unfold newtonMollifierCoeff
  rw [hμn, hdouble]
  ring

theorem newton_mollifier_diff_zero_on_rough
    {R : Type*} [Ring R]
    (H N : ℕ) (μH : ℕ → ℤ)
    (hμ1 : μH 1 = 1)
    (hμ0 : ∀ d, H < d → μH d = 0)
    (S : Finset ℕ) (w₁ w₂ : ℕ → R)
    (heq : ∀ p ∈ S, ¬ IsRough H (N - p) → w₁ p = w₂ p)
    (hmass : ∑ p ∈ S, w₁ p = ∑ p ∈ S, w₂ p) :
    ∑ p ∈ S, w₁ p * (newtonMollifierCoeff μH (N - p) : R) =
    ∑ p ∈ S, w₂ p * (newtonMollifierCoeff μH (N - p) : R) := by
  have hdiff :
      ∑ p ∈ S, (w₁ p - w₂ p) * (newtonMollifierCoeff μH (N - p) : R) = 0 := by
    have hterm :
        ∀ p ∈ S, (w₁ p - w₂ p) * (newtonMollifierCoeff μH (N - p) : R) = -(w₁ p - w₂ p) := by
      intro p hp
      by_cases hr : IsRough H (N - p)
      · have hb : newtonMollifierCoeff μH (N - p) = -1 :=
          newton_mollifier_blind_on_rough H μH hμ1 hμ0 (N - p) hr.1 hr.2
        rw [hb]
        simp
      · have hweq : w₁ p = w₂ p := heq p hp hr
        simp [hweq]
    calc ∑ p ∈ S, (w₁ p - w₂ p) * (newtonMollifierCoeff μH (N - p) : R)
        = ∑ p ∈ S, -(w₁ p - w₂ p) := Finset.sum_congr rfl hterm
      _ = -(∑ p ∈ S, (w₁ p - w₂ p)) := Finset.sum_neg_distrib _
      _ = -((∑ p ∈ S, w₁ p) - ∑ p ∈ S, w₂ p) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hmass, sub_self, neg_zero]
  have hsplit :
      (∑ p ∈ S, w₁ p * (newtonMollifierCoeff μH (N - p) : R)) -
      (∑ p ∈ S, w₂ p * (newtonMollifierCoeff μH (N - p) : R)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans ?_ hdiff
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [sub_mul]
  exact sub_eq_zero.mp hsplit

def cfSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, b => b / (a + 1) + cfSum (b % (a + 1)) (a + 1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

def cfLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, b => 1 + cfLen (b % (a + 1)) (a + 1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

lemma cfSum_of_pos {a b : ℕ} (ha : 0 < a) :
    cfSum a b = b / a + cfSum (b % a) a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  rw [cfSum]

lemma cfLen_of_pos {a b : ℕ} (ha : 0 < a) :
    cfLen a b = 1 + cfLen (b % a) a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  rw [cfLen]

theorem cf_reflection_shift_invariance
    (p N : ℕ) (hp : 0 < p) (h2p : 2 * p < N) :
    cfSum (N - p) N = cfSum p N ∧ cfLen (N - p) N = cfLen p N + 1 := by
  have hNmp_pos : 0 < N - p := by omega
  have hlt : p < N - p := by omega
  have hdiv1 : N / (N - p) = 1 := by
    calc N / (N - p)
        = (p + (N - p)) / (N - p) := by congr 1; omega
      _ = p / (N - p) + 1 := Nat.add_div_right p hNmp_pos
      _ = 0 + 1 := by rw [Nat.div_eq_of_lt hlt]
      _ = 1 := by omega
  have hmod1 : N % (N - p) = p := by
    calc N % (N - p)
        = (p + (N - p)) % (N - p) := by congr 1; omega
      _ = p % (N - p) := Nat.add_mod_right p (N - p)
      _ = p := Nat.mod_eq_of_lt hlt
  have hdiv2 : N / p = (N - p) / p + 1 := by
    calc N / p
        = ((N - p) + p) / p := by congr 1; omega
      _ = (N - p) / p + 1 := Nat.add_div_right (N - p) hp
  have hmod2 : N % p = (N - p) % p := by
    calc N % p
        = ((N - p) + p) % p := by congr 1; omega
      _ = (N - p) % p := Nat.add_mod_right (N - p) p
  have hSum : cfSum (N - p) N = cfSum p N := by
    rw [cfSum_of_pos hNmp_pos, hdiv1, hmod1, cfSum_of_pos hp, cfSum_of_pos hp, hdiv2, hmod2]
    omega
  have hLen : cfLen (N - p) N = cfLen p N + 1 := by
    rw [cfLen_of_pos hNmp_pos, hmod1, cfLen_of_pos hp, cfLen_of_pos hp, hmod2]
    omega
  exact ⟨hSum, hLen⟩

theorem symm_orient_zero_dev
    (N : ℕ) (P G : Finset ℕ) (f s : ℕ → ℝ)
    (hGsub : G ⊆ P)
    (hG : ∀ x ∈ G, x ≤ N ∧ N - x ∈ G ∧ N - x ≠ x)
    (hs0 : ∀ x ∈ P, x ∉ G → s x = 0)
    (hs_anti : ∀ x ∈ G, s (N - x) = - s x)
    (hf_sym : ∀ x ∈ G, f (N - x) = f x) :
    ∑ x ∈ P, (1 + s x) * f x = ∑ x ∈ P, f x := by
  have hsumG : ∑ x ∈ G, s x * f x = 0 := by
    have hrefl : ∑ x ∈ G, s x * f x = ∑ x ∈ G, s (N - x) * f (N - x) := by
      refine Finset.sum_bij (fun x _ => N - x) ?_ ?_ ?_ ?_
      · intro x hx
        exact (hG x hx).2.1
      · intro x hx y hy hxy
        have hle_x := (hG x hx).1
        have hle_y := (hG y hy).1
        omega
      · intro y hy
        have hle_y := (hG y hy).1
        exact ⟨N - y, (hG y hy).2.1, Nat.sub_sub_self hle_y⟩
      · intro x hx
        have hle_x := (hG x hx).1
        rw [Nat.sub_sub_self hle_x]
    have hneg : ∑ x ∈ G, s (N - x) * f (N - x) = - ∑ x ∈ G, s x * f x := by
      calc ∑ x ∈ G, s (N - x) * f (N - x)
          = ∑ x ∈ G, -(s x * f x) := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              rw [hs_anti x hx, hf_sym x hx]
              ring
        _ = - ∑ x ∈ G, s x * f x := Finset.sum_neg_distrib _
    linarith
  have hsumP : ∑ x ∈ P, s x * f x = 0 := by
    have hsplit : ∑ x ∈ P, s x * f x = ∑ x ∈ G, s x * f x := by
      symm
      refine Finset.sum_subset hGsub ?_
      intro x hxP hxG
      rw [hs0 x hxP hxG, zero_mul]
    rw [hsplit, hsumG]
  have hdiff : ∑ x ∈ P, (1 + s x) * f x = (∑ x ∈ P, f x) + ∑ x ∈ P, s x * f x := by
    calc ∑ x ∈ P, (1 + s x) * f x
        = ∑ x ∈ P, (f x + s x * f x) := by
            refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = (∑ x ∈ P, f x) + ∑ x ∈ P, s x * f x := Finset.sum_add_distrib
  rw [hdiff, hsumP, add_zero]

theorem cfSum_orient_zero_dev
    (N : ℕ) (P G : Finset ℕ) (s : ℕ → ℝ)
    (hGsub : G ⊆ P)
    (hG : ∀ x ∈ G, 0 < x ∧ x ≤ N ∧ N - x ∈ G ∧ N - x ≠ x)
    (hs0 : ∀ x ∈ P, x ∉ G → s x = 0)
    (hs_anti : ∀ x ∈ G, s (N - x) = - s x) :
    ∑ x ∈ P, (1 + s x) * (cfSum x N : ℝ) = ∑ x ∈ P, (cfSum x N : ℝ) := by
  refine symm_orient_zero_dev N P G (fun x => (cfSum x N : ℝ)) s hGsub
    (fun x hx => ⟨(hG x hx).2.1, (hG x hx).2.2.1, (hG x hx).2.2.2⟩)
    hs0 hs_anti ?_
  intro x hx
  have ⟨hxpos, hxle, hNxG, hne⟩ := hG x hx
  have hNxpos : 0 < N - x := (hG (N - x) hNxG).1
  by_cases hlt : 2 * x < N
  · exact_mod_cast (cf_reflection_shift_invariance x N hxpos hlt).1
  · have hlt' : 2 * (N - x) < N := by omega
    have hinv := (cf_reflection_shift_invariance (N - x) N hNxpos hlt').1
    rw [Nat.sub_sub_self hxle] at hinv
    exact_mod_cast hinv.symm

end BinaryRigidityObstruction

#print axioms BinaryRigidityObstruction.complement_sieve_identity
#print axioms BinaryRigidityObstruction.binary_pigeonhole_ceiling
#print axioms BinaryRigidityObstruction.max_zero_pair_subset_card
#print axioms BinaryRigidityObstruction.max_zero_pair_subset_tight
#print axioms BinaryRigidityObstruction.parity_2d_knife_edge
#print axioms BinaryRigidityObstruction.newton_mollifier_blind_on_rough
#print axioms BinaryRigidityObstruction.newton_mollifier_diff_zero_on_rough
#print axioms BinaryRigidityObstruction.cf_reflection_shift_invariance
#print axioms BinaryRigidityObstruction.symm_orient_zero_dev
#print axioms BinaryRigidityObstruction.cfSum_orient_zero_dev

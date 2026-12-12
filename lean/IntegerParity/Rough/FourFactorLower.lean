import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RoughFifthLower
noncomputable section

abbrev v : ℝ := 1418 / 10000
abbrev u : ℝ := 213 / 1000
abbrev g : ℝ := u - v
abbrev reserve : ℝ := 429 / 1000
abbrev budget : ℝ := 5709 / 10000 - 2 / 1000000

def Well (E : ℝ) : List ℝ → ℝ → Prop
  | [], _ => True
  | t :: ts, s => s + 2 * t ≤ E ∧ Well E ts (s + t)

def Pack (P : ℝ → ℝ → ℝ → Prop) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], a, b, c => P a b c
  | t :: ts, a, b, c =>
      Pack P ts (a+t) b c ∨ Pack P ts a (b+t) c ∨ Pack P ts a b (c+t)

def Good (A a b c : ℝ) : Prop :=
  (a ≤ A ∧ b ≤ v ∧ c ≤ reserve - A) ∨
  (a ≤ A ∧ v ≤ b ∧ b ≤ u ∧ A + b + c ≤ budget)

theorem two_bins {ts : List ℝ} {A b : ℝ} (hb : v ≤ b ∧ b ≤ u)
    {a c s : ℝ} (hs : a+b+c=s) (hw : Well budget ts s)
    (ha : a ≤ A) (hc : A+b+c ≤ budget) : Pack (Good A) ts a b c := by
  induction ts generalizing a c s with
  | nil => exact Or.inr ⟨ha,hb.1,hb.2,hc⟩
  | cons t ts ih =>
    obtain ⟨ht,hw⟩ := hw
    by_cases h : a+t ≤ A
    · exact Or.inl (ih (by linarith) hw h hc)
    · exact Or.inr (Or.inr (ih (by linarith) hw ha (by linarith)))

theorem three_bins {ts : List ℝ} {A a b c s : ℝ}
    (small : ∀ t ∈ ts, t ≤ g) (hs : a+b+c=s) (hw : Well budget ts s)
    (ha : a ≤ A) (hb : b ≤ v) (hc : c ≤ reserve-A) :
    Pack (Good A) ts a b c := by
  induction ts generalizing a b c s with
  | nil => exact Or.inl ⟨ha,hb,hc⟩
  | cons t ts ih =>
    obtain ⟨ht,hw⟩ := hw
    have ht' : t ≤ g := small t List.mem_cons_self
    have htail : ∀ z ∈ ts, z ≤ g := fun z hz => small z (List.mem_cons_of_mem _ hz)
    by_cases h₁ : a+t ≤ A
    · exact Or.inl (ih htail (by linarith) hw h₁ hb hc)
    by_cases h₂ : b+t ≤ v
    · exact Or.inr (Or.inl (ih htail (by linarith) hw ha h₂ hc))
    by_cases h₃ : c+t ≤ reserve-A
    · exact Or.inr (Or.inr (ih htail (by linarith) hw ha hb h₃))
    · exact Or.inr (Or.inl (two_bins ⟨by linarith,by unfold g at ht'; linarith⟩
          (by linarith) hw ha (by linarith)))

theorem first_three {ts : List ℝ} {A t₁ t₂ t₃ : ℝ}
    (hA : 0 ≤ A) (hA' : A ≤ reserve)
    (h₁ : t₁ ≤ v) (h₂ : t₂ ≤ v) (h₃ : t₃ ≤ v)
    (ht : ∀ t ∈ ts, t ≤ g) (hw : Well budget ts (t₁+t₂+t₃)) :
    Pack (Good A) (t₁ :: t₂ :: t₃ :: ts) 0 0 0 := by
  have hR : 3*v ≤ reserve := by norm_num [v,reserve]
  apply Or.inr; apply Or.inl
  simp only [zero_add]
  by_cases h : A ≤ v
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    exact three_bins ht (by linarith) hw hA h₁ (by linarith)
  by_cases h' : A ≤ 2*v
  · apply Or.inl; apply Or.inr; apply Or.inr
    exact three_bins ht (by linarith) hw (by linarith) h₁ (by linarith)
  · apply Or.inl; apply Or.inl
    exact three_bins ht (by linarith) hw (by linarith) h₁ (by linarith)

theorem fourth_pair {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : t₁ ≤ v) (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) (h₄ : t₄ ≤ t₃)
    (hgap : g ≤ t₄) (hcube : t₁+t₂+t₃+3*t₄ ≤ budget) :
    (v ≤ t₃+t₄ ∧ t₃+t₄ ≤ u) ∧ t₃+t₄+2*t₁ ≤ budget ∧
      t₃+t₄+t₁+2*t₂ ≤ budget := by
  have hv : v ≤ 2*g := by norm_num [g,u,v]
  have hu : budget ≤ 3*u := by norm_num [budget,u]
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

theorem insert_middle (P : ℝ → ℝ → ℝ → Prop) (xs ys : List ℝ) (t : ℝ)
    {a b c : ℝ} (h : Pack P (xs ++ ys) a (b+t) c) :
    Pack P (xs ++ t :: ys) a b c := by
  induction xs generalizing a b c with
  | nil => exact Or.inr (Or.inl h)
  | cons p xs ih =>
    rcases h with h | h | h
    · exact Or.inl (ih h)
    · apply Or.inr; apply Or.inl; apply ih
      rw [add_right_comm b p t]
      exact h
    · exact Or.inr (Or.inr (ih h))

theorem large_fourth {ts : List ℝ} {A t₁ t₂ t₃ t₄ : ℝ}
    (hA : 0 ≤ A) (hA' : A ≤ 1/3)
    (h₁ : t₁ ≤ v) (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) (h₄ : t₄ ≤ t₃)
    (hgap : g ≤ t₄) (hcube : t₁+t₂+t₃+3*t₄ ≤ budget)
    (hw : Well budget ts (t₁+t₂+t₃+t₄)) :
    Pack (Good A) (t₁ :: t₂ :: t₃ :: t₄ :: ts) 0 0 0 := by
  obtain ⟨hb,hp,hq⟩ := fourth_pair h₁ h₂ h₃ h₄ hgap hcube
  have hh : Well budget (t₁ :: t₂ :: ts) (t₃+t₄) := by
    refine ⟨hp,hq,?_⟩
    rwa [show t₃+t₄+t₁+t₂=t₁+t₂+t₃+t₄ by linarith]
  have hc : (1:ℝ)/3 + u ≤ budget := by norm_num [u,budget]
  have hpkg : Pack (Good A) ([t₁,t₂] ++ ts) 0 ((0+t₃)+t₄) 0 := by
    simp only [zero_add]
    exact two_bins hb (by linarith) hh hA (by
      rw [add_zero]
      exact (add_le_add hA' hb.2).trans hc)
  exact insert_middle _ [t₁,t₂] (t₄ :: ts) t₃
    (insert_middle _ [t₁,t₂] ts t₄ hpkg)

theorem large_first {ts : List ℝ} {A t₁ : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 1/3)
    (hl : v ≤ t₁) (hu : t₁ ≤ 201/1000) (hw : Well budget ts t₁) :
    Pack (Good A) (t₁ :: ts) 0 0 0 := by
  apply Or.inr; apply Or.inl
  simp only [zero_add]
  have h₁ : (201:ℝ)/1000 ≤ u := by norm_num [u]
  have h₂ : (1:ℝ)/3 + u ≤ budget := by norm_num [u,budget]
  exact two_bins ⟨hl,hu.trans h₁⟩ (by linarith) hw hA (by
    rw [add_zero]
    exact (add_le_add hA' (hu.trans h₁)).trans h₂)

theorem packing {ts : List ℝ} {A t₁ t₂ t₃ : ℝ}
    (hA : 0 ≤ A) (hA' : A ≤ 1/3)
    (h₁ : t₁ ≤ 201/1000) (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂)
    (hw : Well budget (t₁ :: t₂ :: t₃ :: ts) 0)
    (hfour : ∀ t us, ts = t :: us →
      t ≤ t₃ ∧ t₁+t₂+t₃+3*t ≤ budget ∧ ∀ y ∈ us, y ≤ t) :
    Pack (Good A) (t₁ :: t₂ :: t₃ :: ts) 0 0 0 := by
  obtain ⟨_,hw⟩ := hw
  simp only [zero_add] at hw
  by_cases hv : v ≤ t₁
  · exact large_first hA hA' hv h₁ hw
  have h₁' : t₁ ≤ v := le_of_not_ge hv
  have hR : (1:ℝ)/3 ≤ reserve := by norm_num [reserve]
  obtain ⟨_,_,ht⟩ := hw
  cases ts with
  | nil =>
    exact first_three hA (hA'.trans hR) h₁' (h₂.trans h₁') (h₃.trans (h₂.trans h₁'))
      (by simp) ht
  | cons t₄ us =>
    obtain ⟨hlt,hcub,hmax⟩ := hfour t₄ us rfl
    by_cases hg : g ≤ t₄
    · exact large_fourth hA hA' h₁' h₂ h₃ hlt hg hcub ht.2
    · apply first_three hA (hA'.trans hR) h₁' (h₂.trans h₁') (h₃.trans (h₂.trans h₁')) _ ht
      intro t h
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact le_of_not_ge hg
      · exact (hmax t h).trans (le_of_not_ge hg)

theorem analytic_shape {A a b c : ℝ} (h : Good A a b c) :
    a ≤ A ∧ 2*A+b+2*c ≤ 1-3/1000000 ∧
    (10001/10000)*(7/32)+A+a+5*b+2*c ≤ 2-3/1000000 ∧
    (1+2*(7/32))*A+a+(5-2*(7/32))*b+(2+2*(7/32))*c ≤ 2-2/1000000 := by
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hu,hc⟩
  · refine ⟨ha,?_,?_,?_⟩ <;> norm_num [v,reserve] at * <;> linarith
  · refine ⟨ha,?_,?_,?_⟩ <;> norm_num [v,u,budget] at * <;> linarith

end
end RoughFifthLower

#print axioms RoughFifthLower.first_three
#print axioms RoughFifthLower.large_fourth
#print axioms RoughFifthLower.large_first
#print axioms RoughFifthLower.packing
#print axioms RoughFifthLower.analytic_shape

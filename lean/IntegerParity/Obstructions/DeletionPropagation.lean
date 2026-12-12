def cnt (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + cnt f xs

def rep (P : Nat → Bool) (N : Nat) : Nat :=
  cnt (fun x => P x && P (N - x)) (List.range (N + 1))

def del (P : Nat → Bool) (N0 : Nat) : Nat → Bool :=
  fun x => P x && !(decide (x ≤ N0) && P (N0 - x))

def trip1 (P : Nat → Bool) (N0 M : Nat) : Nat :=
  cnt (fun x => P x && P (M - x) && (decide (x ≤ N0) && P (N0 - x))) (List.range (M + 1))

def trip2 (P : Nat → Bool) (N0 M : Nat) : Nat :=
  cnt (fun x => P x && P (M - x) && (decide (M - x ≤ N0) && P (N0 - (M - x)))) (List.range (M + 1))

theorem cnt_zero (f : Nat → Bool) : ∀ l : List Nat, (∀ x, x ∈ l → f x = false) → cnt f l = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : f x = false := h x (List.mem_cons_self ..)
    have ih := cnt_zero f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [cnt, hx, ih]

theorem cnt_mono (f g : Nat → Bool) (H : ∀ x, f x = true → g x = true) :
    ∀ l : List Nat, cnt f l ≤ cnt g l
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := cnt_mono f g H xs
    cases hf : f x <;> cases hg : g x <;> simp [cnt, hf, hg] <;> try omega
    exact absurd (H x hf) (by simp [hg])

theorem cnt_le_three (f g h k : Nat → Bool)
    (H : ∀ x, f x = true → g x = true ∨ h x = true ∨ k x = true) :
    ∀ l : List Nat, cnt f l ≤ cnt g l + cnt h l + cnt k l
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := cnt_le_three f g h k H xs
    cases hf : f x <;> cases hg : g x <;> cases hh : h x <;> cases hk : k x <;>
      simp [cnt, hf, hg, hh, hk] <;> try omega
    have := H x hf
    simp [hg, hh, hk] at this

theorem rep_del_self (P : Nat → Bool) (N0 : Nat) : rep (del P N0) N0 = 0 := by
  unfold rep
  apply cnt_zero
  intro x hx
  have hlt : x < N0 + 1 := List.mem_range.mp hx
  have hle : x ≤ N0 := by omega
  have hsub : N0 - (N0 - x) = x := by omega
  have hle2 : N0 - x ≤ N0 := by omega
  simp only [del, hsub, hle, hle2, decide_true, Bool.true_and]
  cases h1 : P x <;> cases h2 : P (N0 - x) <;> simp

theorem rep_del_le (P : Nat → Bool) (N0 M : Nat) : rep (del P N0) M ≤ rep P M := by
  unfold rep
  apply cnt_mono
  intro x hx
  simp only [del, Bool.and_eq_true] at hx ⊢
  exact ⟨hx.1.1, hx.2.1⟩

theorem rep_loss_le_trip (P : Nat → Bool) (N0 M : Nat) :
    rep P M ≤ rep (del P N0) M + trip1 P N0 M + trip2 P N0 M := by
  unfold rep trip1 trip2
  apply cnt_le_three
  intro x hx
  simp only [Bool.and_eq_true] at hx
  obtain ⟨h1, h2⟩ := hx
  unfold del
  rw [h1, h2]
  cases hA : (decide (x ≤ N0) && P (N0 - x)) <;>
    cases hB : (decide (M - x ≤ N0) && P (N0 - (M - x))) <;> simp

def isPrimeB (n : Nat) : Bool := n ≥ 2 && (List.range n).all (fun d => d < 2 || n % d != 0)
example : rep isPrimeB 10 = 3 := by decide
example : rep (del isPrimeB 10) 10 = 0 := by decide
#print axioms rep_del_self
#print axioms rep_del_le
#print axioms rep_loss_le_trip

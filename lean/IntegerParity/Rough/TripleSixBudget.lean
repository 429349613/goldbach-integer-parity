import Mathlib.Tactic

namespace TripleSixBudget

open Finset

def betaMoment (k j : ℕ) (base width : ℚ) : ℚ :=
  let c := 1-2*base
  let b := min 1 (max 0 (c/(2*width)))
  if k=0 then (max 0 c)^j
  else if k=6 then (max 0 (c-2*width))^j
  else 120/((k-1).factorial*(5-k).factorial:ℚ) *
    ∑ r ∈ range (j+1), ∑ l ∈ range (6-k),
      (j.choose r:ℚ)*c^(j-r)*(-2*width)^r*((5-k).choose l:ℚ)*(-1)^l
          * b^(k+r+l)/(k+r+l:ℚ)

def truncatedMoment (j : ℕ) : ℚ :=
  let lo : ℚ := 1/20
  let hi : ℚ := 1/3
  (6^6/720:ℚ) * ∑ flagged ∈ range 7,
    let width := 1-6*lo-(flagged:ℚ)*(hi-lo)
    if 0<width then
      ((-1:ℚ)^flagged*((6:ℕ).choose flagged:ℚ)*width^5/120) *
      ∑ k ∈ range 7, ∑ h ∈ range (k+1),
        (-1:ℚ)^k*(flagged.choose h:ℚ)*((6-flagged).choose (k-h):ℚ)*
          betaMoment k j (k*lo+h*(hi-lo)) width
    else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem box_moments :
    truncatedMoment 1=100056137/4320000000 ∧
    truncatedMoment 3= -147359959163/36288000000000 ∧
    truncatedMoment 5=3125845864792597/489888000000000000 := by decide +kernel

theorem unavoidable_balanced_six {P B C : ℝ} (hP : P ≤ 3)
    (ht : (8/9)*B+(80/81)*C ≤ -7) (hS : 0 ≤ P+(8/25)*B+(48/125)*C) :
    11 ≤ 2*P-(20/9)*B-(140/81)*C := by
  linarith only [hP,ht,hS]

theorem unavoidable_six_box {A B C : ℝ} (hp : A+B+C ≤ 3)
    (h1 : (8/9)*B+(80/81)*C ≤ -7) (h2 : (96/125)*B+(576/625)*C ≤ -7) :
    A+B+C+(8/25)*B+(48/125)*C+
      7603650994405651/597196800000000000 ≤
      (truncatedMoment 1 : ℝ)*A+(truncatedMoment 3 : ℝ)*B+(truncatedMoment 5 : ℝ)*C := by
  rcases box_moments with ⟨u,v,w⟩
  rw [u,v,w]
  push_cast
  linarith only [hp,h1,h2]

#print axioms box_moments
#print axioms unavoidable_six_box

end TripleSixBudget

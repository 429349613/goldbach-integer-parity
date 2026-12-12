import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TripleShortMoment

noncomputable section

def oddTriple (j : ℕ) (a b c : ℝ) :=
  1 - (1-2*a)^j - (1-2*b)^j - (1-2*c)^j

def clippedTriple (j : ℕ) (a b c : ℝ) :=
  1-(max (1-2*a) 0)^j-(max (1-2*b) 0)^j-(max (1-2*c) 0)^j+
    (max (1-2*(a+b)) 0)^j+(max (1-2*(a+c)) 0)^j+(max (1-2*(b+c)) 0)^j

theorem clipped_odd {j : ℕ} (hj : Odd j) (a b c : ℝ) (h : a+b+c=1) :
    clippedTriple j a b c = oddTriple j a b c := by
  have hn : j ≠ 0 := by obtain ⟨k,hk⟩ := hj; omega
  have aux (u : ℝ) : (max u 0)^j - (max (-u) 0)^j=u^j := by
    by_cases hp : 0≤u
    · rw [max_eq_left hp,max_eq_right (by linarith),zero_pow hn,sub_zero]
    · rw [max_eq_right (le_of_not_ge hp),max_eq_left (by linarith),zero_pow hn,hj.neg_pow]
      ring
  have ha : 1-2*(b+c)= -(1-2*a) := by linarith
  have hb : 1-2*(a+c)= -(1-2*b) := by linarith
  have hc : 1-2*(a+b)= -(1-2*c) := by linarith
  unfold clippedTriple oddTriple
  rw [ha,hb,hc]
  linarith only [aux (1-2*a),aux (1-2*b),aux (1-2*c)]

def Q (k₁ k₃ k₅ : ℝ) := (125/384)*(5*k₅-2*k₃-3*k₁)

theorem odd_moments (a b c : ℝ) (h : a+b+c=1) :
    oddTriple 1 a b c = 0 ∧ oddTriple 3 a b c = 24*a*b*c ∧
    oddTriple 5 a b c = 80*a*b*c*(a^2+b^2+c^2) := by
  have hc : c=1-a-b := by linarith
  subst c
  dsimp [oddTriple]
  constructor <;> [ring; constructor <;> ring]

def tripleQ (a b c : ℝ) := (125/24)*a*b*c*(25*(a^2+b^2+c^2)-3)

theorem Q_eq {a b c : ℝ} (h : a+b+c=1) :
    Q (oddTriple 1 a b c) (oddTriple 3 a b c) (oddTriple 5 a b c) = tripleQ a b c := by
  obtain ⟨h1,h3,h5⟩ := odd_moments a b c h
  rw [h1,h3,h5]
  dsimp [Q,tripleQ]; ring

private def poly (x y z : ℝ) :=
  let L := x+y+z
  (L+2*x)*(L+2*y)*(L+2*z)*(4*L^2+4*(x^2+y^2+z^2))

private theorem poly_lower (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    24*(a+(a+b)+(a+b+c))^5 ≤ poly a (a+b) (a+b+c) := by
  apply sub_nonneg.mp
  unfold poly
  ring_nf
  positivity

private theorem poly_upper (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    poly a (a+b) (a+b+c) ≤ 25*(a+(a+b)+(a+b+c))^5 := by
  let S := 8*c^3*(a-b)^2 + c^2*(c-10/3*a)^2*(c+17/3*a)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hr : 0 ≤ 25*(a+(a+b)+(a+b+c))^5 - poly a (a+b) (a+b+c) - S := by
    dsimp [S,poly]
    ring_nf
    positivity
  linarith only [hr,hS]

theorem tripleQ_bounds (a b c : ℝ) (ha : 1/5 ≤ a) (hab : a≤b) (hbc : b≤c)
    (h : a+b+c=1) :
    1 ≤ tripleQ a b c ∧ tripleQ a b c ≤ 25/24 := by
  let x := 5*a-1
  let y := 5*b-1
  let z := 5*c-1
  have hl : x+y+z=2 := by dsimp [x,y,z]; linarith
  have hh := poly_lower x (y-x) (z-y) (by dsimp [x]; linarith)
    (by dsimp [x,y]; linarith) (by dsimp [y,z]; linarith)
  have hu := poly_upper x (y-x) (z-y) (by dsimp [x]; linarith)
    (by dsimp [x,y]; linarith) (by dsimp [y,z]; linarith)
  have hx : x+(y-x)=y := by ring
  have hy : y+(z-y)=z := by ring
  rw [hx,hy,hl] at hh hu
  unfold poly at hh hu
  rw [hl] at hh hu
  have hp : (2+2*x)*(2+2*y)*(2+2*z)*(4*2^2+4*(x^2+y^2+z^2)) =
      768*tripleQ a b c := by
    dsimp [x,y,z,tripleQ]
    have hc' : c=1-a-b := by linarith
    rw [hc']
    ring
  rw [hp] at hh hu
  constructor <;> linarith

theorem odd_model_surplus {I : ℝ} (h : I ≤ 0.406092) : 3-7*(25/24)*I > 0.038 := by
  linarith

def ridge (β x : ℝ) : ℤ := if β < x ∧ x < 1/2 then 1 else 0

theorem triple_ridge {a b c β : ℝ} (ha : 1/5 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a+b+c=1) (hβ : 2/5 ≤ β) :
    -ridge β a-ridge β b-ridge β c+ridge β (a+b)+ridge β (a+c)+ridge β (b+c) =
      (if 1/2 < c ∧ c < 1-β then 1 else 0) - ridge β c := by
  have hb : b≤β := by linarith
  have h1 : ¬(β<a ∧ a<1/2) := by rintro ⟨h,_⟩; linarith
  have h2 : ¬(β<b ∧ b<1/2) := by rintro ⟨h,_⟩; linarith
  have h3 : ¬(β<a+c ∧ a+c<1/2) := by rintro ⟨_,h⟩; linarith
  have h4 : ¬(β<b+c ∧ b+c<1/2) := by rintro ⟨_,h⟩; linarith
  have h5 : (β<a+b ∧ a+b<1/2) ↔ (1/2<c ∧ c<1-β) := by
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [ridge,h1,h2,h3,h4,↓reduceIte,h5]
  ring

theorem even_endpoint_obstruction {c f g h B D : ℝ} (hb : 0≤B) (hbu : B≤0.941)
    (hdl : 0.445≤D) (hdu : D≤0.447)
    (hp : c+f+g+h≤3)
    (hA : c+96/125*g+576/625*h≤ -7)
    (hB : c+8/9*g+80/81*h≤ -7)
    (hC : c+3/4*g+15/16*h≤ -7) :
    (B+D)*c+B*f+(B+9/25)*g+(B+531/1250)*h+3*(5/288) < -0.23 := by
  let p := 625*D/21-737/56
  let q := 150417/35000-324*D/35
  let r := 38776/4375-2048*D/105
  have hp0 : 0≤p := by dsimp [p]; linarith
  have hq0 : 0≤q := by dsimp [q]; linarith
  have hr0 : 0≤r := by dsimp [r]; linarith
  have hcomb : B*(c+f+g+h)+p*(c+96/125*g+576/625*h)+q*(c+8/9*g+80/81*h)+
      r*(c+3/4*g+15/16*h) =
      (B+D)*c+B*f+(B+9/25)*g+(B+531/1250)*h := by dsimp [p,q,r]; ring
  have htotal : p+q+r=D := by dsimp [p,q,r]; ring
  linarith only [hcomb,htotal,mul_le_mul_of_nonneg_left hp hb,mul_le_mul_of_nonneg_left hA hp0,
    mul_le_mul_of_nonneg_left hB hq0,mul_le_mul_of_nonneg_left hC hr0,hbu,hdl]

end
end TripleShortMoment
#print axioms TripleShortMoment.tripleQ_bounds
#print axioms TripleShortMoment.even_endpoint_obstruction

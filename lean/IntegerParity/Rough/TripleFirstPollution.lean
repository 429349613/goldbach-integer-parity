import Mathlib.Tactic

namespace TripleFirstPollution

def phi (L v : ℝ) := 3777*L^4*v+1750*L^2*v^3-4375*v^5

def phiPos (L v : ℝ) := phi L (max v 0)

theorem complementary (L v : ℝ) : phiPos L v + phiPos L (-v) = phi L |v| := by
  by_cases h : 0 ≤ v
  · simp [phiPos,phi, abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -v≤0)]
  · have hn := le_of_not_ge h
    simp [phiPos,phi,abs_of_nonpos hn,max_eq_right hn,max_eq_left (by linarith : 0≤-v)]

def alternating4 (a b c d : ℝ) :=
  let L := a+b+c+d
  let f := fun s => phiPos L (L-2*s)
  f 0-f a-f b-f c-f d+f (a+b)+f (a+c)+f (a+d)+f (b+c)+f (b+d)+f (c+d)
    -f (a+b+c)-f (a+b+d)-f (a+c+d)-f (b+c+d)+f L

private def chart (s t a b c d : ℝ) :=
  let L := a+b+c+d
  phi L L -phi L (L-2*a) -phi L (L-2*b) -phi L (L-2*c) -phi L (s*(L-2*d))
    +phi L (L-2*(a+b))+phi L (L-2*(a+c))+phi L (t*(L-2*(a+d)))

private theorem chart_formula {a b c d : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (s t : ℝ) (hs : |a+b+c+d-2*d|=s*(a+b+c+d-2*d))
    (ht : |a+b+c+d-2*(a+d)|=t*(a+b+c+d-2*(a+d))) :
    alternating4 a b c d = chart s t a b c d := by
  let L := a+b+c+d
  have h (x y : ℝ) (hxy : x+y=L) :
      phiPos L (L-2*x)+phiPos L (L-2*y)=phi L |L-2*x| := by
    rw [show L-2*y=-(L-2*x) by linarith, complementary]
  have hh := h 0 L (by ring)
  simp only [mul_zero,sub_zero,abs_of_nonneg (by dsimp [L]; linarith : 0≤L)] at hh
  have h1 := h a (b+c+d) (by dsimp [L]; ring)
  have h2 := h b (a+c+d) (by dsimp [L]; ring)
  have h3 := h c (a+b+d) (by dsimp [L]; ring)
  have h4 := h d (a+b+c) (by dsimp [L]; ring)
  have h5 := h (a+b) (c+d) (by dsimp [L]; ring)
  have h6 := h (a+c) (b+d) (by dsimp [L]; ring)
  have h7 := h (a+d) (b+c) (by dsimp [L]; ring)
  rw [abs_of_nonneg (by dsimp [L]; linarith)] at h1 h2 h3 h5 h6
  rw [hs] at h4
  rw [ht] at h7
  dsimp only [alternating4,chart]
  dsimp [L] at hh h1 h2 h3 h4 h5 h6 h7
  simp only [mul_zero,sub_zero]
  linarith only [hh,h1,h2,h3,h4,h5,h6,h7]

private def grid (s t x y z w : ℝ) := chart s t x (x+y) (x+y+z) (x+y+z+w)

private theorem first (p r t u : ℝ) (hp : 0≤p) (hr : 0≤r) (ht : 0≤t) (hu : 0≤u) :
    grid 1 1 p (r+t) u r ≤ 0 := by
  apply sub_nonneg.mp
  dsimp [grid,chart,phi]; ring_nf; positivity

private theorem second (p r t u : ℝ) (hp : 0≤p) (hr : 0≤r) (ht : 0≤t) (hu : 0≤u) :
    grid 1 (-1) (p+r) t u (t+2*r) ≤ 0 := by
  apply sub_nonneg.mp
  dsimp [grid,chart,phi]; ring_nf; positivity

private theorem third (p r t u : ℝ) (hp : 0≤p) (hr : 0≤r) (ht : 0≤t) (hu : 0≤u) :
    grid (-1) (-1) p r t (2*p+r+u) ≤ 0 := by
  apply sub_nonneg.mp
  dsimp [grid,chart,phi]; ring_nf; positivity

theorem four_nonpos {a b c d : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    alternating4 a b c d ≤ 0 := by
  by_cases h1 : d-c≤b-a
  · rw [chart_formula ha hab hbc hcd 1 1 (by rw [abs_of_nonneg (by linarith),one_mul])
      (by rw [abs_of_nonneg (by linarith),one_mul])]
    convert first a (d-c) (b-a-(d-c)) (c-b) ha (by linarith) (by linarith) (by linarith) using 1;
      dsimp [grid]; ring_nf
  by_cases h2 : d-c≤2*a+(b-a)
  · rw [chart_formula ha hab hbc hcd 1 (-1) (by rw [abs_of_nonneg (by linarith),one_mul])
      (by rw [abs_of_nonpos (by linarith),neg_one_mul])]
    let r := ((d-c)-(b-a))/2
    convert second (a-r) r (b-a) (c-b) (by dsimp [r]; linarith) (by dsimp [r]; linarith)
      (by linarith) (by linarith) using 1; dsimp [grid,r]; ring_nf
  · rw [chart_formula ha hab hbc hcd (-1) (-1) (by rw [abs_of_nonpos (by linarith),neg_one_mul])
      (by rw [abs_of_nonpos (by linarith),neg_one_mul])]
    convert third a (b-a) (c-b) (d-c-2*a-(b-a)) ha
      (by linarith) (by linarith) (by linarith) using 1; dsimp [grid]; ring_nf

noncomputable def equalSix (j : ℕ) : ℝ :=
  1 - 6*(2/3:ℝ)^j + 15*(1/3:ℝ)^j

theorem balanced_six :
    3*equalSix 1 - (875/384)*(5*equalSix 5-2*equalSix 3-3*equalSix 1)
      = (121031/7776:ℝ) := by norm_num [equalSix]

theorem nonrough_two {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/5) :
    phi 1 1 - phi 1 (1-2*a) ≤ 0 := by
  let x := 1-2*a
  have hx : 3/5 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  change phi 1 1 - phi 1 x ≤ 0
  have hfactor : phi 1 1-phi 1 x =
      (1-x)*(1152-875*x*(1+x)*(3+5*x^2)) := by unfold phi; ring
  rw [hfactor]
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  have h₁ : (3/5 : ℝ)*(1+3/5)*3 ≤ x*(1+x)*(3+5*x^2) := by gcongr; nlinarith
  linarith only [h₁]

#print axioms four_nonpos
#print axioms balanced_six
#print axioms nonrough_two

end TripleFirstPollution

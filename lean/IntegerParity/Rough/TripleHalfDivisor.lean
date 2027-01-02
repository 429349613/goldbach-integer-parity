import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RoughFifthHalfDivisor

noncomputable def step (x : ℝ) : ℝ := if 2*x < 1 then 1 else 0
def ramp (x : ℝ) : ℝ := max (1-2*x) 0

def pair (f : ℝ → ℝ) (a b : ℝ) : ℝ := f 0 - f a - f b + f (a+b)
def triple (f : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  f 0 - f a - f b - f c + f (a+b) + f (a+c) + f (b+c) - f (a+b+c)
def four (f : ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  f 0 - f a - f b - f c - f d
    + f (a+b) + f (a+c) + f (a+d) + f (b+c) + f (b+d) + f (c+d)
    - f (a+b+c) - f (a+b+d) - f (a+c+d) - f (b+c+d) + f (a+b+c+d)

theorem step_compl (a b : ℝ) (hs : a+b=1) (hn : 2*a≠1) :
    step a + step b = 1 := by
  unfold step
  rcases lt_or_gt_of_ne hn with h|h
  · have hb : ¬2*b<1 := by linarith
    simp [h,hb]
  · have hb : 2*b<1 := by linarith
    simp [not_lt.mpr h.le,hb]

theorem ramp_compl (a b : ℝ) (hs : a+b=1) : ramp a - ramp b = 1-2*a := by
  unfold ramp
  rcases le_total (1-2*a) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0≤1-2*b)]; linarith
  · rw [max_eq_left h,max_eq_right (by linarith : 1-2*b≤0)]; ring

theorem prime_values : step 0-step 1=1 ∧ ramp 0-ramp 1=1 := by norm_num [step,ramp]

theorem two_values {a b : ℝ} (hs : a+b=1) (h : a<b) :
    pair step a b=0 ∧ pair ramp a b=2*a := by
  have ha : 2*a<1 := by linarith
  have hb : 1<2*b := by linarith
  simp [pair,hs,step,ramp,ha,not_lt.mpr hb.le,max_eq_left (by linarith : 0≤1-2*a),
    max_eq_right (by linarith : 1-2*b≤0)]

theorem three_ramp {a b c : ℝ} (hs : a+b+c=1) : triple ramp a b c=0 := by
  have h1 := ramp_compl a (b+c) (by linarith)
  have h2 := ramp_compl b (a+c) (by linarith)
  have h3 := ramp_compl c (a+b) (by linarith)
  rw [triple,hs]
  have h0 := prime_values.2
  linarith

theorem three_step {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hs : a+b+c=1) (hn : c≠a+b) :
    triple step a b c = if c<a+b then -2 else 0 := by
  have ha' : 2*a<1 := by linarith
  have hb' : 2*b<1 := by linarith
  have hac : ¬2*(a+c)<1 := by linarith
  have hbc' : ¬2*(b+c)<1 := by linarith
  by_cases h : c<a+b
  · have hc : 2*c<1 := by linarith
    have hab' : ¬2*(a+b)<1 := by linarith
    norm_num [triple,step,ha',hb',hc,hac,hbc',hab',hs,h]
  · have hc : ¬2*c<1 := by linarith
    have hab' : 2*(a+b)<1 := by rcases lt_or_gt_of_ne hn with h'|h' <;> linarith
    norm_num [triple,step,ha',hb',hc,hac,hbc',hab',hs,h]

theorem four_step {a b c d : ℝ} (hs : a+b+c+d=1)
    (ha : 2*a≠1) (hb : 2*b≠1) (hc : 2*c≠1) (hd : 2*d≠1)
    (hab : 2*(a+b)≠1) (hac : 2*(a+c)≠1) (had : 2*(a+d)≠1) :
    four step a b c d=0 := by
  have h1 := step_compl a (b+c+d) (by linarith) ha
  have h2 := step_compl b (a+c+d) (by linarith) hb
  have h3 := step_compl c (a+b+d) (by linarith) hc
  have h4 := step_compl d (a+b+c) (by linarith) hd
  have h5 := step_compl (a+b) (c+d) (by linarith) hab
  have h6 := step_compl (a+c) (b+d) (by linarith) hac
  have h7 := step_compl (a+d) (b+c) (by linarith) had
  rw [four,hs]
  have h0 : step 0=1 := by norm_num [step]
  have h8 : step 1=0 := by norm_num [step]
  linarith

private theorem pair_ramps {a b c d : ℝ} (hs : a+b+c+d=1)
    (ha : 1/5≤a) (hb : 1/5≤b) (hc : 1/5≤c) (hd : 1/5≤d) :
    0 ≤ ramp (a+b)+ramp (c+d) ∧ ramp (a+b)+ramp (c+d) ≤ 1/5 := by
  unfold ramp
  rcases le_total (1-2*(a+b)) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0≤1-2*(c+d))]
    constructor <;> linarith
  · rw [max_eq_left h,max_eq_right (by linarith : 1-2*(c+d)≤0)]
    constructor <;> linarith

theorem four_ramp {a b c d : ℝ} (hs : a+b+c+d=1)
    (ha : 1/5≤a) (hb : 1/5≤b) (hc : 1/5≤c) (hd : 1/5≤d) :
    -1 ≤ four ramp a b c d ∧ four ramp a b c d ≤ -(2/5) := by
  have h1 := pair_ramps hs ha hb hc hd
  have h2 := pair_ramps (show a+c+b+d=1 by linarith) ha hc hb hd
  have h3 := pair_ramps (show a+d+b+c=1 by linarith) ha hd hb hc
  have hsmall (x : ℝ) (hx : 2*x≤1) : ramp x=1-2*x := max_eq_left (by linarith)
  have hbig (x : ℝ) (hx : 1≤2*x) : ramp x=0 := max_eq_right (by linarith)
  simp only [four,hsmall a (by linarith),hsmall b (by linarith),
    hsmall c (by linarith),hsmall d (by linarith),hsmall 0 (by norm_num),
    hbig (a+b+c) (by linarith),hbig (a+b+d) (by linarith),
    hbig (a+c+d) (by linarith),hbig (b+c+d) (by linarith),
    hbig (a+b+c+d) (by linarith)]
  constructor <;> linarith [h1.1,h2.1,h3.1,h1.2,h2.2,h3.2]

theorem five_outside_budget : (1:ℤ)-5+10=6 ∧ (7:ℤ)*6=2*21 := by norm_num

theorem five_sieve_cost :
    (8/3:ℚ)*21*3125*(9/10)^4/(24*120*96)=1701/4096 := by norm_num

theorem polynomial_main_coefficient :
    (-2/3:ℚ)*(-6-7*(125/384)*(5*(-10)-2*(-6)-3*(-2))) = -(803/18) := by norm_num

theorem five_balanced_contraction (m u : ℝ) (hm : 0 ≤ m) (hu : u ≤ 1/2) :
    (1/5 : ℝ)/10+9*m/10 ≥ 1/50 ∧ (2/5:ℝ)/10+9*u/10 ≤ 49/100 := by
  constructor <;> linarith

theorem balanced_trade (u a b c : ℝ) :
    (u+a+b+c)+u+u = (u+a)+(u+b)+(u+c) := by ring

end RoughFifthHalfDivisor

#print axioms RoughFifthHalfDivisor.three_step
#print axioms RoughFifthHalfDivisor.three_ramp
#print axioms RoughFifthHalfDivisor.four_ramp

import IntegerParity.Boxes.BoxGrid
import IntegerParity.Quadrature.Grid30000Data

open Finset
namespace FineGrid
open CentralBoxPrimeMass

private def H : ℚ := 30000
private def P : ℚ := H^3
private def D (i : ℕ) : ℚ := H-i-2-1/H^2
private def C (i : ℕ) : ℚ := 10^12*(P+1)*(P+i)/((i:ℚ)*P^2*H^2)
private def F (i j : ℕ) : ℚ := C i*(P+j)/((j:ℚ)*(D i-j))

private theorem facts {i j : ℕ} (hi : i∈gridRows 30000) (hj : j∈gridCols 30000 i) :
    0 < i ∧ 0 < j ∧ i+j+3 ≤ 30000 ∧ 0 < D i-j := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  obtain ⟨h3,h4⟩ := mem_Icc.mp hj
  have hb : i+j+3≤30000 := by omega
  have hc : (i:ℚ)+j+3≤30000 := by exact_mod_cast hb
  exact ⟨by omega,by omega,hb,by dsimp [D,H]; linarith⟩

private theorem eval_budget {i j : ℕ} (hi : i∈gridRows 30000) (hj : j∈gridCols 30000 i) :
    10^12*boxBudget 30000 i j = F i j := by
  obtain ⟨h1,h2,_,hd⟩ := facts hi hj
  have hi0 : (i:ℚ)≠0 := by positivity
  have hj0 : (j:ℚ)≠0 := by positivity
  have hden : 1-edge 30000 (i+1)-edge 30000 (j+1)-gap 30000 = (D i-j)/H := by
    dsimp [edge,gap,D,H]
    push_cast; ring
  have ratio (k : ℕ) (hk : 0<k) :
      (edge 30000 (k+1)-edge 30000 k)/edge 30000 k + gap 30000 = (P+k)/((k:ℚ)*P) := by
    dsimp [edge,gap,P,H]
    push_cast
    field_simp
    ring
  rw [boxBudget,hden,ratio i h1,ratio j h2]
  dsimp only [F,C]
  field_simp [gap,P,H,hd.ne',hi0,hj0]
  norm_num [gap,P,H]
  ring

private theorem partial_fraction {i j : ℕ} (hi : i∈gridRows 30000) (hj : j∈gridCols 30000 i) :
    F i j = (C i*(P/(D i)))*(1/(j:ℚ)) + (C i*(1+P/(D i)))*(1/(D i-j)) := by
  obtain ⟨_,h2,_,hd⟩ := facts hi hj
  have hj0 : (j:ℚ)≠0 := by positivity
  have hD : 0 < D i := by linarith [(show 0≤(j:ℚ) by positivity)]
  unfold F
  field_simp [hd.ne',hD.ne',hj0]
  ring

private theorem recip_pair {a b x y : ℚ} (ha : 0<a) (hax : a≤x) (hxb : x≤b)
    (he : x+y=a+b) : 1/x+1/y ≤ 1/a+1/b := by
  have hx : 0<x := by linarith
  have hy : 0<y := by linarith
  have hb : 0<b := by linarith
  have hprod : a*b≤x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)]
  calc
    _ = (x+y)/(x*y) := by field_simp; ring
    _ = (a+b)/(x*y) := by rw [he]
    _ ≤ (a+b)/(a*b) := div_le_div_of_nonneg_left (by positivity) (mul_pos ha hb) hprod
    _ = _ := by field_simp; ring

private theorem real_pair {i a b x y : ℕ} (hi : i∈gridRows 30000)
    (ha : a∈gridCols 30000 i) (hb : b∈gridCols 30000 i)
    (hx : x∈gridCols 30000 i) (hy : y∈gridCols 30000 i)
    (hat : a≤x) (htb : x≤b) (hsum : x+y=a+b) :
    F i x + F i y ≤ F i a + F i b := by
  have ha' : 0 < (a:ℚ) := by exact_mod_cast (facts hi ha).2.1
  have hD := (facts hi hb).2.2.2
  have hat' : (a:ℚ)≤x := by exact_mod_cast hat
  have htb' : (x:ℚ)≤b := by exact_mod_cast htb
  have hs : (x:ℚ)+y=a+b := by exact_mod_cast hsum
  have hfirst := recip_pair ha' hat' htb' hs
  have hsecond := recip_pair (a:=D i-b) (b:=D i-a) (x:=D i-x) (y:=D i-y)
    hD (by linarith) (by linarith) (by linarith)
  have hC : 0 ≤ C i := by dsimp [C,P,H]; positivity
  have hdi : 0 ≤ D i := by linarith [(show 0≤(b:ℚ) by positivity)]
  have hP : 0 < P := by norm_num [P,H]
  have h1 := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hC (div_nonneg hP.le hdi))
  have h2 := mul_le_mul_of_nonneg_left hsecond
    (mul_nonneg hC (show 0 ≤ 1+P/D i by positivity))
  rw [partial_fraction hi hx,partial_fraction hi hy,partial_fraction hi ha,partial_fraction hi hb]
  linarith only [h1,h2]

private theorem fast_bound {i j : ℕ} (hi : i∈gridRows 30000) (hj : j∈gridCols 30000 i) :
    F i j ≤ (fast 30000 i j:ℚ) := by
  obtain ⟨h1,h2,hroom,hd⟩ := facts hi hj
  let n := 10^12*((30000:ℕ)^3+1)*(30000^3+i)*(30000^3+j)
  let q := (30000^2*(30000-i-j-2)-1)*i*j*(30000^3)^2
  have hsub : 1 ≤ 30000-i-j-2 := by omega
  have hp0 : 1 ≤ 30000^2*(30000-i-j-2) := Nat.mul_pos (by decide) hsub
  have hp : 1 < 30000^2*(30000-i-j-2) := by
    have h := Nat.mul_le_mul_left (30000^2) hsub
    norm_num at h; omega
  have hfac0 : 0<30000^2*(30000-i-j-2)-1 := by omega
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hfac0 h1) h2) (by decide)
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hs2 : (((30000-i-j-2:ℕ):ℕ):ℚ) = 30000-(i:ℚ)-j-2 := by
    rw [Nat.cast_sub (show 2≤30000-i-j by omega),Nat.cast_sub (show j≤30000-i by omega),
      Nat.cast_sub (show i≤30000 by omega)]
    norm_num
  have hf : ((30000^2*(30000-i-j-2)-1:ℕ):ℚ) = H^2*(D i-j) := by
    rw [Nat.cast_sub hp0,Nat.cast_mul,hs2]
    norm_num [D,H]
    ring
  have hqcast : (q:ℚ)=H^2*(D i-j)*(i:ℚ)*j*P^2 := by
    dsimp only [q]
    simp only [Nat.cast_mul,hf,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have he : (F i j)*(q:ℚ)=(n:ℚ) := by
    rw [hqcast]
    dsimp only [F,C,n]
    push_cast
    field_simp [hd.ne',show P≠0 by norm_num [P,H],show H≠0 by norm_num [H],
      show (i:ℚ)≠0 by positivity,show (j:ℚ)≠0 by positivity]
    norm_num [P,H]
  change F i j ≤ ((n/q+1:ℕ):ℚ)
  have hu := Nat.lt_mul_div_succ n hq
  have hu' : (n:ℚ) ≤ ((n/q+1:ℕ):ℚ)*(q:ℚ) := by exact_mod_cast
    (show n≤(n/q+1)*q by simpa [Nat.mul_comm q] using hu.le)
  exact (mul_le_mul_iff_left₀ hq').mp (he.le.trans hu')

theorem rounded_pair {i a b x y : ℕ} (hi : i∈gridRows 30000)
    (ha : a∈gridCols 30000 i) (hb : b∈gridCols 30000 i)
    (hx : x∈gridCols 30000 i) (hy : y∈gridCols 30000 i)
    (hat : a≤x) (htb : x≤b) (hsum : x+y=a+b) :
    roundedBudget 30000 i x + roundedBudget 30000 i y ≤
      2*((fast 30000 i a + fast 30000 i b)/2+2:ℕ) := by
  have h1 := Int.ceil_lt_add_one (10^12*boxBudget 30000 i x)
  have h2 := Int.ceil_lt_add_one (10^12*boxBudget 30000 i y)
  change ((roundedBudget 30000 i x:ℤ):ℚ)<_ at h1
  change ((roundedBudget 30000 i y:ℤ):ℚ)<_ at h2
  rw [eval_budget hi hx] at h1
  rw [eval_budget hi hy] at h2
  have h3 := real_pair hi ha hb hx hy hat htb hsum
  have hh : roundedBudget 30000 i x + roundedBudget 30000 i y ≤
      (fast 30000 i a:ℤ)+fast 30000 i b+2 := by
    exact_mod_cast (show ((roundedBudget 30000 i x:ℤ):ℚ)+((roundedBudget 30000 i y:ℤ):ℚ) ≤
      (fast 30000 i a:ℚ)+(fast 30000 i b:ℚ)+2 by linarith only [h1,h2,h3,fast_bound hi ha,fast_bound hi hb])
  omega

end FineGrid
#print axioms FineGrid.rounded_pair

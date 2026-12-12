import IntegerParity.Boxes.BoxGrid
import IntegerParity.Quadrature.Grid30000Data

open Finset FineGrid
namespace CentralBoxPrimeMass

/- The integer majorant avoids reducing the large rational sum in the kernel. -/
private def H : ℚ := 1500
private def P : ℚ := H^3
private def D (i : ℕ) : ℚ := H-i-2-1/H^2
private def C (i : ℕ) : ℚ := 10^12*(P+1)*(P+i)/((i:ℚ)*P^2*H^2)
private def F (i j : ℕ) : ℚ := C i*(P+j)/((j:ℚ)*(D i-j))

private theorem facts {i j : ℕ} (hi : i∈gridRows 1500) (hj : j∈gridCols 1500 i) :
    0 < i ∧ 0 < j ∧ i+j+3 ≤ 1500 ∧ 0 < D i-j := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  obtain ⟨h3,h4⟩ := mem_Icc.mp hj
  have hb : i+j+3≤1500 := by omega
  have hc : (i:ℚ)+j+3≤1500 := by exact_mod_cast hb
  exact ⟨by omega,by omega,hb,by dsimp [D,H]; linarith⟩

private theorem eval_budget {i j : ℕ} (hi : i∈gridRows 1500) (hj : j∈gridCols 1500 i) :
    10^12*boxBudget 1500 i j = F i j := by
  obtain ⟨h1,h2,_,hd⟩ := facts hi hj
  have hi0 : (i:ℚ)≠0 := by positivity
  have hj0 : (j:ℚ)≠0 := by positivity
  have hden : 1-edge 1500 (i+1)-edge 1500 (j+1)-gap 1500 = (D i-j)/H := by
    dsimp [edge,gap,D,H]
    push_cast; ring
  have ratio (k : ℕ) (hk : 0<k) :
      (edge 1500 (k+1)-edge 1500 k)/edge 1500 k + gap 1500 = (P+k)/((k:ℚ)*P) := by
    dsimp [edge,gap,P,H]
    push_cast
    field_simp
    ring
  rw [boxBudget,hden,ratio i h1,ratio j h2]
  dsimp only [F,C]
  field_simp [gap,P,H,hd.ne',hi0,hj0]
  norm_num [gap,P,H]
  ring

private theorem fast_bound {i j : ℕ} (hi : i∈gridRows 1500) (hj : j∈gridCols 1500 i) :
    F i j ≤ (fast 1500 i j:ℚ) := by
  obtain ⟨h1,h2,hroom,hd⟩ := facts hi hj
  let n := 10^12*((1500:ℕ)^3+1)*(1500^3+i)*(1500^3+j)
  let q := (1500^2*(1500-i-j-2)-1)*i*j*(1500^3)^2
  have hsub : 1 ≤ 1500-i-j-2 := by omega
  have hp0 : 1 ≤ 1500^2*(1500-i-j-2) := Nat.mul_pos (by decide) hsub
  have hp : 1 < 1500^2*(1500-i-j-2) := by
    have h := Nat.mul_le_mul_left (1500^2) hsub
    norm_num at h; omega
  have hfac0 : 0<1500^2*(1500-i-j-2)-1 := by omega
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hfac0 h1) h2) (by decide)
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hs2 : (((1500-i-j-2:ℕ):ℕ):ℚ) = 1500-(i:ℚ)-j-2 := by
    rw [Nat.cast_sub (show 2≤1500-i-j by omega),Nat.cast_sub (show j≤1500-i by omega),
      Nat.cast_sub (show i≤1500 by omega)]
    norm_num
  have hf : ((1500^2*(1500-i-j-2)-1:ℕ):ℚ) = H^2*(D i-j) := by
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

private def cap : ℕ :=
  ∑ i ∈ gridRows 1500, ∑ j ∈ gridCols 1500 i, fast 1500 i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 500000 in
private theorem eval_cap : cap = 410390801475 := by decide +kernel

theorem cert1500 : roundedTotal 1500 ≤ 410391000000 := by
  calc
    roundedTotal 1500 ≤ ∑ i ∈ gridRows 1500, ∑ j ∈ gridCols 1500 i, (fast 1500 i j : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      unfold roundedBudget
      apply Int.ceil_le.mpr
      rw [eval_budget hi hj]
      exact_mod_cast fast_bound hi hj
    _ = (cap : ℤ) := by
      unfold cap
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.cast_sum]
    _ ≤ 410391000000 := by rw [eval_cap]; norm_num

end CentralBoxPrimeMass
#print axioms CentralBoxPrimeMass.cert1500

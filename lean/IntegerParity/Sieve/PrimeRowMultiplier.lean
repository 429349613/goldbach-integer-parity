import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

namespace Goldbach.PrimeRowMultiplier

theorem same_row {p N a b t q q' : ℕ} (hp : Nat.Prime p) (hN : ¬p ∣ N)
    (ha : a < p) (hb : b < p)
    (h1 : N = a*t + p*q) (h2 : N = b*t + p*q') : a = b := by
  have hpt : ¬p ∣ t := by
    intro ht
    apply hN
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right ht a) (dvd_mul_right p q)
  have hres1 : N % p = (a*t) % p := by rw [h1]; simp [Nat.add_mod]
  have hres2 : N % p = (b*t) % p := by rw [h2]; simp [Nat.add_mod]
  have hij : a*t ≡ b*t [MOD p] := hres1.symm.trans hres2
  have hab : a ≡ b [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime ((hp.coprime_iff_not_dvd.mpr hpt).gcd_eq_one) hij
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab

#print axioms same_row

theorem no_wrap {N b t e : ℕ} (hpos : 0 < b*t+e) (hlt : b*t+e < 2*N)
    (hdiv : N ∣ b*t+e) : b*t+e = N := by
  obtain ⟨j, hj⟩ := hdiv
  by_cases h0 : j = 0
  · have hz : b*t+e = 0 := hj.trans (by simp [h0])
    exact False.elim ((Nat.ne_of_gt hpos) hz)
  by_cases h1 : j = 1
  · simpa [h1] using hj
  have h2 : 2 ≤ j := by omega
  have hge : 2*N ≤ N*j := by
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_left N h2)
  omega

#print axioms no_wrap

end Goldbach.PrimeRowMultiplier

import Mathlib.RingTheory.Coprime.Basic

namespace RoughReflectedPredecessor

theorem common_dvd_iff (u v a b d : ℤ) (hc : IsCoprime u v) :
    (d ∣ u-v*a ∧ d ∣ u-v*b) ↔ (d ∣ u-v*a ∧ d ∣ b-a) := by
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    obtain ⟨x, y, hxy⟩ := hc
    have hbez : x*(u-v*a)+(y+x*a)*v=1 := by
      calc
        _ = x*u+y*v := by ring
        _ = 1 := hxy
    have hdiff : v*(b-a)=d*(r-s) := by
      calc
        _ = (u-v*a)-(u-v*b) := by ring
        _ = _ := by rw [hr,hs]; ring
    refine ⟨⟨r, hr⟩, ⟨x*r*(b-a)+(y+x*a)*(r-s), ?_⟩⟩
    calc
      b-a = (x*(u-v*a)+(y+x*a)*v)*(b-a) := by rw [hbez]; ring
      _ = x*(u-v*a)*(b-a)+(y+x*a)*(v*(b-a)) := by ring
      _ = _ := by rw [hr,hdiff]; ring
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨⟨r, hr⟩, ⟨r-v*s, ?_⟩⟩
    calc
      u-v*b = (u-v*a)-v*(b-a) := by ring
      _ = _ := by rw [hr,hs]; ring

#print axioms common_dvd_iff

end RoughReflectedPredecessor

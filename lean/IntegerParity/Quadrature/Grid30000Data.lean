import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace FineGrid
open Finset

def fast (H i j : ℕ) : ℕ :=
  let p := H^3
  10^12*(p+1)*(p+i)*(p+j)/((H^2*(H-i-j-2)-1)*i*j*p^2)+1

def last (i : ℕ) := (30000-1-i)/2
def left (i k : ℕ) := i+256*k
def right (i k : ℕ) := min (last i) (left i k+255)
def per (i k : ℕ) := (fast 30000 i (left i k)+fast 30000 i (right i k))/2+2
def charge (i k : ℕ) := (right i k+1-left i k)*per i k
def row (i : ℕ) := ∑ k∈range ((last i-i)/256+1),charge i k
def segment (k : ℕ) := ∑ j∈range 100,row (6000+100*k+j)

end FineGrid

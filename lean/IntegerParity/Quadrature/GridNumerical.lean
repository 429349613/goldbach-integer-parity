import IntegerParity.Quadrature.GridEndpoints0
import IntegerParity.Quadrature.GridEndpoints1
import IntegerParity.Quadrature.GridEndpoints2
import IntegerParity.Quadrature.GridEndpoints3
import IntegerParity.Quadrature.GridEndpoints4
import Mathlib.Tactic.IntervalCases

namespace FineGrid
open Finset
def table (k : ℕ) := ([22472679715,21634515397,20822035031,20033766753,19268373410,18524556496,17801116780,17096947087,16410942447,15742138855,15089562692,14452340084,13829619294,13220563390,12624449623,12040533356,11468116733,10906553899,10355185209,9813446704,9280721358,8756474585,8240171551,7731269660,7229307789,6733763078,6244212736,5760162715,5281184042,4806850758,4336712695,3870393893,3407436654,2947483807,2490109817,2034906400,1581515045,1129493451,678493542,228084074] : List ℕ)[k]?.getD 0
theorem segment_table {k : ℕ} (hk : k<40) : segment k=table k := by
  interval_cases k
  · exact mass0
  · exact mass1
  · exact mass2
  · exact mass3
  · exact mass4
  · exact mass5
  · exact mass6
  · exact mass7
  · exact mass8
  · exact mass9
  · exact mass10
  · exact mass11
  · exact mass12
  · exact mass13
  · exact mass14
  · exact mass15
  · exact mass16
  · exact mass17
  · exact mass18
  · exact mass19
  · exact mass20
  · exact mass21
  · exact mass22
  · exact mass23
  · exact mass24
  · exact mass25
  · exact mass26
  · exact mass27
  · exact mass28
  · exact mass29
  · exact mass30
  · exact mass31
  · exact mass32
  · exact mass33
  · exact mass34
  · exact mass35
  · exact mass36
  · exact mass37
  · exact mass38
  · exact mass39
theorem numerical : ∑ k∈range 40,segment k = 406376190605 := by
  rw [sum_congr rfl (fun i hi => segment_table (mem_range.mp hi))]
  decide +kernel
end FineGrid
#print axioms FineGrid.numerical

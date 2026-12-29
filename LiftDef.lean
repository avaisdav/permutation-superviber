import PeakOrder
import Mathlib.Dynamics.PeriodicPts.Lemmas
/-!
The free pair of Note IV has an order governed by a small return map.
This module reduces the inherited normalization to an integer function.
-/
namespace Lift
open _root_.ChainReturns SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 3000000

/-- Direct action of the exceptional pair on the labels 0,...,3m+2. -/
def next (m x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = 1 then 3*m-7
  else if x = 2 then 3*m-8
  else if x ≤ 7 then 3*m+x-9
  else if x = 8 then 3*m
  else if x = 9 then 3*m-1
  else if x = 10 then 2
  else if x ≤ 12 then 3*m+x-10
  else if x = 13 then 1
  else if x = 14 then 3
  else if x%3 = 0 then x-11
  else if x%3 = 1 then x-10
  else x-12


end Lift

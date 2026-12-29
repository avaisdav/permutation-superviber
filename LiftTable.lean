import LiftTrace

/-! The kernel checks 28 small computations. No native execution is trusted. -/
namespace Lift
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

theorem good_all (m : ℕ) (hm : 5 ≤ m) (hu : m ≤ 32) : Good m := by
  interval_cases m <;> decide +kernel

end Lift
#print axioms Lift.good_all

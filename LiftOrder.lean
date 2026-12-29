import LiftMap
import LiftTable
import StripCycles
/-!
A closed, fixed-size evaluation for the order of the exceptional pair.
Only the affine evaluations and their lcm depend on the quotient.
-/
namespace Lift
open Function
set_option maxHeartbeats 1300000

theorem power_iff (m t k : ℕ) (hm : 5 ≤ m) (hu : m ≤ 32) :
    Peak.step (m+28*t) (by omega) ^ k = 1 ↔
    combine t (entries m) ∣ k := by
  have hg := good_all m hm hu
  rw [combine_dvd]
  constructor
  · intro h l hl
    obtain ⟨a,ha,hb,rfl⟩ := mem_entries.mp hl
    rw [← exact_line m t a hm hg ha hb,← isPeriodicPt_iff_minimalPeriod_dvd]
    let i : Fin (3*(m+28*t)+2+1) := ⟨a,by omega⟩
    change (next (m+28*t))^[k] i.val = i.val
    rw [← val_pow (m+28*t) (by omega),h]
    rfl
  · intro h
    apply Strip.closes _ (next (m+28*t)) (val_step _ _)
    intro x _
    by_cases hx : 12 < x
    · exact Or.inl (descends _ _ hx)
    right
    by_cases he : x = 0
    · subst x; exact iterate_fixed (by simp [next]) _
    have hl : row m x ∈ entries m := mem_entries.mpr ⟨x,by omega,by omega,rfl⟩
    have hp := h _ hl
    rw [← exact_line m t x hm hg (by omega) (by omega)] at hp
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr hp

/-- The identity is exact even if distinct affine periods take equal values. -/
theorem order_formula (m t : ℕ) (hm : 5 ≤ m) (hu : m ≤ 32) :
    Peak.periodA (m+28*t) (by omega) = combine t (entries m) := by
  apply Nat.dvd_antisymm
  · rw [Peak.periodA,orderOf_dvd_iff_pow_eq_one,power_iff m t _ hm hu]
  · rw [← power_iff m t _ hm hu]
    exact pow_orderOf_eq_one _

def evaluate (m : ℕ) : ℕ :=
  if m=4 then 20 else combine ((m-5)/28) (entries (5+(m-5)%28))

theorem period_eq (m : ℕ) (hm : 4 ≤ m) : Peak.periodA m hm = evaluate m := by
  unfold evaluate
  split
  next h => subst m; exact Peak.order15
  next h =>
    have he : m = 5+(m-5)%28+28*((m-5)/28) := by omega
    refine Eq.trans ?_ (order_formula (5+(m-5)%28) ((m-5)/28) (by omega) (by omega))
    congr 1

theorem quartic (m : ℕ) (hm : 4 ≤ m) :
    Peak.periodA m hm ≤ (3*m+2)^4 := by
  rw [period_eq]
  unfold evaluate
  split
  next h => subst m; decide
  next h =>
    let a := 5+(m-5)%28
    let t := (m-5)/28
    have he : a+28*t = m := by unfold a t; omega
    have hg := good_all a (by unfold a; omega) (by unfold a; omega)
    have hb := (combine_bound a t _ hg.2).2
    rw [he] at hb
    exact hb.trans (Nat.pow_le_pow_right (by omega) hg.1)

end Lift
#print axioms Lift.order_formula
#print axioms Lift.quartic

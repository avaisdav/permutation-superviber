import LiftDef

/-!
A change of 28 in m adds 84 labels. This amounts to seven steps of
size 12 or four double steps of size 21 on each lifted edge.
-/
namespace Lift
open Function
set_option maxHeartbeats 1100000

/-- The points before arrival are outside the anchor set. -/
structure High (m x k y : ℕ) : Prop where
  ends : (next m)^[k] x = y
  above : ∀ j, j < k → 12 < (next m)^[j] x

theorem High.stop (m x : ℕ) : High m x 0 x :=
  ⟨rfl, by intro j hj; omega⟩

theorem High.extend {m x k y z : ℕ} (h : High m x k y) (hz : 12 < z)
    (he : next m z = x) : High m z (k+1) y := by
  constructor
  · rw [iterate_succ_apply,he,h.ends]
  · rintro (_|j) hj
    · exact hz
    rw [iterate_succ_apply,he]
    exact h.above j (by omega)

theorem high12 (m x k : ℕ) (hx : 7 ≤ x) (h : x%3=2) : High m (x+12*k) k x := by
  induction k with
  | zero => simpa using High.stop m x
  | succ k ih =>
    apply ih.extend (by omega)
    grind (splits := 45) [next]

theorem high21 (m x k : ℕ) (hx : 7 ≤ x) (h : x%3≠2) : High m (x+21*k) (2*k) x := by
  induction k with
  | zero => simpa using High.stop m x
  | succ k ih =>
    have hhi : 12 < next m (x+21*(k+1)) ∧ next m (next m (x+21*(k+1))) = x+21*k := by
      by_cases hr : x%3=0
      · have he : next m (x+21*(k+1)) = x+21*k+10 := by
          grind (splits := 45) [next]
        rw [he]
        grind (splits := 45) [next]
      · have he : next m (x+21*(k+1)) = x+21*k+11 := by
          grind (splits := 45) [next]
        rw [he]
        grind (splits := 45) [next]
    rw [Nat.mul_succ]
    exact (ih.extend hhi.1 hhi.2).extend (by omega) rfl

def rate (m x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ 12 ∧ x ≠ 10 then
    if next m x % 3 = 2 then 7 else 8
  else 0

theorem lift (m t x : ℕ) (hm : 5 ≤ m) :
    High (m+28*t) (next (m+28*t) x) (rate m x*t) (next m x) := by
  unfold rate
  split
  next hx =>
    have he : next (m+28*t) x = next m x + 84*t := by
      grind (splits := 45) [next]
    have hy : 7 ≤ next m x := by grind (splits := 45) [next]
    rw [he]
    split
    next hr =>
      rw [show 84*t=12*(7*t) by omega]
      exact high12 _ _ _ hy hr
    next hr =>
      rw [show 84*t=21*(4*t) by omega, show 8*t=2*(4*t) by omega]
      exact high21 _ _ _ hy hr
  next hx =>
    have he : next (m+28*t) x = next m x := by grind (splits := 45) [next]
    rw [he, Nat.zero_mul]; exact High.stop _ _

/-- Traversal from x to y in k positive steps, avoiding a in the interior. -/
structure Passage (m a x k y : ℕ) : Prop where
  pos : 0 < k
  ends : (next m)^[k] x = y
  skips : ∀ j, 0 < j → j < k → (next m)^[j] x ≠ a

theorem Passage.edge (m t a x : ℕ) (hm : 5 ≤ m) (ha : a ≤ 12) :
    Passage (m+28*t) a x (1+rate m x*t) (next m x) := by
  have h := lift m t x hm
  rw [Nat.add_comm 1]
  refine ⟨by omega,?_,?_⟩
  · rw [iterate_succ_apply,h.ends]
  · rintro (_|j) hj hk
    · omega
    rw [iterate_succ_apply]
    have := h.above j (by omega)
    omega

theorem Passage.join {m a x y z k l : ℕ} (p : Passage m a x k y)
    (q : Passage m a y l z) (hy : y ≠ a) : Passage m a x (k+l) z := by
  have hk := p.pos
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_comm,iterate_add_apply,p.ends,q.ends]
  intro j hj hj'
  rcases lt_trichotomy j k with h|h|h
  · exact p.skips j hj h
  · rw [h,p.ends]; exact hy
  rw [← Nat.sub_add_cancel h.le,iterate_add_apply,p.ends]
  exact q.skips _ (by omega) (by omega)

theorem Passage.minimal {m a k : ℕ} (p : Passage m a a k a) :
    minimalPeriod (next m) a = k := by
  have hi : IsPeriodicPt (next m) k a := p.ends
  have h := hi.minimalPeriod_le p.pos
  exact h.antisymm (le_of_not_gt fun hl =>
    p.skips _ (hi.minimalPeriod_pos p.pos) hl (isPeriodicPt_minimalPeriod _ _))

end Lift
#print axioms Lift.lift

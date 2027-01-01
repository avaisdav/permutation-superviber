import LiftPeak
namespace Cross.Band
open Lift
set_option maxHeartbeats 3200000

private theorem few (a : ℕ) (ha : 5 ≤ a) (hb : a ≤ 32) (hc : a ≠ 31) :
    (entries a).length ≤ 3 := by
  interval_cases a <;> first | omega | decide +kernel

private theorem four_bound (t : ℕ) :
    5161 * combine t (entries 31) ≤ 6 * (3*(31+28*t)+2)^5 := by
  rw [row31]
  let a := 8+7*t
  let b := 9+8*t
  let c := 17+15*t
  let d := 26+23*t
  change 5161 * Nat.lcm a (Nat.lcm b (Nat.lcm c (Nat.lcm d 1))) ≤ _
  rw [Nat.lcm_one_right]
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hc : 0 < c := by unfold c; omega
  have hd : 0 < d := by unfold d; omega
  have hcd := Nat.lcm_pos hc hd
  have h1 := (Nat.lcm_le_mul hb hcd).trans (Nat.mul_le_mul_left b (Nat.lcm_le_mul hc hd))
  have h2 := (Nat.lcm_le_mul ha (Nat.lcm_pos hb hcd)).trans (Nat.mul_le_mul_left a h1)
  refine (Nat.mul_le_mul_left 5161 h2).trans ?_
  unfold a b c d
  have hq : 5161*((8+7*(t:ℚ))*((9+8*t)*((17+15*t)*(26+23*t)))) ≤
      6*(3*(31+28*(t:ℚ))+2)^5 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  exact_mod_cast hq

theorem factor (m : ℕ) (hm : 4 ≤ m) :
    5161 * Peak.periodA m hm ≤ 6 * (3*m+2)^5 := by
  by_cases h : m ≤ 9
  · rw [period_eq]
    interval_cases m <;> decide +kernel
  obtain ⟨a,t,ha,hb,rfl⟩ : ∃ a t : ℕ, 5 ≤ a ∧ a ≤ 32 ∧ m = a+28*t :=
    ⟨5+(m-5)%28,(m-5)/28,by omega,by omega,by omega⟩
  rw [order_formula a t ha hb]
  by_cases hc : a=31
  · subst a; exact four_bound t
  have hr := (combine_bound a t _ (good_all a ha hb).2).2.trans
    (Nat.pow_le_pow_right (by omega) (few a ha hb hc))
  have hs : 5161 ≤ 6*(3*(a+28*t)+2)^2 := by nlinarith
  exact (Nat.mul_le_mul hs hr).trans (by ring_nf; exact le_rfl)

end Cross.Band
#print axioms Cross.Band.factor

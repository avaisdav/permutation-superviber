import LiftEnvelope
import CrossPrice
/-! Uniform polynomial estimate after the linear substitution for Q. -/
namespace Cross
open SuperpermutationBounds.ChainReturns _root_.ChainReturns
open Lift (den0 radius_envelope)
set_option maxHeartbeats 1900000

theorem polynomial (x : ℚ) (hx : 0 ≤ x) :
    let m := x+10
    let s := 3*m+1
    6011 * (m+6) * ((7*m+3)*(11*m+3)-36)^2 *
      (den0 s (2*m^2+2*m-2))^2 ≤ 8*36^2*s^13 := by
  intro m s
  apply sub_nonneg.mp
  unfold den0 s m
  ring_nf
  positivity

def tight (m : ℕ) : Prop :=
  let s : ℚ := (3*m+1 : ℕ)
  let d := (returnOne m:ℚ) - 1
  6011 * Q m * d^2 * (den0 s (2*oneMean m))^2 ≤ 8*s^13

theorem tight_small (m : ℕ) (hm : 7 ≤ m) (hu : m ≤ 8) : tight m := by
  unfold tight
  interval_cases m <;> decide +kernel

theorem tight_all (m : ℕ) (hm : 7 ≤ m) (hx : m ≠ 9) : tight m := by
  by_cases hu : m ≤ 8
  · exact tight_small m hm hu
  have hm' : (10:ℚ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
  have h1 : 36 * (returnOne m:ℚ) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3) := by
    exact_mod_cast radius_envelope m (by omega)
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 36*((returnOne m:ℚ)-1))
    (show 36*((returnOne m:ℚ)-1) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3)-36 by linarith) 2
  have h3 := polynomial ((m:ℚ)-10) (by linarith)
  dsimp only at h3
  rw [sub_add_cancel] at h3
  have hq : (Q m:ℚ) = (m:ℚ)+6 := by
    simp [Q]
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  unfold tight
  dsimp only
  rw [hq,he,show ((3*m+1:ℕ):ℚ) = 3*(m:ℚ)+1 by push_cast; rfl]
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ ((m:ℚ)+6)*(den0 (3*(m:ℚ)+1) (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  linarith only [h3,h4]

end Cross
#print axioms Cross.tight_all

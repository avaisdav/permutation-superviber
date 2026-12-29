import StripExamples
/-! A sharp uniform estimate for the price denominators in the strip branch. -/
namespace Lift
open SuperpermutationBounds.ChainReturns _root_.ChainReturns
set_option maxHeartbeats 2800000

theorem radius_envelope (m : ℕ) (hm : 6 ≤ m) :
    36 * returnOne m ≤ (7*m+3)*(11*m+3) := by
  have hl (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 6*a ≤ 7*m+3)
      (hy : 6*b ≤ 11*m+3) :
      36*Nat.lcm a b ≤ (7*m+3)*(11*m+3) := by
    have hi := Nat.mul_le_mul hx hy
    nlinarith [Nat.lcm_le_mul ha hb]
  unfold returnOne
  split
  · nlinarith
  · have hu := Nat.lcm_le_mul (show 0 < (2*m+1)/3 by omega)
      (show 0 < (7*m+2)/3 by omega)
    have hi := Nat.mul_le_mul (show 3*((2*m+1)/3) ≤ 2*m+1 by omega)
      (show 3*((7*m+2)/3) ≤ 7*m+2 by omega)
    nlinarith
  · nlinarith
  · apply hl <;> omega
  · apply hl <;> omega
  · have hu := Nat.lcm_le_mul (show 0 < (7*m+1)/6 by omega)
      (show 0 < (11*m+5)/6 by omega)
    have hi := Nat.mul_le_mul (show 6*((7*m+1)/6) ≤ 7*m+1 by omega)
      (show 6*((11*m+5)/6) ≤ 11*m+5 by omega)
    nlinarith

def den0 (s : ℚ) (t : ℚ) : ℚ := (s^2-2*s-2)*t-2*s

theorem polynomial (x : ℚ) (hx : 0 ≤ x) :
    let m := x+22
    let s := 3*m+1
    12633 * (2*m^2+4*m) * ((7*m+3)*(11*m+3)-36)^2 *
      (den0 s (2*m^2+2*m-2))^2 ≤ 8*36^2*s^14 := by
  intro m s
  apply sub_nonneg.mp
  unfold den0 s m
  ring_nf
  positivity

def tight (m : ℕ) : Prop :=
  let s : ℚ := (3*m+1 : ℕ)
  let d := (returnOne m:ℚ) - 1
  12633 * Strip.Q m * d^2 * (den0 s (2*oneMean m))^2 ≤ 8*s^14

theorem tight_small (m : ℕ) (hm : 6 ≤ m) (hu : m ≤ 20) : tight m := by
  unfold tight
  interval_cases m <;> decide +kernel

theorem tight_all (m : ℕ) (hm : 6 ≤ m) (hx : m ≠ 21) : tight m := by
  by_cases hu : m ≤ 20
  · exact tight_small m hm hu
  have hm' : (22:ℚ) ≤ m := by exact_mod_cast (show 22 ≤ m by omega)
  have h1 : 36 * (returnOne m:ℚ) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3) := by
    exact_mod_cast radius_envelope m hm
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 36*((returnOne m:ℚ)-1))
    (show 36*((returnOne m:ℚ)-1) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3)-36 by linarith) 2
  have h3 := polynomial ((m:ℚ)-22) (by linarith)
  dsimp only at h3
  rw [sub_add_cancel] at h3
  have hq : (Strip.Q m:ℚ) = 2*(m:ℚ)^2+4*m := by
    simp [Strip.Q,onePeriod]
    ring
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  unfold tight
  dsimp only
  rw [hq,he,show ((3*m+1:ℕ):ℚ) = 3*(m:ℚ)+1 by push_cast; rfl]
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (2*(m:ℚ)^2+4*m)*(den0 (3*(m:ℚ)+1) (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  linarith only [h3,h4]

theorem growth (s : ℕ) (hs : 22 ≤ s) : 4*s^14 ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 14
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h4 : (s+1)^14 ≤ 4*s^14 := by omega
    rw [Nat.factorial_succ]
    calc
      _ ≤ 4*(4*s^14) := by omega
      _ ≤ (s+1)*s.factorial := Nat.mul_le_mul (by omega) ih

end Lift
#print axioms Lift.tight_all

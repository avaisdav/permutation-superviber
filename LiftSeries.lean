import LiftGeneral
/-!
Two terms of the asymptotically sharp uniform comparison.
The finite shifts are chosen so every remaining coefficient is positive.
-/
namespace Lift
open SuperpermutationBounds.ChainReturns _root_.ChainReturns
set_option maxHeartbeats 3200000

def C : ℚ := 8 * 3^14 / 77^2
def H : ℚ := 170*C/77
def curve (s k : ℚ) : ℚ := s^2*C - s*H + k

theorem constants : 6453 < C ∧ C < 6454 ∧ 14248 < H ∧ H < 14249 := by
  norm_num [H,C]

theorem curve_pos {s : ℚ} (hs : 67 ≤ s) : 0 < curve s 290001 := by
  unfold curve
  obtain ⟨hc,_,_,hh⟩ := constants
  have h1 := mul_lt_mul_of_pos_left hc (show 0 < s^2 by nlinarith)
  have h2 := mul_lt_mul_of_pos_left hh (show 0 < s by linarith)
  nlinarith

theorem low_poly (x : ℚ) (hx : 0 ≤ x) :
    let m := x+22
    let s := 3*m+1
    curve s 290001 * ((2*m^2+4*m)*((7*m+3)*(11*m+3)-36)^2 *
      (den0 s (2*m^2+2*m-2))^2) ≤ 4*36^2*s^16 := by
  intro m s
  apply sub_nonneg.mp
  unfold curve H C den0 s m
  ring_nf
  positivity

theorem high_poly (x : ℚ) (hx : 0 ≤ x) :
    let m := x+22
    let s := 3*m+1
    4*36^2*s^16 ≤ curve s 499999 * ((2*m^2+4*m)*((7*m+3)*(11*m+3)-72)^2 *
      (den0 s (2*m^2+2*m-3))^2) := by
  intro m s
  apply sub_nonneg.mp
  unfold curve H C den0 s m
  ring_nf
  positivity

/-- The large-radius residue is attained, since these two factors are coprime. -/
theorem radius_exact (k : ℕ) :
    36 * returnOne (12*k+9) = (7*(12*k+9)+3)*(11*(12*k+9)+3) := by
  let a := 14*k+11
  let b := 22*k+17
  have h : a.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.dvd_one]
    have ha := (Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_left a (77*k+54))
    have hb := (Nat.gcd_dvd_right a b).trans (Nat.dvd_mul_left b (49*k+35))
    have he : (49*k+35)*b = (77*k+54)*a+1 := by unfold a b; ring
    rw [he] at hb
    exact (Nat.dvd_add_iff_right ha).mpr hb
  unfold returnOne
  rw [show (12*k+9)%6 = 3 by omega]
  change 36*Nat.lcm ((7*(12*k+9)+3)/6) ((11*(12*k+9)+3)/6) = _
  rw [show (7*(12*k+9)+3)/6 = a by unfold a; omega,
      show (11*(12*k+9)+3)/6 = b by unfold b; omega,h.lcm_eq_mul]
  unfold a b
  ring

theorem lower_den (m : ℕ) (hm : 22 ≤ m) :
    let s : ℚ := (3*m+1:ℕ)
    curve s 290001 * roof m ≤ 4*s^16 := by
  intro s
  have hm' : (22:ℚ) ≤ m := by exact_mod_cast hm
  have hs : 67 ≤ s := by unfold s; exact_mod_cast (show 67 ≤ 3*m+1 by omega)
  have h1 : 36 * (returnOne m:ℚ) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3) := by
    exact_mod_cast radius_envelope m (by omega)
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 36*((returnOne m:ℚ)-1))
    (show 36*((returnOne m:ℚ)-1) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3)-36 by linarith) 2
  have h3 := low_poly ((m:ℚ)-22) (by linarith)
  dsimp only at h3
  have hs' : 3*(m:ℚ)+1 = s := by unfold s; push_cast; rfl
  rw [sub_add_cancel,hs'] at h3
  have hq : (Strip.Q m:ℚ) = 2*(m:ℚ)^2+4*m := by
    simp [Strip.Q,onePeriod]
    ring
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  change curve s 290001 * ((Strip.Q m:ℚ) * ((returnOne m:ℚ)-1)^2 *
    (den0 s (2*oneMean m))^2) ≤ 4*s^16
  rw [hq,he]
  have hp := curve_pos hs
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ curve s 290001*(2*(m:ℚ)^2+4*m)*(den0 s (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  linarith only [h3,h4]

theorem upper_den (m : ℕ) (hm : 22 ≤ m)
    (hr : 36 * returnOne m = (7*m+3)*(11*m+3)) :
    let s : ℚ := (3*m+1:ℕ)
    4*s^16 ≤ curve s 499999 * base m := by
  intro s
  have hm' : (22:ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 36 * (returnOne m:ℚ) = (7*(m:ℚ)+3)*(11*(m:ℚ)+3) := by exact_mod_cast hr
  have h3 := high_poly ((m:ℚ)-22) (by linarith)
  dsimp only at h3
  have hs' : 3*(m:ℚ)+1 = s := by unfold s; push_cast; rfl
  rw [sub_add_cancel,hs',← h1] at h3
  have hq : (Strip.Q m:ℚ) = 2*(m:ℚ)^2+4*m := by
    simp [Strip.Q,onePeriod]
    ring
  have he : 2*oneMean m-1 = 2*(m:ℚ)^2+2*m-3 := by unfold oneMean; ring
  change 4*s^16 ≤ curve s 499999 * ((Strip.Q m:ℚ) * ((returnOne m:ℚ)-2)^2 *
    (den0 s (2*oneMean m-1))^2)
  rw [hq,he]
  linarith only [h3]

theorem growth16 (s : ℕ) (hs : 30 ≤ s) : 2*s^16 ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 16
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h4 : (s+1)^16 ≤ 5*s^16 := by omega
    rw [Nat.factorial_succ]
    calc
      _ ≤ 5*(2*s^16) := by omega
      _ ≤ (s+1)*s.factorial := Nat.mul_le_mul (by omega) ih

end Lift
#print axioms Lift.radius_exact
#print axioms Lift.lower_den
#print axioms Lift.upper_den

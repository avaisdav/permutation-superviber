import LiftOrder

/-! A fourth-degree progression and a uniform bound for the peak branch. -/
namespace Lift
set_option maxHeartbeats 1800000

private theorem bez {a b : ℕ} (u v : ℕ) (h : u*a = v*b+1) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one,← Nat.dvd_one]
  have ha := (Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_left a u)
  have hb := (Nat.gcd_dvd_right a b).trans (Nat.dvd_mul_left b v)
  rw [h] at ha
  exact (Nat.dvd_add_iff_right hb).mpr ha

theorem row31 : entries 31 = [(8,7),(9,8),(17,15),(26,23)] := by decide +kernel

/-- On an infinite progression the quartic upper estimate has the correct degree. -/
theorem fourth (k : ℕ) :
    Peak.periodA (59+56*k) (by omega) =
      (15+14*k)*(17+16*k)*(32+30*k)*(49+46*k) := by
  have h : Peak.periodA (59+56*k) (by omega) = combine (2*k+1) (entries 31) := by
    refine Eq.trans ?_ (order_formula 31 (2*k+1) (by decide) (by decide))
    congr 1
    omega
  let a := 8+7*(2*k+1)
  let b := 9+8*(2*k+1)
  let c := 17+15*(2*k+1)
  let d := 26+23*(2*k+1)
  have hab : a.Coprime b := bez 8 7 (by unfold a b; omega)
  have hac : a.Coprime c := bez 15 7 (by unfold a c; omega)
  have had : a.Coprime d := (bez (49*(k+1)) (160+161*k) (a:=d) (b:=a)
    (by unfold a d; ring)).symm
  have hbc : b.Coprime c := (bez 8 15 (a:=c) (b:=b) (by unfold b c; omega)).symm
  have hbd : b.Coprime d := (bez 8 23 (a:=d) (b:=b) (by unfold b d; omega)).symm
  have hcd : c.Coprime d := bez 23 15 (by unfold c d; omega)
  rw [h,row31]
  change Nat.lcm a (Nat.lcm b (Nat.lcm c (Nat.lcm d 1))) = _
  rw [Nat.lcm_one_right,hcd.lcm_eq_mul,(hbc.mul_right hbd).lcm_eq_mul,
    (hab.mul_right (hac.mul_right had)).lcm_eq_mul]
  unfold a b c d
  ring

theorem peak_factor (m : ℕ) (hm : 4 ≤ m) :
    6316 * Peak.periodA m hm ≤ 6 * (3*m+2)^6 := by
  by_cases h : 11 ≤ m
  · have h1 : 6316 ≤ 6*(3*m+2)^2 := by nlinarith
    calc
      _ ≤ 6*(3*m+2)^2*(3*m+2)^4 := Nat.mul_le_mul h1 (quartic m hm)
      _ = _ := by ring
  rw [period_eq]
  interval_cases m <;> decide +kernel

end Lift
#print axioms Lift.fourth
#print axioms Lift.peak_factor

import LiftTail
/-!
A second radius estimate separates the other strips from the candidate
progression. Constants allow comparison across a full block of 36 sizes.
-/
namespace Lift
open SuperpermutationBounds.ChainReturns _root_.ChainReturns
set_option maxHeartbeats 4800000

private theorem even_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (he : a%2=0) (he' : b%2=0) : 2*Nat.lcm a b ≤ a*b := by
  have hd : Nat.lcm a b ∣ a*(b/2) := by
    apply Nat.lcm_dvd (Nat.dvd_mul_right a _)
    exact ⟨a/2, by
      calc
        _ = (2*(a/2))*(b/2) := by rw [show 2*(a/2)=a by omega]
        _ = (2*(b/2))*(a/2) := by ring
        _ = b*(a/2) := by rw [show 2*(b/2)=b by omega]⟩
  have hi := Nat.le_of_dvd (Nat.mul_pos ha (show 0 < b/2 by omega)) hd
  calc
    _ ≤ 2*(a*(b/2)) := Nat.mul_le_mul_left _ hi
    _ = a*(2*(b/2)) := by ring
    _ = _ := by rw [show 2*(b/2)=b by omega]

theorem radius_away (m : ℕ) (hm : 22 ≤ m) (hx : m%12 ≠ 9) :
    36 * returnOne m ≤ (7*m+1)*(11*m+5) := by
  have hl (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 6*a ≤ 7*m+1)
      (hy : 6*b ≤ 11*m+5) :
      36*Nat.lcm a b ≤ (7*m+1)*(11*m+5) := by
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
  · have hu := even_lcm ((7*m+3)/6) ((11*m+3)/6) (by omega) (by omega)
      (by omega) (by omega)
    have hi := Nat.mul_le_mul (show 6*((7*m+3)/6) ≤ 7*m+3 by omega)
      (show 6*((11*m+3)/6) ≤ 11*m+3 by omega)
    nlinarith
  · apply hl <;> omega
  · apply hl <;> omega

def top (s : ℚ) : ℚ := curve s 500000/s^2

theorem top_range {s : ℚ} (hs : 67 ≤ s) : 0 < top s ∧ top s < C := by
  unfold top
  have hp := curve_pos hs
  unfold curve at hp ⊢
  constructor
  · exact div_pos (by linarith) (by nlinarith)
  apply (div_lt_iff₀ (by nlinarith : 0 < s^2)).mpr
  have h := mul_lt_mul_of_pos_left constants.2.2.1 (show 0 < s by linarith)
  linarith

theorem away_poly (x : ℚ) (hx : 0 ≤ x) :
    let m := x+22
    let s := 3*m+1
    let t := s+36
    (curve t 500000 * s^2 + 2*t^2) * ((2*m^2+4*m)*((7*m+1)*(11*m+5)-36)^2 *
      (den0 s (2*m^2+2*m-2))^2) ≤ 4*36^2*s^16*t^2 := by
  intro m s t
  apply sub_nonneg.mp
  unfold curve H C t den0 s m
  ring_nf
  positivity

theorem away_den (m : ℕ) (hm : 22 ≤ m) (hx : m%12 ≠ 9) :
    let s : ℚ := (3*m+1:ℕ)
    (top (s+36)*s^2+2) * roof m ≤ 4*s^16 := by
  intro s
  have hm' : (22:ℚ) ≤ m := by exact_mod_cast hm
  have hs : 67 ≤ s := by unfold s; exact_mod_cast (show 67 ≤ 3*m+1 by omega)
  have h1 : 36 * (returnOne m:ℚ) ≤ (7*(m:ℚ)+1)*(11*(m:ℚ)+5) := by
    exact_mod_cast radius_away m hm hx
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 36*((returnOne m:ℚ)-1))
    (show 36*((returnOne m:ℚ)-1) ≤ (7*(m:ℚ)+1)*(11*(m:ℚ)+5)-36 by linarith) 2
  have h3 := away_poly ((m:ℚ)-22) (by linarith)
  dsimp only at h3
  have hs' : 3*(m:ℚ)+1 = s := by unfold s; push_cast; rfl
  rw [sub_add_cancel,hs'] at h3
  have hq : (Strip.Q m:ℚ) = 2*(m:ℚ)^2+4*m := by
    simp [Strip.Q,onePeriod]
    ring
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  change (top (s+36)*s^2+2) * ((Strip.Q m:ℚ) * ((returnOne m:ℚ)-1)^2 *
    (den0 s (2*oneMean m))^2) ≤ 4*s^16
  rw [hq,he]
  have ht : 0 < s+36 := by linarith
  have hp := (top_range (s:=s+36) (by linarith)).1
  have hd : curve (s+36) 500000 = top (s+36)*(s+36)^2 := by
    unfold top; rw [div_mul_cancel₀ _ (by positivity)]
  rw [hd] at h3
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (top (s+36)*s^2+2)*(s+36)^2*(2*(m:ℚ)^2+4*m)*
      (den0 s (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (s+36)^2 by positivity)
  linarith only [h3,h4]

theorem strip_away (m : ℕ) (hm : 22 ≤ m) (hx : m%12 ≠ 9) :
    top (((3*m+1:ℕ):ℚ)+36) < ratio (3*m+2) := by
  let s := 3*m+1
  have hs : 67 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,hh,hl,_⟩ := sandwich m (by omega)
  have hbig : (top (s+36)*(s:ℚ)^2+2) * roof m ≤ 4*(s:ℚ)^16 := away_den m hm hx
  have hgap : (top (s+36)*(s:ℚ)^2+2)*((s.factorial:ℚ)/(s:ℚ)^16) ≤
      4*(s.factorial:ℚ)/roof m := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (hp.trans_le hh)).2
    have hz := mul_le_mul_of_nonneg_right hbig hf.le
    linarith only [hz]
  have hgt : 2 ≤ (s.factorial:ℚ)/(s:ℚ)^16 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth16 s (by omega)
  unfold ratio
  rw [strip_gap m (by omega)]
  apply (lt_div_iff₀ (scale_pos _ (by omega))).mpr
  change top (s+36) * scale s < _
  have he : scale s = (s:ℚ)^2*((s.factorial:ℚ)/(s:ℚ)^16) := by
    unfold scale
    field_simp
  rw [he]
  change 4*(s.factorial:ℚ)/roof m - 2 ≤ delta m at hl
  linarith only [hgap,hgt,hl]

end Lift
#print axioms Lift.strip_away

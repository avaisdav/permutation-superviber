import CrossGeneral

/-! The strip improvement more than doubles for every m ≥ 5. -/
namespace Cross
open _root_.ChainReturns SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
open Lift (den0)
set_option maxHeartbeats 3200000

private theorem poly (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m := x+7
    let r := y+9
    let s := 3*m+1
    let v := 2*(m^2+m-1)
    4*((m+6)*(r-1)^2*(den0 s v)^2) ≤ (m*(2*m+1)+3*m)*(r-2)^2*(den0 s (v-1))^2 := by
  intro m r s v
  apply sub_nonneg.mp
  unfold den0 v s r m
  ring_nf
  positivity

theorem compare_base (m : ℕ) (hm : 7 ≤ m) : 4*roof m ≤ Lift.base m := by
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h : (7:ℚ) ≤ m := by exact_mod_cast hm
  have hh := poly ((m:ℚ)-7) ((returnOne m:ℚ)-9) (by linarith) (by linarith)
  dsimp only at hh
  rw [sub_add_cancel,sub_add_cancel] at hh
  unfold roof Lift.base Q Strip.Q oneMean onePeriod
  push_cast
  exact hh

private theorem large (m : ℕ) (hm : 7 ≤ m) (hx9 : m ≠ 9) :
    2*Lift.delta m < delta m := by
  let s := 3*m+1
  have hs : 22 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,hh,hl,_⟩ := sandwich m hm
  have hbig : 6011*roof m ≤ 8*(s:ℚ)^13 := by
    unfold roof
    rw [← mul_assoc,← mul_assoc]
    exact tight_all m (by omega) hx9
  have hgap : (6011/2)*(s.factorial:ℚ)/(s:ℚ)^13 ≤ 4*(s.factorial:ℚ)/roof m := by
    apply (div_le_div_iff₀ (by positivity) (hp.trans_le hh)).2
    have hz := mul_le_mul_of_nonneg_right hbig hf.le
    linarith only [hz]
  have hgt : 4 ≤ (s.factorial:ℚ)/(s:ℚ)^13 := by
    apply (le_div_iff₀ (by positivity)).2
    have hg : 4*s^13 ≤ s.factorial :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<s) (by decide : 13 ≤ 14))).trans
        (Lift.growth s hs)
    exact_mod_cast hg
  rw [mul_div_assoc (6011/2:ℚ)] at hgap
  have hu := (Lift.sandwich m hm).2.2.2
  have hh' : 0 < roof m := hp.trans_le hh
  have hb := compare_base m hm
  have hq := div_le_div_of_nonneg_left (show 0 ≤ 4*(s.factorial:ℚ) by positivity)
    (show 0 < 4*roof m by positivity) hb
  rw [show 4*(s.factorial:ℚ)/(4*roof m) = 4*(s.factorial:ℚ)/roof m/4 by ring] at hq
  change Lift.delta m ≤ 4*(s.factorial:ℚ)/Lift.base m + 2 at hu
  linarith only [hgap,hgt,hl,hu,hq]

theorem more_than_double (m : ℕ) (hm5 : 5 ≤ m) :
    2*Lift.delta m < delta m := by
  by_cases hm : 7 ≤ m
  · by_cases hx9 : m = 9
    · subst m
      unfold Lift.delta delta
      rw [previous29,prior29,at29]
      norm_num
    exact large m hm hx9
  interval_cases m
  · unfold Lift.delta delta
    rw [Strip.previous17,Strip.at17,at17]
    norm_num
  · unfold Lift.delta delta
    rw [Strip.previous20,Strip.at20,at20]
    norm_num
end Cross
#print axioms Cross.more_than_double

import LiftMin

/-!
Exact onset of the largest eventual integer coefficient. No factorial
on the order of 21000 is evaluated. The numerical test is on roof alone.
-/
namespace Lift
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 1600000

theorem certify (m : ℕ) (hm : 22 ≤ m) (c : ℚ)
    (h : let s : ℚ := (3*m+1:ℕ)
         (c*s^2+1)*roof m ≤ 4*s^16) :
    c ≤ ratio (3*m+2) := by
  let s := 3*m+1
  have hs : 67 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,hh,hl,_⟩ := sandwich m (by omega)
  change (c*(s:ℚ)^2+1)*roof m ≤ 4*(s:ℚ)^16 at h
  have hgap : (c*(s:ℚ)^2+1)*((s.factorial:ℚ)/(s:ℚ)^16) ≤ 4*(s.factorial:ℚ)/roof m := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (hp.trans_le hh)).2
    have hz := mul_le_mul_of_nonneg_right h hf.le
    linarith only [hz]
  have hgt : 2 ≤ (s.factorial:ℚ)/(s:ℚ)^16 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth16 s (by omega)
  unfold ratio
  rw [strip_gap m (by omega)]
  apply (le_div_iff₀ (scale_pos _ (by omega))).mpr
  change c * scale s ≤ _
  have he : scale s = (s:ℚ)^2*((s.factorial:ℚ)/(s:ℚ)^16) := by
    unfold scale
    field_simp
  rw [he]
  change 4*(s.factorial:ℚ)/roof m - 2 ≤ delta m at hl
  linarith only [hgap,hgt,hl]

theorem before : ratio 21521 < 6453 := by
  apply lt_of_le_of_lt ((estimate 21521 (by decide)).2 (by decide))
  norm_num [curve,H,C]

theorem after : 6453 ≤ ratio 21557 := by
  apply certify 7185 (by decide)
  have hR := radius_exact 598
  have hr : returnOne 7185 = (7*7185+3)*(11*7185+3)/36 := by
    change 36 * returnOne 7185 = (7*7185+3)*(11*7185+3) at hR
    omega
  norm_num [roof,hr,Strip.Q,onePeriod,oneMean,den0]

/-- A uniform coefficient 6453 works precisely for tails starting after 21521. -/
theorem cutoff (N : ℕ) (hN : 15 ≤ N) :
    (∀ n : ℕ, N ≤ n → (GeneralThree.secondBound n:ℚ)+6453*scale (n-1) ≤
      (Superviber.lower n:ℚ)) ↔ 21522 ≤ N := by
  constructor
  · intro h
    by_contra! he
    have h1 := h 21521 (by omega)
    have h2 : 6453 ≤ ratio 21521 :=
      (le_div_iff₀ (scale_pos 21521 (by decide))).mpr (le_sub_iff_add_le'.mpr h1)
    exact before.not_ge h2
  · intro h n hn
    have hx : 6453 ≤ ratio (minimizer 21522) := by
      rw [show minimizer 21522 = 21557 by decide]
      exact after
    exact (tail_best 21522 (by decide) 6453).mpr hx n (by omega)

theorem large_word (n : ℕ) (hn : 21522 ≤ n) (w : Almanac.Word n)
    (hw : Almanac.IsSuperpermutation n w) :
    GeneralThree.secondBound n + ⌈6453*scale (n-1)⌉₊ ≤ w.length := by
  have h := (cutoff 21522 (by decide)).mpr (by decide) n hn
  have h' := h.trans (Nat.cast_le.mpr (Superviber.all_words n w hw))
  have hn' : GeneralThree.secondBound n ≤ w.length :=
    (Superviber.strict n (by omega)).le.trans (Superviber.all_words n w hw)
  have hh : ⌈6453*scale (n-1)⌉₊ ≤ w.length-GeneralThree.secondBound n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn']
    linarith only [h']
  omega

end Lift
#print axioms Lift.cutoff
#print axioms Lift.large_word

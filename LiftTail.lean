import LiftSeries
/-! A quantitative asymptotic lower envelope with a matching infinite progression. -/
namespace Lift
open Superviber SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
set_option maxHeartbeats 2300000

noncomputable def gap (n : ℕ) : ℚ := (Superviber.lower n:ℚ) - (GeneralThree.secondBound n:ℚ)
noncomputable def ratio (n : ℕ) : ℚ := gap n / scale (n-1)

def weight (s : ℕ) (k : ℚ) : ℚ := curve s k * ((s.factorial:ℚ)/(s:ℚ)^16)

theorem factor (s : ℕ) (hs : 0 < s) (k : ℚ) :
    weight s k = (curve s k/(s:ℚ)^2)*scale s := by
  have h : (0:ℚ) < s := by exact_mod_cast hs
  unfold scale weight
  field_simp

theorem weight_small (s : ℕ) (hs : 67 ≤ s) :
    weight s 290000 ≤ 6454*(s.factorial:ℚ)/(s:ℚ)^14 := by
  rw [factor s (by omega), mul_div_assoc 6454]
  have h : (67:ℚ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℚ) < s := by linarith
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ scale s by unfold scale; positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  unfold curve
  obtain ⟨_,hc,hh,_⟩ := constants
  have h1 := mul_le_mul_of_nonneg_left hc.le (sq_nonneg (s:ℚ))
  have h2 := mul_le_mul_of_nonneg_left hh.le hp.le
  linarith only [h1,h2,h]

theorem peak_big (m : ℕ) (hm : 4 ≤ m) (hs0 : 65 ≤ 3*m+2) :
    (GeneralThree.secondBound (3*m+2+1):ℚ)+6454*scale (3*m+2) ≤
      (Superviber.lower (3*m+2+1):ℚ) := by
  refine le_trans (add_le_add_right ?_ _) (peak_gain m hm)
  let s := 3*m+2
  have hr : (0:ℚ) < Peak.periodA m hm := by exact_mod_cast orderOf_pos (Peak.step m hm)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hl : 6454*(Peak.periodA m hm:ℚ) ≤ 6*(s:ℚ)^6 := by
    unfold s
    have h1 : 6454 ≤ 6*(3*m+2)^2 := by nlinarith
    have h2 := Nat.mul_le_mul h1 (quartic m hm)
    rw [mul_assoc,← pow_add] at h2
    exact_mod_cast h2
  unfold scale
  rw [← mul_div_assoc]
  change 6454*(s.factorial:ℚ)/(s:ℚ)^14 ≤ 6*(s.factorial:ℚ)/((Peak.periodA m hm:ℚ)*(s:ℚ)^8)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^8 by positivity)
  linarith only [hz]

theorem flank_big (m : ℕ) (hm : 6 ≤ m) (hs0 : 65 ≤ 3*m) :
    (GeneralThree.secondBound (3*m+1):ℚ)+6454*scale (3*m) ≤
      (Superviber.lower (3*m+1):ℚ) := by
  apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
  refine le_trans (add_le_add_right ?_ _) (Flank.versus65 m hm)
  let s := 3*m
  let R := GeneralAlt.publicReturn m
  have hr : (0:ℚ) < R := by exact_mod_cast (show 0 < R by have := Flank.order_ge m hm; unfold R; omega)
  have hu : 4*(R:ℚ) ≤ (s:ℚ)^2 := by
    exact_mod_cast SuperpermutationBounds.ChainReturns.returnZero_quadratic (show 2 ≤ 3*m by omega)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hk : (6454:ℚ) ≤ (s:ℚ)^4 := by
    have h : (18:ℚ) ≤ s := by exact_mod_cast (show 18 ≤ s by unfold s; omega)
    exact le_trans (show (6454:ℚ) ≤ 18^4 by norm_num) (by gcongr)
  have hr' := pow_le_pow_left₀ hr.le (show (R:ℚ) ≤ (s:ℚ)^2 by linarith) 2
  have hx := mul_le_mul hk hr' (by positivity) (by positivity)
  unfold scale
  rw [← mul_div_assoc]
  change 6454*(s.factorial:ℚ)/(s:ℚ)^14 ≤ (s.factorial:ℚ)/((R:ℚ)^2*(s:ℚ)^6)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^6 by positivity)
  linarith only [hz]


theorem strip_gap (m : ℕ) (hm : 7 ≤ m) : gap (3*m+2) = delta m := by
  have ho : GeneralThree.secondBound (3*m+2) = mixedBound m := by
    simp only [GeneralThree.secondBound,show (3*m+2)%3=2 by omega,ite_true,
      show (3*m+2)/3=m by omega]
  have he : extra (3*m+2) = Strip.lower m := by
    unfold extra
    split
    · omega
    split
    · rw [show (3*m+2)/3=m by omega]
    · omega
  have ha : Flank.allSizes (3*m+2) = mixedBound m := by
    unfold Flank.allSizes
    split
    · omega
    rw [ite_eq_left (by omega)]
    exact ho
  have hs : mixedBound m ≤ Strip.lower m := by
    have h := Strip.improvement m (by omega)
    dsimp only at h
    have h' := le_trans (le_add_of_nonneg_right (by positivity)) h
    exact_mod_cast h'
  unfold gap Superviber.lower delta
  rw [ha,he,ho,max_eq_right hs]

theorem strip_tail (m : ℕ) (hm : 22 ≤ m) :
    weight (3*m+1) 290000 ≤ gap (3*m+2) := by
  let s := 3*m+1
  have hs : 67 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,hh,hl,_⟩ := sandwich m (by omega)
  have hbig : curve s 290001 * roof m ≤ 4*(s:ℚ)^16 := lower_den m hm
  have hgap : weight s 290001 ≤ 4*(s.factorial:ℚ)/roof m := by
    unfold weight
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (hp.trans_le hh)).2
    have hz := mul_le_mul_of_nonneg_right hbig hf.le
    linarith only [hz]
  have hgt : 2 ≤ (s.factorial:ℚ)/(s:ℚ)^16 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth16 s (by omega)
  rw [strip_gap m (by omega)]
  change weight s 290000 ≤ _
  change 4*(s.factorial:ℚ)/roof m - 2 ≤ delta m at hl
  unfold weight curve at hgap ⊢
  linarith only [hgap,hgt,hl]

theorem strip_upper (m : ℕ) (hm : 22 ≤ m)
    (hr : 36 * returnOne m = (7*m+3)*(11*m+3)) :
    gap (3*m+2) ≤ weight (3*m+1) 500000 := by
  let s := 3*m+1
  have hs : 67 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,_,_,hu⟩ := sandwich m (by omega)
  have hbig : 4*(s:ℚ)^16 ≤ curve s 499999 * base m := upper_den m hm hr
  have hgap : 4*(s.factorial:ℚ)/base m ≤ weight s 499999 := by
    unfold weight
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hp (by positivity)).2
    have hz := mul_le_mul_of_nonneg_right hbig hf.le
    linarith only [hz]
  have hgt : 2 ≤ (s.factorial:ℚ)/(s:ℚ)^16 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth16 s (by omega)
  rw [strip_gap m (by omega)]
  change _ ≤ weight s 500000
  change delta m ≤ 4*(s.factorial:ℚ)/base m + 2 at hu
  unfold weight curve at hgap ⊢
  linarith only [hgap,hgt,hu]

theorem tail (n : ℕ) (hn : 68 ≤ n) : weight (n-1) 290000 ≤ gap n := by
  by_cases ha : n%3 = 0
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1 := ⟨n/3-1,by omega,by omega⟩
    have h := weight_small (3*m+2) (by omega)
    rw [mul_div_assoc] at h
    exact h.trans (le_sub_iff_add_le'.mpr (peak_big m hm (by omega)))
  by_cases hb : n%3 = 2
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 22 ≤ m ∧ n=3*m+2 := ⟨n/3,by omega,by omega⟩
    exact strip_tail m hm
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 6 ≤ m ∧ n=3*m+1 := ⟨n/3,by omega,by omega⟩
  have h := weight_small (3*m) (by omega)
  rw [mul_div_assoc] at h
  exact h.trans (le_sub_iff_add_le'.mpr (flank_big m hm (by omega)))

theorem upper_progression (n : ℕ) (hn : 68 ≤ n) (hc : n%36=29) :
    gap n ≤ weight (n-1) 500000 := by
  obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, 22 ≤ 12*k+9 ∧ n = 3*(12*k+9)+2 :=
    ⟨n/36,by omega,by omega⟩
  exact strip_upper _ hk (radius_exact k)

theorem estimate (n : ℕ) (hn : 68 ≤ n) :
    let s : ℚ := (n-1:ℕ)
    curve s 290000 / s^2 ≤ ratio n ∧ (n%36=29 → ratio n ≤ curve s 500000 / s^2) := by
  intro s
  constructor
  · apply (le_div_iff₀ (scale_pos n (by omega))).mpr
    rw [← factor (n-1) (by omega)]
    exact tail n hn
  · intro hc
    apply (div_le_iff₀ (scale_pos n (by omega))).mpr
    rw [← factor (n-1) (by omega)]
    exact upper_progression n hn hc

end Lift
#print axioms Lift.estimate

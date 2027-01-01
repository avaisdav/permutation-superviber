import GapCompare
import GapPeak

/-! The largest uniform coefficient for the bound in Note VII.
Sharpness here is a statement about this particular lower-bound function. -/
namespace Cross.Gap
open Superviber
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

def kappa : ℚ := 176148027358612 * 28^13 / (28).factorial

theorem bracket : 3756 < kappa ∧ kappa < 3757 := by
  norm_num [kappa,Nat.factorial]

noncomputable def lowerAll (n : ℕ) : ℕ :=
  max (Cross.lowerAll n) (if 17 ≤ n ∧ n%3=2 then lower (n/3) else 0)

theorem all_words (n : ℕ) (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    lowerAll n ≤ w.length := by
  apply max_le (Cross.all_words n w hw)
  split
  next h =>
    obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 5 ≤ m ∧ n=3*m+2 := ⟨n/3,by omega,by omega⟩
    rw [show (3*m+2)/3=m by omega]
    exact word_lower m hm w hw
  next => omega

theorem equal29 :
    (GeneralThree.secondBound 29:ℚ) + kappa * scale 28 = (lowerAll 29:ℚ) := by
  have he : lowerAll 29 = max (max (max (MixedStrips.TwoSided.mixedBound 9)
    (Strip.lower 9)) (Cross.lower 9)) (lower 9) := rfl
  have ho : GeneralThree.secondBound 29 = MixedStrips.TwoSided.mixedBound 9 := rfl
  rw [he,ho,previous29,prior29,Cross.at29,at29]
  norm_num [scale,kappa,Nat.factorial]

def floor3757 (s : ℕ) : ℚ := 3757*(s.factorial:ℚ)/(s:ℚ)^13

theorem peak_bound (m : ℕ) (hm : 4 ≤ m) :
    (GeneralThree.secondBound (3*m+2+1):ℚ)+floor3757 (3*m+2) ≤
      (Superviber.lower (3*m+2+1):ℚ) := by
  refine le_trans (add_le_add_right ?_ _) (peak_gain m hm)
  let s := 3*m+2
  have hr : (0:ℚ) < Peak.periodA m hm := by exact_mod_cast orderOf_pos (Peak.step m hm)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hl : 3757*(Peak.periodA m hm:ℚ) ≤ 6*(s:ℚ)^5 := by
    unfold s
    exact_mod_cast factor m hm
  change 3757*(s.factorial:ℚ)/(s:ℚ)^13 ≤ 6*(s.factorial:ℚ)/((Peak.periodA m hm:ℚ)*(s:ℚ)^8)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^8 by positivity)
  linarith only [hz]

theorem strip_bound (m : ℕ) (hm : 5 ≤ m) (hx : 3*m+2 ≠ 29) :
    (GeneralThree.secondBound (3*m+2):ℚ)+floor3757 (3*m+1) ≤
      (lowerAll (3*m+2):ℚ) := by
  have ho : GeneralThree.secondBound (3*m+2) = MixedStrips.TwoSided.mixedBound m := by
    simp only [GeneralThree.secondBound,show (3*m+2)%3=2 by omega,ite_true,
      show (3*m+2)/3=m by omega]
  rw [ho]
  apply le_trans _ (Nat.cast_le.mpr (le_max_right _ _))
  rw [ite_eq_left (by omega),show (3*m+2)/3=m by omega]
  by_cases h : 7 ≤ m
  · exact strip_large m h (by omega)
  interval_cases m
  · rw [Strip.previous17,at17]; norm_num [floor3757,Nat.factorial]
  · rw [Strip.previous20,at20]; norm_num [floor3757,Nat.factorial]

theorem flank_bound (m : ℕ) (hm : 6 ≤ m) :
    (GeneralThree.secondBound (3*m+1):ℚ)+floor3757 (3*m) ≤
      (Superviber.lower (3*m+1):ℚ) := by
  apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
  refine le_trans (add_le_add_right ?_ _) (Flank.versus65 m hm)
  let s := 3*m
  let R := GeneralAlt.publicReturn m
  have hr : (0:ℚ) < R := by exact_mod_cast (show 0 < R by have := Flank.order_ge m hm; unfold R; omega)
  have hu : 4*(R:ℚ) ≤ (s:ℚ)^2 := by
    exact_mod_cast SuperpermutationBounds.ChainReturns.returnZero_quadratic (show 2 ≤ 3*m by omega)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hk : (3757:ℚ) ≤ (s:ℚ)^3 := by
    have h : (18:ℚ) ≤ s := by exact_mod_cast (show 18 ≤ s by unfold s; omega)
    exact le_trans (show (3757:ℚ) ≤ 18^3 by norm_num) (by gcongr)
  have hr' := pow_le_pow_left₀ hr.le (show (R:ℚ) ≤ (s:ℚ)^2 by linarith) 2
  have hx := mul_le_mul hk hr' (by positivity) (by positivity)
  change 3757*(s.factorial:ℚ)/(s:ℚ)^13 ≤ (s.factorial:ℚ)/((R:ℚ)^2*(s:ℚ)^6)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^6 by positivity)
  linarith only [hz]

theorem away (n : ℕ) (hn : 15 ≤ n) (hx : n ≠ 29) :
    (GeneralThree.secondBound n:ℚ)+floor3757 (n-1) ≤ (lowerAll n:ℚ) := by
  by_cases h16 : n = 16
  · subst n
    apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
    apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
    apply le_trans _ (Nat.cast_le.mpr (le_max_right _ _))
    have he : extra 16 = Sixteen.lower := rfl
    rw [he,Sixteen.previous,Sixteen.exact_lower]
    norm_num [floor3757,Nat.factorial]
  rcases (show (∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1) ∨
      (∃ m : ℕ, 5 ≤ m ∧ n=3*m+2) ∨ (∃ m : ℕ, 6 ≤ m ∧ n=3*m+1) by
    by_cases ha : n%3 = 0
    · exact Or.inl ⟨n/3-1,by omega,by omega⟩
    by_cases hb : n%3 = 2
    · exact Or.inr (Or.inl ⟨n/3,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨n/3,by omega,by omega⟩)) with ⟨m,h,rfl⟩|⟨m,h,rfl⟩|⟨m,h,rfl⟩
  · apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
    exact (peak_bound m h).trans (Nat.cast_le.mpr (le_max_left _ _))
  · exact strip_bound m h hx
  · apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
    exact (flank_bound m h).trans (Nat.cast_le.mpr (le_max_left _ _))

theorem scale_pos (n : ℕ) (hn : 15 ≤ n) : 0 < scale (n-1) := by
  have hs : (0:ℚ) < (↑(n-1:ℕ):ℚ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hf : (0:ℚ) < (n-1).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold scale
  positivity

theorem strict_away (n : ℕ) (hn : 15 ≤ n) (hx : n ≠ 29) :
    (GeneralThree.secondBound n:ℚ)+kappa*scale (n-1) < (lowerAll n:ℚ) := by
  apply lt_of_lt_of_le _ (away n hn hx)
  have he : floor3757 (n-1) = 3757*scale (n-1) := mul_div_assoc _ _ _
  rw [he]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith [bracket.2]) (scale_pos n hn)) _

theorem sharp (n : ℕ) (hn : 15 ≤ n) :
    (GeneralThree.secondBound n:ℚ)+kappa*scale (n-1) ≤ (lowerAll n:ℚ) := by
  by_cases h : n=29
  · subst n; exact equal29.le
  exact (strict_away n hn h).le

theorem equality_iff (n : ℕ) (hn : 15 ≤ n) :
    (GeneralThree.secondBound n:ℚ)+kappa*scale (n-1) = (lowerAll n:ℚ) ↔ n=29 := by
  constructor
  · intro h; by_contra hx; exact (strict_away n hn hx).ne h
  · rintro rfl; exact equal29

theorem best (c : ℚ) :
    (∀ n : ℕ, 15 ≤ n → (GeneralThree.secondBound n:ℚ)+c*scale (n-1) ≤
      (lowerAll n:ℚ)) ↔ c ≤ kappa := by
  constructor
  · intro h
    have h29 := h 29 (by decide)
    rw [← equal29] at h29
    exact le_of_mul_le_mul_right (le_of_add_le_add_left h29) (scale_pos 29 (by decide))
  · intro h n hn
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right h (scale_pos n hn).le) _)
      (sharp n hn)

theorem word (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    (GeneralThree.secondBound n:ℚ) + kappa*scale (n-1) ≤ (w.length:ℚ) :=
  (sharp n hn).trans (Nat.cast_le.mpr (all_words n w hw))

theorem integer_word3756 (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    GeneralThree.secondBound n + ⌈3756*scale (n-1)⌉₊ ≤ w.length := by
  have h := (best 3756).mpr bracket.1.le n hn
  have h' := h.trans (Nat.cast_le.mpr (all_words n w hw))
  have hn' : GeneralThree.secondBound n ≤ w.length :=
    (Superviber.strict n hn).le.trans (Superviber.all_words n w hw)
  have hc : ⌈3756*scale (n-1)⌉₊ ≤ w.length-GeneralThree.secondBound n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn']
    linarith only [h']
  omega

end Cross.Gap
#print axioms Cross.Gap.best
#print axioms Cross.Gap.equality_iff
#print axioms Cross.Gap.word
#print axioms Cross.Gap.integer_word3756

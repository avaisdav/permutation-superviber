import SixteenBound
import PeakExamples
import StripExamples
import FlankResult
import WindowBound

/-!
One function for all ordinary superpermutations. It retains both earlier
3m+1 estimates and takes the stronger price in each of the other residues.
The reference function is the exact bundled statement of Almanac bound 65.
-/
namespace Superviber
open SuperpermutationLowerBound.ChainReturns
set_option maxHeartbeats 1400000

noncomputable def extra (n : ℕ) : ℕ :=
  if h : 15 ≤ n ∧ n%3 = 0 then Peak.lower (n/3-1) (by omega)
  else if 17 ≤ n ∧ n%3 = 2 then Strip.lower (n/3)
  else if h : 19 ≤ n ∧ n%3 = 1 ∧ n/3 ≠ 7 then Descent.winLower (n/3) (by omega)
  else if n = 16 then Sixteen.lower else 0

noncomputable def lower (n : ℕ) : ℕ := max (Flank.allSizes n) (extra n)

theorem all_words (n : ℕ) (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    lower n ≤ w.length := by
  refine max_le (Flank.all_words n w hw) ?_
  unfold extra
  split
  next h =>
    obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1 := ⟨n/3-1,by omega,by omega⟩
    simpa only [show (3*m+2+1)/3-1=m by omega] using
      (show Peak.lower ((3*m+2+1)/3-1) (by omega) ≤ w.length by
        convert Peak.word_lower m hm w hw using 2
        all_goals omega)
  next =>
    split
    next h =>
      obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 5 ≤ m ∧ n=3*m+2 := ⟨n/3,by omega,by omega⟩
      rw [show (3*m+2)/3=m by omega]
      exact Strip.word_lower m (by omega) w hw
    next =>
      split
      next h =>
        obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 6 ≤ m ∧ n=3*m+1 := ⟨n/3,by omega,by omega⟩
        convert Descent.window_lower m hm (by omega) w hw using 2
        all_goals omega
      · split
        next h => subst n; exact Sixteen.word w hw
        · exact Nat.zero_le _

theorem peak_gain (m : ℕ) (hm : 4 ≤ m) :
    (GeneralThree.secondBound (3*m+2+1):ℚ) +
    6*((3*m+2).factorial:ℚ)/((Peak.periodA m hm:ℚ)*((3*m+2:ℕ):ℚ)^8) ≤
      (lower (3*m+2+1):ℚ) := by
  have ho : GeneralThree.secondBound (3*m+2+1) =
      bound (3*m+2+1) (DirectedPacking.priceP m) (DirectedPacking.priceT m) := by
    simp [GeneralThree.secondBound, GeneralThree.piecewiseBound,DirectedPacking.branchBound,
      show (3*m+2+1)%3=0 by omega,show (3*m+2+1)/3-1=m by omega]
  have he : extra (3*m+2+1) = Peak.lower m hm := by
    unfold extra
    rw [dite_eq_left (show 15 ≤ 3*m+2+1 ∧ (3*m+2+1)%3=0 by omega)]
    congr 1
    omega
  rw [ho]
  refine (Peak.improvement m hm).trans ?_
  rw [← he]
  exact_mod_cast le_max_right _ _

theorem strip_gain (m : ℕ) (hm : 5 ≤ m) : Strip.lower m ≤ lower (3*m+2) := by
  have he : extra (3*m+2) = Strip.lower m := by
    unfold extra
    split
    · omega
    split
    · rw [show (3*m+2)/3=m by omega]
    · omega
  rw [← he]
  exact le_max_right _ _

theorem power (s : ℕ) (hs : 16 ≤ s) : s^6 ≤ 240*2^(s+1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 6
    rw [mul_pow,mul_pow] at h
    norm_num at h
    rw [pow_succ 2 (s+1)]
    omega

theorem square (s : ℕ) (hs : 4 ≤ s) : s^2 ≤ 2^(s+1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 (s+1)]
    nlinarith

def gain (s : ℕ) : ℚ := (s.factorial:ℚ)/(2^(s+1)*(s:ℚ)^8)

theorem peak (m : ℕ) (hm : 4 ≤ m) :
    (GeneralThree.secondBound (3*m+2+1):ℚ)+gain (3*m+2) ≤ (lower (3*m+2+1):ℚ) := by
  refine le_trans (add_le_add_right ?_ _) (peak_gain m hm)
  have hr : (0:ℚ) < Peak.periodA m hm := by exact_mod_cast orderOf_pos (Peak.step m hm)
  have hl : (Peak.periodA m hm:ℚ) ≤ (2:ℚ)^(3*m+2+1) := by
    exact_mod_cast Peak.order_le (Peak.step m hm)
  unfold gain
  gcongr
  linarith [Nat.cast_nonneg (α:=ℚ) (3*m+2).factorial]

theorem strip (m : ℕ) (hm : 5 ≤ m) :
    (GeneralThree.secondBound (3*m+2):ℚ)+gain (3*m+1) ≤ (lower (3*m+2):ℚ) := by
  have ho : GeneralThree.secondBound (3*m+2) = MixedStrips.TwoSided.mixedBound m := by
    simp only [GeneralThree.secondBound,show (3*m+2)%3=2 by omega,ite_true,
      show (3*m+2)/3=m by omega]
  rw [ho]
  apply le_trans _ (Nat.cast_le.mpr (strip_gain m hm))
  by_cases h : m=5
  · subst m
    rw [Strip.previous17,Strip.at17]
    norm_num [gain,Nat.factorial]
  refine le_trans (add_le_add_right ?_ _) (Strip.improvement m (by omega))
  let s := 3*m+1
  have hs : (0:ℚ) < s := by unfold s; positivity
  have ha : (s:ℚ)^6 ≤ 240*(2:ℚ)^(s+1) := by exact_mod_cast power s (by unfold s; omega)
  change (s.factorial:ℚ)/(2^(s+1)*(s:ℚ)^8) ≤ 240*(s.factorial:ℚ)/(s:ℚ)^14
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hx := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^8 by positivity)
  linarith only [hx]

theorem flank (m : ℕ) (hm : 6 ≤ m) :
    (GeneralThree.secondBound (3*m+1):ℚ)+gain (3*m) ≤ (lower (3*m+1):ℚ) := by
  apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
  refine le_trans (add_le_add_right ?_ _) (Flank.versus65 m hm)
  let s := 3*m
  let R := GeneralAlt.publicReturn m
  have hr : (0:ℚ) < R := by exact_mod_cast (show 0 < R by have := Flank.order_ge m hm; unfold R; omega)
  have hu : 4*(R:ℚ) ≤ (s:ℚ)^2 := by
    exact_mod_cast SuperpermutationBounds.ChainReturns.returnZero_quadratic (show 2 ≤ 3*m by omega)
  have ha : (s:ℚ)^2 ≤ (2:ℚ)^(s+1) := by exact_mod_cast square s (by unfold s; omega)
  have h₀ : (0:ℚ)<s := by unfold s; positivity
  have hr' := mul_self_le_mul_self hr.le (show (R:ℚ) ≤ (s:ℚ)^2 by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hr' (show (0:ℚ) ≤ (s:ℚ)^6 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ha (show (0:ℚ) ≤ (s:ℚ)^8 by positivity)
  change (s.factorial:ℚ)/(2^(s+1)*(s:ℚ)^8) ≤ (s.factorial:ℚ)/((R:ℚ)^2*(s:ℚ)^6)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith only [h₁,h₂]

theorem uniform (n : ℕ) (hn : 15 ≤ n) :
    (GeneralThree.secondBound n:ℚ)+gain (n-1) ≤ (lower n:ℚ) := by
  by_cases h16 : n = 16
  · subst n
    apply le_trans _ (Nat.cast_le.mpr (le_max_right _ _))
    have he : extra 16 = Sixteen.lower := rfl
    rw [he,Sixteen.previous,Sixteen.exact_lower]
    norm_num [gain,Nat.factorial]
  rcases (show (∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1) ∨
      (∃ m : ℕ, 5 ≤ m ∧ n=3*m+2) ∨ (∃ m : ℕ, 6 ≤ m ∧ n=3*m+1) by
    by_cases ha : n%3 = 0
    · exact Or.inl ⟨n/3-1,by omega,by omega⟩
    by_cases hb : n%3 = 2
    · exact Or.inr (Or.inl ⟨n/3,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨n/3,by omega,by omega⟩)) with ⟨m,h,rfl⟩|⟨m,h,rfl⟩|⟨m,h,rfl⟩
  · exact peak m h
  · exact strip m h
  · exact flank m h

theorem strict (n : ℕ) (hn : 15 ≤ n) :
    GeneralThree.secondBound n < lower n := by
  have hs : (0:ℚ) < (↑(n-1:ℕ):ℚ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hf : (0:ℚ) < (n-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hg : 0 < gain (n-1) := by unfold gain; positivity
  have h := lt_of_lt_of_le (lt_add_of_pos_right _ hg) (uniform n hn)
  exact_mod_cast h

theorem word_improvement (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    (GeneralThree.secondBound n:ℚ) + gain (n-1) ≤ (w.length:ℚ) :=
  (uniform n hn).trans (Nat.cast_le.mpr (all_words n w hw))

end Superviber
#print axioms Superviber.all_words
#print axioms Superviber.strict
#print axioms Superviber.word_improvement

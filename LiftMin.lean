import LiftLimit
/-! The exact solution of every normalized tail-minimum problem. -/
namespace Lift
set_option maxHeartbeats 2200000

private theorem increasing_aux (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    top (x+100) ≤ top (x+100+y) := by
  unfold top curve H C
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem separate_aux (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    top (x+100) < curve (x+100+36+y) 290000 / (x+100+36+y)^2 := by
  unfold top curve H C
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  ring_nf
  positivity

theorem top_mono (s t : ℚ) (hs : 100 ≤ s) (ht : s ≤ t) : top s ≤ top t := by
  have h := increasing_aux (s-100) (t-s) (by linarith) (by linarith)
  rwa [sub_add_cancel,add_sub_cancel] at h

theorem separate (s t : ℚ) (hs : 100 ≤ s) (ht : s+36 ≤ t) :
    top s < curve t 290000/t^2 := by
  have h := separate_aux (s-100) (t-(s+36)) (by linarith) (by linarith)
  rwa [sub_add_cancel,add_sub_cancel] at h

theorem off (n : ℕ) (hn : 66 ≤ n) (hc : n%36 ≠ 29) :
    top ((↑(n-1:ℕ):ℚ)+36) < ratio n := by
  have ht : top ((↑(n-1:ℕ):ℚ)+36) < 6454 :=
    lt_trans (top_range (by exact_mod_cast (show 67 ≤ n-1+36 by omega))).2 constants.2.1
  by_cases ha : n%3 = 0
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1 := ⟨n/3-1,by omega,by omega⟩
    apply ht.trans_le
    apply (le_div_iff₀ (scale_pos _ (by omega))).mpr
    exact le_sub_iff_add_le'.mpr (peak_big m hm (by omega))
  by_cases hb : n%3 = 2
  · obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 22 ≤ m ∧ n=3*m+2 := ⟨n/3,by omega,by omega⟩
    exact strip_away m hm (by omega)
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 6 ≤ m ∧ n=3*m+1 := ⟨n/3,by omega,by omega⟩
  apply ht.trans_le
  apply (le_div_iff₀ (scale_pos _ (by omega))).mpr
  exact le_sub_iff_add_le'.mpr (flank_big m hm (by omega))

theorem minimum65 (n : ℕ) (hn : 15 ≤ n) (hne : n ≠ 65) : ratio 65 < ratio n := by
  have he : ratio 65 = kappa := by
    apply (div_eq_iff (scale_pos 65 (by decide)).ne').mpr
    exact sub_eq_iff_eq_add'.mpr equal65.symm
  rw [he]
  exact (lt_div_iff₀ (scale_pos n hn)).mpr (lt_sub_iff_add_lt'.mpr (strict_away n hn hne))

/-- First integer in 65,101,137,... that is at least N. -/
def minimizer (N : ℕ) : ℕ := 65 + 36*((N-30)/36)

theorem feasible (N : ℕ) : N ≤ minimizer N := by unfold minimizer; omega

theorem unique (N n : ℕ) (hN : 15 ≤ N) (hn : N ≤ n) (hne : n ≠ minimizer N) :
    ratio (minimizer N) < ratio n := by
  by_cases h : N ≤ 65
  · have he : minimizer N = 65 := by unfold minimizer; omega
    rw [he]
    exact minimum65 n (by omega) (by omega)
  let p := minimizer N
  have hp : 101 ≤ p := by unfold p minimizer; omega
  have hc : p%36 = 29 := by unfold p minimizer; omega
  have hw : p ≤ n+35 := by unfold p minimizer; omega
  have hs : (100:ℚ) ≤ (↑(p-1:ℕ):ℚ) := by exact_mod_cast (show 100 ≤ p-1 by omega)
  apply lt_of_le_of_lt ((estimate p (by omega)).2 hc)
  by_cases hm : n%36 = 29
  · have hnp : n ≠ p := hne
    have ht : (↑(p-1:ℕ):ℚ)+36 ≤ (↑(n-1:ℕ):ℚ) := by
      exact_mod_cast (show p-1+36 ≤ n-1 by omega)
    exact (separate _ _ hs ht).trans_le (estimate n (by omega)).1
  · have ht : (↑(p-1:ℕ):ℚ) ≤ (↑(n-1:ℕ):ℚ)+36 := by
      exact_mod_cast (show p-1 ≤ n-1+36 by omega)
    exact lt_of_le_of_lt (top_mono _ _ hs ht) (off n (by omega) hm)

/-- Optimal rational constant for each entire infinite tail of sizes. -/
theorem tail_best (N : ℕ) (hN : 15 ≤ N) (c : ℚ) :
    (∀ n : ℕ, N ≤ n → (GeneralThree.secondBound n:ℚ)+c*scale (n-1) ≤
      (Superviber.lower n:ℚ)) ↔ c ≤ ratio (minimizer N) := by
  have convert_le (n : ℕ) (hn : N ≤ n) :
      (GeneralThree.secondBound n:ℚ)+c*scale (n-1) ≤ (Superviber.lower n:ℚ) ↔
        c ≤ ratio n := by
    rw [ratio,le_div_iff₀ (scale_pos n (by omega)),gap,le_sub_iff_add_le']
  constructor
  · intro h
    exact (convert_le _ (feasible N)).mp (h _ (feasible N))
  · intro h n hn
    apply (convert_le n hn).mpr
    by_cases he : n=minimizer N
    · rwa [he]
    exact h.trans (unique N n hN hn he).le

theorem tail_word (N n : ℕ) (hN : 15 ≤ N) (hn : N ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    GeneralThree.secondBound n + ⌈ratio (minimizer N)*scale (n-1)⌉₊ ≤ w.length := by
  have h := (tail_best N hN _).mpr (le_refl _) n hn
  have h' := h.trans (Nat.cast_le.mpr (Superviber.all_words n w hw))
  have hn' : GeneralThree.secondBound n ≤ w.length :=
    (Superviber.strict n (by omega)).le.trans (Superviber.all_words n w hw)
  have hh : ⌈ratio (minimizer N)*scale (n-1)⌉₊ ≤ w.length-GeneralThree.secondBound n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn']
    linarith only [h']
  omega

end Lift
#print axioms Lift.unique
#print axioms Lift.tail_best
#print axioms Lift.tail_word

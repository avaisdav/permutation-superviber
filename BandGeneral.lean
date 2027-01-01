import BandCompare
import BandPeak

/-! Note VIII. The strict rational comparison and its ceiling corollary. -/
namespace Cross.Band
open Superviber
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def floor5161 (s : ℕ) : ℚ := 5161*(s.factorial:ℚ)/(s:ℚ)^13

theorem peak_bound (m : ℕ) (hm : 4 ≤ m) :
    (GeneralThree.secondBound (3*m+2+1):ℚ)+floor5161 (3*m+2) ≤
      (Superviber.lower (3*m+2+1):ℚ) := by
  refine le_trans (add_le_add_right ?_ _) (peak_gain m hm)
  let s := 3*m+2
  have hr : (0:ℚ) < Peak.periodA m hm := by exact_mod_cast orderOf_pos (Peak.step m hm)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hl : 5161*(Peak.periodA m hm:ℚ) ≤ 6*(s:ℚ)^5 := by
    unfold s
    exact_mod_cast factor m hm
  change 5161*(s.factorial:ℚ)/(s:ℚ)^13 ≤ 6*(s.factorial:ℚ)/((Peak.periodA m hm:ℚ)*(s:ℚ)^8)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^8 by positivity)
  linarith only [hz]


theorem flank_bound (m : ℕ) (hm : 6 ≤ m) :
    (GeneralThree.secondBound (3*m+1):ℚ)+floor5161 (3*m) ≤
      (Superviber.lower (3*m+1):ℚ) := by
  apply le_trans _ (Nat.cast_le.mpr (le_max_left _ _))
  refine le_trans (add_le_add_right ?_ _) (Flank.versus65 m hm)
  let s := 3*m
  let R := GeneralAlt.publicReturn m
  have hr : (0:ℚ) < R := by exact_mod_cast (show 0 < R by have := Flank.order_ge m hm; unfold R; omega)
  have hu : 4*(R:ℚ) ≤ (s:ℚ)^2 := by
    exact_mod_cast SuperpermutationBounds.ChainReturns.returnZero_quadratic (show 2 ≤ 3*m by omega)
  have hs : (0:ℚ)<s := by unfold s; positivity
  have hk : (5161:ℚ) ≤ (s:ℚ)^3 := by
    have h : (18:ℚ) ≤ s := by exact_mod_cast (show 18 ≤ s by unfold s; omega)
    exact le_trans (show (5161:ℚ) ≤ 18^3 by norm_num) (by gcongr)
  have hr' := pow_le_pow_left₀ hr.le (show (R:ℚ) ≤ (s:ℚ)^2 by linarith) 2
  have hx := mul_le_mul hk hr' (by positivity) (by positivity)
  change 5161*(s.factorial:ℚ)/(s:ℚ)^13 ≤ (s.factorial:ℚ)/((R:ℚ)^2*(s:ℚ)^6)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hz := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ (s.factorial:ℚ)*(s:ℚ)^6 by positivity)
  linarith only [hz]


theorem strip_word (m : ℕ) (hm : 5 ≤ m) (w : Almanac.Word (3*m+2))
    (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    (GeneralThree.secondBound (3*m+2):ℚ) + coefficient (3*m+1)*Cross.scale (3*m+1) < (w.length:ℚ) := by
  have ho : GeneralThree.secondBound (3*m+2) = MixedStrips.TwoSided.mixedBound m := by
    simp only [GeneralThree.secondBound,show (3*m+2)%3=2 by omega,ite_true,
      show (3*m+2)/3=m by omega]
  rw [ho]
  by_cases hm7 : 7 ≤ m
  · have hs : 22 ≤ 3*m+1 := by omega
    by_cases ha : active m
    · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (family_word m ha w hw))
      obtain ⟨h0,h1,h2,_⟩ := sandwich m hm7
      have h := comparison _ hs _ (h0.trans_le h1) (hot_estimate m hm7)
      unfold delta at h2
      linarith only [h,h2]
    · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Gap.word_lower m hm w hw))
      obtain ⟨h0,h1,h2,_⟩ := Gap.sandwich m hm7
      have h := comparison _ hs _ (h0.trans_le h1) (other_estimate m hm7 ha)
      unfold Gap.delta at h2
      linarith only [h,h2]
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Gap.word_lower m hm w hw))
    interval_cases m
    · rw [Strip.previous17,Gap.at17]; norm_num [Cross.scale,coefficient,Htwo,K,Nat.factorial]
    · rw [Strip.previous20,Gap.at20]; norm_num [Cross.scale,coefficient,Htwo,K,Nat.factorial]

theorem small_margin (n : ℕ) (hn : 15 ≤ n) : coefficient (n-1)*Cross.scale (n-1) < floor5161 (n-1) := by
  rw [show floor5161 (n-1) = 5161*Cross.scale (n-1) from mul_div_assoc _ _ _]
  have hs : (14:ℚ) ≤ (↑(n-1:ℕ):ℚ) := by exact_mod_cast (show 14 ≤ n-1 by omega)
  have hh : 0 ≤ Htwo := by norm_num [Htwo,K]
  have hb := div_le_div_of_nonneg_left hh (by norm_num : (0:ℚ) < 14) hs
  apply mul_lt_mul_of_pos_right _ (Cross.scale_pos n hn)
  unfold coefficient
  exact lt_of_le_of_lt (add_le_add le_rfl hb) (by norm_num [K,Htwo])

theorem word (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    (GeneralThree.secondBound n:ℚ)+coefficient (n-1)*Cross.scale (n-1) < (w.length:ℚ) := by
  have hbase : (Superviber.lower n:ℚ) ≤ w.length := Nat.cast_le.mpr (Superviber.all_words n w hw)
  have hs := small_margin n hn
  by_cases h16 : n=16
  · subst n
    apply lt_of_lt_of_le _ hbase
    apply lt_of_lt_of_le _ (Nat.cast_le.mpr (le_max_right _ _))
    have he : extra 16 = Sixteen.lower := rfl
    rw [he,Sixteen.previous,Sixteen.exact_lower]
    norm_num [Cross.scale,coefficient,Htwo,K,Nat.factorial]
  rcases (show (∃ m : ℕ, 4 ≤ m ∧ n=3*m+2+1) ∨
      (∃ m : ℕ, 5 ≤ m ∧ n=3*m+2) ∨ (∃ m : ℕ, 6 ≤ m ∧ n=3*m+1) by
    by_cases ha : n%3 = 0
    · exact Or.inl ⟨n/3-1,by omega,by omega⟩
    by_cases hb : n%3 = 2
    · exact Or.inr (Or.inl ⟨n/3,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨n/3,by omega,by omega⟩)) with ⟨m,h,rfl⟩|⟨m,h,rfl⟩|⟨m,h,rfl⟩
  · exact lt_of_lt_of_le (add_lt_add_right hs _) ((peak_bound m h).trans hbase)
  · exact strip_word m h w hw
  · exact lt_of_lt_of_le (add_lt_add_right hs _) ((flank_bound m h).trans hbase)

theorem rounded (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    GeneralThree.secondBound n + ⌈coefficient (n-1)*Cross.scale (n-1)⌉₊ ≤ w.length := by
  have h := word n hn w hw
  have hn' : GeneralThree.secondBound n ≤ w.length :=
    (Superviber.strict n hn).le.trans (Superviber.all_words n w hw)
  have hc : ⌈coefficient (n-1)*Cross.scale (n-1)⌉₊ ≤ w.length-GeneralThree.secondBound n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn']
    linarith only [h]
  omega

end Cross.Band
#print axioms Cross.Band.word
#print axioms Cross.Band.rounded

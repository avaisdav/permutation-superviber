import StripCompare
namespace Strip
open _root_.ChainReturns SuperpermutationLowerBound.ChainReturns
open SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

theorem previous17 : mixedBound 5 = 377929702570911 := by
  have hR : returnOne 5 = 30 := by decide
  unfold mixedBound
  rw [hR]
  norm_num [bound,lam,intercept,priceP,priceT,denominator,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(245591707705315592/186127:ℚ)⌉₊ = 1319484586897 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at17 : lower 5 = 377929702570920 := by
  have hR : returnOne 5 = 30 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,P,T,D,Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(4295736452366863000/3255617:ℚ)⌉₊ = 1319484586906 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum17 (w : Almanac.Word 17) (hw : Almanac.IsSuperpermutation 17 w) :
    377929702570920 ≤ w.length := at17 ▸ word_lower 5 (by decide) w hw

theorem previous20 : mixedBound 6 = 2560989430180292444 := by
  have hR : returnOne 6 = 19 := by decide
  unfold mixedBound
  rw [hR]
  norm_num [bound,lam,intercept,priceP,priceT,denominator,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(1015290556378914796426/157597:ℚ)⌉₊ = 6442321594820427 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at20 : lower 6 = 2560989430180315132 := by
  have hR : returnOne 6 = 19 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,P,T,D,Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(73058587564339591807200/11340413:ℚ)⌉₊ = 6442321594843115 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum20 (w : Almanac.Word 20) (hw : Almanac.IsSuperpermutation 20 w) :
    2560989430180315132 ≤ w.length := at20 ▸ word_lower 6 (by decide) w hw

theorem strict (m : ℕ) (hm : 5 ≤ m) : mixedBound m < lower m := by
  by_cases h : m = 5
  · subst m; rw [at17,previous17]; decide
  have hi := improvement m (by omega)
  have hf : (0:ℚ) < (3*m+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlt : (mixedBound m:ℚ) < (lower m:ℚ) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hi
  exact_mod_cast hlt
end Strip
#print axioms Strip.strict
#print axioms Strip.minimum17
#print axioms Strip.minimum20

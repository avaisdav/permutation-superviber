import StripBound
import PeakCompare
import bridge.ReturnPositivity
/-! A polynomial-scale gain over the earlier two-sided price for n = 3m+2. -/
namespace Strip
open _root_.ChainReturns SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
open SuperpermutationLowerBound.ChainReturns
set_option maxHeartbeats 1800000

theorem growth (s : ℕ) (hs : 19 ≤ s) : s^14 ≤ 8*s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 14
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h4 : (s+1)^14 ≤ 4*s^14 := by omega
    rw [Nat.factorial_succ]
    calc
      _ ≤ 4*s^14 := h4
      _ ≤ (s+1)*(8*s.factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

theorem difference (m : ℕ) (hm : 3 ≤ m) :
    let R := returnOne m
    16/((3*m+1:ℕ):ℚ)^6 ≤ priceT m R - T m R := by
  intro R
  let s : ℚ := (3*m+1:ℕ)
  have hsp : 0 < s := by unfold s; positivity
  have hr : (9:ℚ) ≤ R := by exact_mod_cast nine m hm
  have hq : (0:ℚ) < Q m := by exact_mod_cast (show 0<Q m by unfold Q; omega)
  have hd : 0 < D m R := by linarith [Dge m R hm (nine m hm)]
  have ht : 0 < denominator R := by unfold denominator; linarith
  have he : D m R = denominator R - 1/(Q m:ℚ) := rfl
  have hv : (denominator R - D m R)*(Q m:ℚ) = 1 := by
    rw [he,sub_sub_cancel,div_mul_cancel₀ _ hq.ne']
  have hu : 4*(R:ℚ) ≤ s^2 := by unfold s; exact_mod_cast returnOne_quadratic hm
  have hq' : (Q m:ℚ) ≤ s^2 := by
    unfold s
    exact_mod_cast (show Q m ≤ (3*m+1)^2 by unfold Q onePeriod; nlinarith)
  have hl : denominator R ≤ s^2/4 := by unfold denominator; linarith
  have hl' : D m R ≤ s^2/4 :=
    le_trans (show D m R ≤ denominator R by rw [he]; exact sub_le_self _ (by positivity)) hl
  have hprod := mul_le_mul (mul_le_mul hl' hl ht.le (by positivity)) hq' hq.le (by positivity)
  change 16/s^6 ≤ 2*oneMean m-1/denominator R - (2*oneMean m-1/D m R)
  rw [sub_sub_sub_cancel_left, div_sub_div _ _ hd.ne' ht.ne']
  apply (div_le_div_iff₀ (by positivity) (mul_pos hd ht)).2
  apply le_of_mul_le_mul_right _ hq
  have hx := congrArg (fun z : ℚ => z*s^6) hv
  linarith only [hx,hprod]

theorem improvement (m : ℕ) (hm : 6 ≤ m) :
    let s := 3*m+1
    (mixedBound m:ℚ)+240*(s.factorial:ℚ)/(s:ℚ)^14 ≤ (lower m:ℚ) := by
  intro s
  let R := returnOne m
  have hs : 19 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hr : 9 ≤ R := nine m (by omega)
  have ho := strong_admissible m R (by omega) (by omega)
  have hn := admissible m R (by omega) hr
  have htu : priceT m R ≤ (s:ℚ)^2/2 := by
    have hr' : (9:ℚ) ≤ R := by exact_mod_cast hr
    have hv : 0 < denominator R := by unfold denominator; linarith
    have hz : 0 ≤ 1/denominator R := by positivity
    unfold priceT oneMean s
    push_cast
    nlinarith
  have hT : 1 ≤ T m R := by
    have hd := Dge m R (by omega) hr
    have hq : 1/D m R ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast hm
    unfold T oneMean
    nlinarith
  have hdiff : 16/(s:ℚ)^6 ≤ priceT m R - T m R := difference m (by omega)
  have hlt : T m R ≤ priceT m R := by linarith [show 0 ≤ 16/(s:ℚ)^6 by positivity]
  have hc := Peak.compare s (by omega) (priceP m R) (priceT m R) (P m R) (T m R)
    ho.p_nonneg ho.p_le_t (hT.trans hlt) htu hn.p_nonneg hn.p_le_t hT hlt
  have hg : (s:ℚ)^14 ≤ 8*(s.factorial:ℚ) := by exact_mod_cast growth s hs
  have hz : 2 ≤ 16*(s.factorial:ℚ)/(s:ℚ)^14 := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hgap : 256*(s.factorial:ℚ)/(s:ℚ)^14 ≤
      16*(priceT m R - T m R)*(s.factorial:ℚ)/(s:ℚ)^8 := by
    calc
      _ = 16*(16/(s:ℚ)^6)*(s.factorial:ℚ)/(s:ℚ)^8 := by field_simp; ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ hc
  rw [mul_div_assoc 256] at hgap
  rw [mul_div_assoc 16] at hz
  rw [mul_div_assoc 240]
  change (bound (s+1) (priceP m R) (priceT m R):ℚ) + _ ≤ _
  linarith only [hgap,hz]

end Strip
#print axioms Strip.improvement

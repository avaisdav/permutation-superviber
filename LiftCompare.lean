import LiftEnvelope
import StripCompare
/-! Retain the exact denominators through the rounding lemma of PeakCompare. -/
namespace Lift
open SuperpermutationLowerBound.ChainReturns
open _root_.ChainReturns SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
set_option maxHeartbeats 2400000

private def principal (s F t : ℚ) := (((s-2)*t-2)*F)/den0 s t
private def penalty (s p t : ℚ) := (2*(s-1)*t+4*p)/den0 s t

private theorem den_range {s t : ℚ} (hs : 10 ≤ s) (ht : 1 ≤ t) (hu : t ≤ s^2/2) :
    0 < den0 s t ∧ den0 s t ≤ s^4/2 := by
  have h : 0 ≤ s^2-2*s-2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left ht h
  have h2 := mul_le_mul (show s^2-2*s-2 ≤ s^2 by linarith) hu
    (show 0≤t by linarith) (sq_nonneg s)
  unfold den0
  constructor <;> nlinarith

private theorem rounding {s F p t : ℚ} (hs : 10 ≤ s) (hf : 0<F) (ht : 1≤t)
    (hu : t≤s^2/2) (hp : 0≤p) (hpt : p ≤ t) :
    principal s F t - 1 ≤ (⌈principal s F t - penalty s p t⌉₊:ℚ) ∧
    (⌈principal s F t - penalty s p t⌉₊:ℚ) ≤ principal s F t + 1 := by
  have hd := (den_range hs ht hu).1
  have hpos : 0 ≤ principal s F t := by
    exact div_nonneg (mul_nonneg (by nlinarith) hf.le) hd.le
  have hlo : 0 ≤ penalty s p t := by
    unfold penalty
    exact div_nonneg (by nlinarith) hd.le
  have hhi : penalty s p t ≤ 1 := by
    apply (div_le_one hd).2
    have hn := mul_le_mul_of_nonneg_right
      (show 2*s ≤ s^2-4*s-4 by nlinarith) (show 0≤t by linarith)
    unfold den0
    nlinarith
  constructor
  · linarith [Nat.le_ceil (principal s F t - penalty s p t)]
  · have h := Nat.ceil_mono (show principal s F t - penalty s p t ≤ principal s F t by linarith)
    have h' : (⌈principal s F t-penalty s p t⌉₊:ℚ) ≤ (⌈principal s F t⌉₊:ℚ) := by exact_mod_cast h
    exact h'.trans (Nat.ceil_lt_add_one hpos).le

private theorem normalized (s : ℕ) (p t : ℚ) :
    (lam s t*(s.factorial:ℚ)-intercept s p t)/((s:ℚ)*lam s t-2*t) =
      principal s s.factorial t - penalty s p t := by
  unfold principal penalty
  rw [← sub_div]
  congr 1
  · unfold lam intercept; ring
  · unfold lam den0; ring

theorem exact_gain (s : ℕ) (hs : 10 ≤ s) (p t q u : ℚ)
    (hp : 0 ≤ p) (hpt : p ≤ t) (ht : 1 ≤ t) (htu : t ≤ (s:ℚ)^2/2)
    (hq : 0 ≤ q) (hqu : q ≤ u) (hu : 1 ≤ u) (hlt : u ≤ t) :
    (bound (s+1) p t:ℚ) + 4*(t-u)*(s.factorial:ℚ)/(den0 s u*den0 s t) - 2 ≤
    (bound (s+1) q u:ℚ) ∧
    (bound (s+1) q u:ℚ) ≤
      (bound (s+1) p t:ℚ) + 4*(t-u)*(s.factorial:ℚ)/(den0 s u*den0 s t) + 2 := by
  have hs' : (10:ℚ) ≤ s := by exact_mod_cast hs
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have huu := hlt.trans htu
  have dt := den_range hs' ht htu
  have du := den_range hs' hu huu
  have h : 4*(t-u)*(s.factorial:ℚ)/(den0 s u*den0 s t) =
      principal s s.factorial u - principal s s.factorial t := by
    unfold principal
    rw [div_sub_div _ _ du.1.ne' dt.1.ne']
    congr 1
    unfold den0
    ring
  have old := (rounding hs' hf ht htu hp hpt)
  have new := (rounding hs' hf hu huu hq hqu)
  unfold bound
  simp only [Nat.add_sub_cancel,normalized,Nat.cast_add]
  constructor <;> linarith

def roof (m : ℕ) : ℚ :=
  (Strip.Q m:ℚ) * ((returnOne m:ℚ)-1)^2 * (den0 (3*m+1:ℕ) (2*oneMean m))^2

def base (m : ℕ) : ℚ :=
  (Strip.Q m:ℚ) * ((returnOne m:ℚ)-2)^2 * (den0 (3*m+1:ℕ) (2*oneMean m-1))^2

noncomputable def delta (m : ℕ) : ℚ :=
  (Strip.lower m:ℚ) - (mixedBound m:ℚ)

open Strip in
theorem sandwich (m : ℕ) (hm : 7 ≤ m) :
    let s := 3*m+1
    0 < base m ∧ base m ≤ roof m ∧
    4*(s.factorial:ℚ)/roof m - 2 ≤ delta m ∧ delta m ≤ 4*(s.factorial:ℚ)/base m + 2 := by
  intro s
  let R := returnOne m
  have hs : 22 ≤ s := by unfold s; omega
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
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
    unfold T oneMean
    nlinarith
  have hdiff : 16/(s:ℚ)^6 ≤ priceT m R - T m R := difference m (by omega)
  have hlt : T m R ≤ priceT m R := by linarith [show 0 ≤ 16/(s:ℚ)^6 by positivity]
  have hc := exact_gain s (by omega) (priceP m R) (priceT m R) (P m R) (T m R)
    ho.p_nonneg ho.p_le_t (hT.trans hlt) htu hn.p_nonneg hn.p_le_t hT hlt
  let d := denominator R
  let e := D m R
  let a := (Q m:ℚ)
  let t := priceT m R
  let u := T m R
  let v := 2*oneMean m
  have hd : 0 < d := by
    have hr' : (9:ℚ) ≤ R := by exact_mod_cast hr
    unfold d denominator
    linarith
  have ha : 0 < a := by unfold a; exact_mod_cast (show 0 < Q m by unfold Q; omega)
  have he : 0 < e := by unfold e; linarith [Dge m R (by omega) hr]
  have eq : e = d-1/a := rfl
  have hid : (t-u)*(a*d*e) = 1 := by
    calc
      _ = (d-e)*a := by
        change (v-1/d-(v-1/e))*(a*d*e) = _
        rw [sub_sub_sub_cancel_left]
        field_simp
      _ = 1 := by rw [eq, sub_sub_cancel, div_mul_cancel₀ _ ha.ne']
  have hs10 : (10:ℚ) ≤ s := by exact_mod_cast (show 10 ≤ s by omega)
  have dt : 0 < den0 s t := (den_range hs10 (hT.trans hlt) htu).1
  have du : 0 < den0 s u := (den_range hs10 hT (hlt.trans htu)).1
  have ht : t ≤ v := sub_le_self _ (by change 0 ≤ 1/d; positivity)
  have hx : den0 s t ≤ den0 s v := by
    unfold den0
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht (by nlinarith)) _
  have hy : den0 s u ≤ den0 s v := by
    unfold den0
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_trans hlt ht) (by nlinarith)) _
  have hv := dt.trans_le hx
  let b := (R:ℚ)-2
  have hb : 0 < b := by
    have h : (9:ℚ) ≤ R := by exact_mod_cast hr
    unfold b
    linarith
  have hed : e ≤ d := by rw [eq]; exact sub_le_self _ (by positivity)
  have hbe : b ≤ e := by
    have h1 : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ Q m by unfold Q; omega)
    have h2 := (div_le_one ha).mpr h1
    rw [eq]
    unfold b d denominator
    linarith
  have hu : v-1 ≤ u := by
    have he7 : 7 ≤ e := Dge m R (by omega) hr
    exact sub_le_sub_left (show 1/e ≤ 1 from (div_le_one he).mpr (by linarith)) _
  have hz : 0 < den0 s (v-1) := by
    have h : (7:ℚ) ≤ m := by exact_mod_cast hm
    have hv1 : 1 ≤ v-1 := by unfold v oneMean; nlinarith
    exact (den_range hs10 hv1 ((hu.trans hlt).trans htu)).1
  have hz' : den0 s (v-1) ≤ den0 s u := by
    unfold den0
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hu (by nlinarith)) _
  have hz'' : den0 s (v-1) ≤ den0 s t := by
    unfold den0
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hu.trans hlt) (by nlinarith)) _
  let W := (a*d*e)*(den0 s u*den0 s t)
  have hW : 0 < W := by unfold W; positivity
  have low : base m ≤ W := by
    change a*b^2*(den0 s (v-1))^2 ≤ _
    rw [sq,sq,← mul_assoc a]
    unfold W
    have hbd := hbe.trans hed
    gcongr
  have high : W ≤ roof m := by
    change W ≤ a*d^2*(den0 s v)^2
    rw [sq,sq,← mul_assoc a]
    unfold W
    gcongr
  have hp : 0 < base m := by
    change 0 < a*b^2*(den0 s (v-1))^2
    positivity
  have hcorr : 4*(t-u)*(s.factorial:ℚ)/(den0 s u*den0 s t) = 4*(s.factorial:ℚ)/W := by
    apply (div_eq_div_iff (mul_pos du dt).ne' hW.ne').mpr
    have hi := congrArg (fun x:ℚ => x*((s.factorial:ℚ)*(den0 s u*den0 s t))) hid
    unfold W
    linarith only [hi]
  unfold t u at hcorr
  rw [hcorr] at hc
  refine ⟨hp,low.trans high,?_,?_⟩
  · have h := div_le_div_of_nonneg_left (show 0 ≤ 4*(s.factorial:ℚ) by positivity) hW high
    change _ ≤ (bound (s+1) (P m R) (T m R):ℚ) - (bound (s+1) (priceP m R) (priceT m R):ℚ)
    linarith only [hc.1,h]
  · have h := div_le_div_of_nonneg_left (show 0 ≤ 4*(s.factorial:ℚ) by positivity) hp low
    change (bound (s+1) (P m R) (T m R):ℚ) - (bound (s+1) (priceP m R) (priceT m R):ℚ) ≤ _
    linarith only [hc.2,h]

theorem strip_large (m : ℕ) (hm : 7 ≤ m) (hx21 : m ≠ 21) :
    let s := 3*m+1
    (mixedBound m:ℚ)+6316*(s.factorial:ℚ)/(s:ℚ)^14 ≤ (Strip.lower m:ℚ) := by
  intro s
  have hs : 22 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hp,hh,hl,_⟩ := sandwich m hm
  have hbig : 12633*roof m ≤ 8*(s:ℚ)^14 := by
    unfold roof
    rw [← mul_assoc,← mul_assoc]
    exact tight_all m (by omega) hx21
  have hgap : (12633/2)*(s.factorial:ℚ)/(s:ℚ)^14 ≤ 4*(s.factorial:ℚ)/roof m := by
    apply (div_le_div_iff₀ (by positivity) (hp.trans_le hh)).2
    have hz := mul_le_mul_of_nonneg_right hbig hf.le
    linarith only [hz]
  have hgt : 4 ≤ (s.factorial:ℚ)/(s:ℚ)^14 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth s hs
  rw [mul_div_assoc (12633/2:ℚ)] at hgap
  rw [mul_div_assoc 6316]
  change 4*(s.factorial:ℚ)/roof m - 2 ≤ (Strip.lower m:ℚ) - (mixedBound m:ℚ) at hl
  linarith only [hgap,hgt,hl]

theorem strip_all (m : ℕ) (hm : 5 ≤ m) (hx21 : m ≠ 21) :
    let s := 3*m+1
    (mixedBound m:ℚ)+6316*(s.factorial:ℚ)/(s:ℚ)^14 ≤ (Strip.lower m:ℚ) := by
  by_cases h : 7 ≤ m
  · exact strip_large m h hx21
  interval_cases m
  · rw [Strip.previous17,Strip.at17]
    norm_num [Nat.factorial]
  · rw [Strip.previous20,Strip.at20]
    norm_num [Nat.factorial]

end Lift
#print axioms Lift.strip_all

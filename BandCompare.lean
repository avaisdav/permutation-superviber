import BandBound
import GapGeneral
/-! Note VIII. Price comparison using the same rounding lemma as CrossCompare.
Here the width of a group is m. -/
namespace Cross.Band
open SuperpermutationLowerBound.ChainReturns
open _root_.ChainReturns SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
open Lift (den0 exact_gain)
open Strip (nine)
set_option maxHeartbeats 5000000

private theorem den_range {s t : ℚ} (hs : 10 ≤ s) (ht : 1 ≤ t) (hu : t ≤ s^2/2) :
    0 < den0 s t ∧ den0 s t ≤ s^4/2 := by
  have h : 0 ≤ s^2-2*s-2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left ht h
  have h2 := mul_le_mul (show s^2-2*s-2 ≤ s^2 by linarith) hu
    (show 0≤t by linarith) (sq_nonneg s)
  unfold den0
  constructor <;> nlinarith

def roof (m : ℕ) : ℚ :=
  (width m) * ((returnOne m:ℚ)-1)^2 * (den0 (3*m+1:ℕ) (2*oneMean m))^2

def base (m : ℕ) : ℚ :=
  (width m) * ((returnOne m:ℚ)-2)^2 * (den0 (3*m+1:ℕ) (2*oneMean m-1))^2

noncomputable def delta (m : ℕ) : ℚ :=
  (lower m:ℚ) - (mixedBound m:ℚ)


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
  have hT : 1 ≤ slope m R := by
    have hd := rate_ge m R (by omega) hr
    have hq : 1/rate m R ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hm' : (6:ℚ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
    unfold slope oneMean
    nlinarith
  have hlt : slope m R ≤ priceT m R := by
    apply sub_le_sub_left
    have hd : 0 < rate m R := by linarith [rate_ge m R (by omega) hr]
    have hl : rate m R ≤ denominator R := sub_le_self _ (show (0:ℚ) ≤ 1/(width m) by unfold width; positivity)
    exact one_div_le_one_div_of_le hd hl
  have hc := exact_gain s (by omega) (priceP m R) (priceT m R) (price m R) (slope m R)
    ho.p_nonneg ho.p_le_t (hT.trans hlt) htu hn.p_nonneg hn.p_le_t hT hlt
  let d := denominator R
  let e := rate m R
  let a := (width m)
  let t := priceT m R
  let u := slope m R
  let v := 2*oneMean m
  have hd : 0 < d := by
    have hr' : (9:ℚ) ≤ R := by exact_mod_cast hr
    unfold d denominator
    linarith
  have ha : 0 < a := by unfold a width; exact_mod_cast (show 0 < m by omega)
  have he : 0 < e := by unfold e; linarith [rate_ge m R (by omega) hr]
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
    have h1 : 1 ≤ a := by unfold a width; exact_mod_cast (show 1 ≤ m by omega)
    have h2 := (div_le_one ha).mpr h1
    rw [eq]
    unfold b d denominator
    linarith
  have hu : v-1 ≤ u := by
    have he7 : 7 ≤ e := rate_ge m R (by omega) hr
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
    change _ ≤ (bound (s+1) (price m R) (slope m R):ℚ) - (bound (s+1) (priceP m R) (priceT m R):ℚ)
    linarith only [hc.1,h]
  · have h := div_le_div_of_nonneg_left (show 0 ≤ 4*(s.factorial:ℚ) by positivity) hp low
    change (bound (s+1) (price m R) (slope m R):ℚ) - (bound (s+1) (priceP m R) (priceT m R):ℚ) ≤ _
    linarith only [hc.2,h]


def K : ℚ := 25509168 / 5929
def Htwo : ℚ := K * 215 / 77
def coefficient (s : ℕ) : ℚ := K + Htwo / (s:ℚ)

open SuperpermutationLowerBound.Refinement.ChainReturns in
theorem other_return (m : ℕ) (hm : 7 ≤ m) (ho : ¬active m) :
    9 * returnOne m ≤ (2*m+1)*(7*m+2) := by
  unfold active at ho
  obtain ⟨u,r,hr,rfl⟩ : ∃ u r : ℕ, r < 6 ∧ m=6*u+r := ⟨m/6,m%6,by omega,by omega⟩
  have hu : u ≤ u*u := by nlinarith [show 1 ≤ u by omega]
  interval_cases r
  · rw [returnOne_residue_0]
    nlinarith
  · rw [returnOne_residue_1]
    nlinarith [Nat.lcm_le_mul (show 0 < 4*u+1 by omega) (show 0 < 14*u+3 by omega)]
  · rw [returnOne_residue_2]
    nlinarith
  · obtain ⟨t,ht⟩ : ∃ t, u=2*t := ⟨u/2,by omega⟩
    rw [returnOne_residue_3,ht]
    have hl : Nat.lcm (7*(2*t)+4) (11*(2*t)+6) ≤ (7*t+2)*(11*(2*t)+6) := by
      apply Nat.le_of_dvd (by positivity)
      apply Nat.lcm_dvd
      · exact ⟨11*t+3,by ring⟩
      · exact dvd_mul_left _ _
    nlinarith
  · rw [returnOne_residue_4]
    nlinarith [Nat.lcm_le_mul (show 0 < 4*u+3 by omega) (show 0 < 7*u+5 by omega)]
  · obtain ⟨t,ht⟩ : ∃ t, u=2*t := ⟨u/2,by omega⟩
    rw [returnOne_residue_5,ht]
    have hl : Nat.lcm (7*(2*t)+6) (11*(2*t)+10) ≤ (7*t+3)*(11*(2*t)+10) := by
      apply Nat.le_of_dvd (by positivity)
      apply Nat.lcm_dvd
      · exact ⟨11*t+5,by ring⟩
      · exact dvd_mul_left _ _
    nlinarith

theorem hot_poly (x : ℚ) (hx : 0 ≤ x) :
    let m := x+7
    let s := 3*m+1
    (K*(s:ℚ)^2+Htwo*s+1)*m*((7*m+3)*(11*m+3)-36)^2*(den0 s (2*m^2+2*m-2))^2 ≤
      4*36^2*s^15 := by
  intro m s
  apply sub_nonneg.mp
  unfold Htwo K den0 s m
  ring_nf
  positivity

theorem other_poly (x : ℚ) (hx : 0 ≤ x) :
    let m := x+7
    let s := 3*m+1
    (K*(s:ℚ)^2+Htwo*s+1)*(m+3)*((2*m+1)*(7*m+2)-9)^2*(den0 s (2*m^2+2*m-2))^2 ≤
      4*9^2*s^15 := by
  intro m s
  apply sub_nonneg.mp
  unfold Htwo K den0 s m
  ring_nf
  positivity

theorem hot_estimate (m : ℕ) (hm : 7 ≤ m) :
    let s : ℚ := (3*m+1:ℕ)
    (K*(s:ℚ)^2+Htwo*s+1)*roof m ≤ 4*s^15 := by
  have hm' : (7:ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 36 * (returnOne m:ℚ) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3) := by
    exact_mod_cast Lift.radius_envelope m (by omega)
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 36*((returnOne m:ℚ)-1))
    (show 36*((returnOne m:ℚ)-1) ≤ (7*(m:ℚ)+3)*(11*(m:ℚ)+3)-36 by linarith) 2
  have h3 := hot_poly ((m:ℚ)-7) (by linarith)
  dsimp only at h3
  rw [sub_add_cancel] at h3
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  dsimp only
  unfold roof width
  rw [he,show ((3*m+1:ℕ):ℚ) = 3*(m:ℚ)+1 by push_cast; rfl]
  have hh : 0 < Htwo := by norm_num [Htwo,K]
  have hk : 0 < K := by norm_num [K]
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (K*(3*(m:ℚ)+1)^2+Htwo*(3*(m:ℚ)+1)+1)*(m:ℚ)*(den0 (3*(m:ℚ)+1) (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  linarith only [h3,h4]

theorem other_estimate (m : ℕ) (hm : 7 ≤ m) (ho : ¬active m) :
    let s : ℚ := (3*m+1:ℕ)
    (K*(s:ℚ)^2+Htwo*s+1)*Gap.roof m ≤ 4*s^15 := by
  have hm' : (7:ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 9 * (returnOne m:ℚ) ≤ (2*(m:ℚ)+1)*(7*(m:ℚ)+2) := by
    exact_mod_cast other_return m hm ho
  have hr : (9:ℚ) ≤ returnOne m := by exact_mod_cast Strip.nine m (by omega)
  have h2 := pow_le_pow_left₀ (by linarith : (0:ℚ) ≤ 9*((returnOne m:ℚ)-1))
    (show 9*((returnOne m:ℚ)-1) ≤ (2*(m:ℚ)+1)*(7*(m:ℚ)+2)-9 by linarith) 2
  have h3 := other_poly ((m:ℚ)-7) (by linarith)
  dsimp only at h3
  rw [sub_add_cancel] at h3
  have he : 2*oneMean m = 2*(m:ℚ)^2+2*m-2 := by unfold oneMean; ring
  dsimp only
  unfold Gap.roof Gap.width
  rw [he,show ((3*m+1:ℕ):ℚ) = 3*(m:ℚ)+1 by push_cast; rfl]
  have hh : 0 < Htwo := by norm_num [Htwo,K]
  have hk : 0 < K := by norm_num [K]
  have h4 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (K*(3*(m:ℚ)+1)^2+Htwo*(3*(m:ℚ)+1)+1)*((m:ℚ)+3)*(den0 (3*(m:ℚ)+1) (2*(m:ℚ)^2+2*m-2))^2 by positivity)
  linarith only [h3,h4]

theorem growth15 (s : ℕ) (hs : 22 ≤ s) : 4*s^15 ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 15
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h5 : (s+1)^15 ≤ 5*s^15 := by omega
    rw [Nat.factorial_succ]
    calc
      _ ≤ 5*(4*s^15) := by omega
      _ ≤ (s+1)*s.factorial := Nat.mul_le_mul (by omega) ih

theorem comparison (s : ℕ) (hs : 22 ≤ s) (u : ℚ) (hu : 0 < u)
    (hc : (K*(s:ℚ)^2+Htwo*s+1)*u ≤ 4*(s:ℚ)^15) :
    coefficient s*Cross.scale s < 4*(s.factorial:ℚ)/u - 2 := by
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hl : (K*(s:ℚ)^2+Htwo*s+1)*(s.factorial:ℚ)/(s:ℚ)^15 ≤ 4*(s.factorial:ℚ)/u := by
    apply (div_le_div_iff₀ (by positivity) hu).2
    have h := mul_le_mul_of_nonneg_right hc hf.le
    linarith only [h]
  have hg : 4 ≤ (s.factorial:ℚ)/(s:ℚ)^15 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast growth15 s hs
  have he : (K*(s:ℚ)^2+Htwo*s+1)*(s.factorial:ℚ)/(s:ℚ)^15 =
      coefficient s*Cross.scale s + (s.factorial:ℚ)/(s:ℚ)^15 := by
    unfold coefficient Cross.scale
    field_simp
    <;> ring
  rw [he] at hl
  linarith only [hg,hl]

end Cross.Band
#print axioms Cross.Band.comparison

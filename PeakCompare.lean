import PeakOrder

/-!
A quadratic-slope version of the rounding argument from FlankCompare.
The comparison is uniform in the two endpoint prices.
-/
namespace Peak
open SuperpermutationLowerBound.ChainReturns
set_option maxHeartbeats 1600000

private def baseDen (s t : ℚ) := (s^2-2*s-2)*t-2*s
private def principal (s F t : ℚ) := (((s-2)*t-2)*F)/baseDen s t
private def penalty (s p t : ℚ) := (2*(s-1)*t+4*p)/baseDen s t

private theorem den_range {s t : ℚ} (hs : 10 ≤ s) (ht : 1 ≤ t) (hu : t ≤ s^2/2) :
    0 < baseDen s t ∧ baseDen s t ≤ s^4/2 := by
  have h : 0 ≤ s^2-2*s-2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left ht h
  have h2 := mul_le_mul (show s^2-2*s-2 ≤ s^2 by linarith) hu
    (show 0≤t by linarith) (sq_nonneg s)
  unfold baseDen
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
    unfold baseDen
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
  · unfold lam baseDen; ring

theorem compare (s : ℕ) (hs : 10 ≤ s) (p t q u : ℚ)
    (hp : 0 ≤ p) (hpt : p ≤ t) (ht : 1 ≤ t) (htu : t ≤ (s:ℚ)^2/2)
    (hq : 0 ≤ q) (hqu : q ≤ u) (hu : 1 ≤ u) (hlt : u ≤ t) :
    (bound (s+1) p t:ℚ) + 16*(t-u)*(s.factorial:ℚ)/(s:ℚ)^8 - 2 ≤
    (bound (s+1) q u:ℚ) := by
  have hs' : (10:ℚ) ≤ s := by exact_mod_cast hs
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hsp : (0:ℚ) < s := by linarith
  have huu := hlt.trans htu
  have dt := den_range hs' ht htu
  have du := den_range hs' hu huu
  have hprod : baseDen s u * baseDen s t ≤ (s:ℚ)^8/4 := by
    have z := mul_le_mul du.2 dt.2 dt.1.le (by positivity)
    linarith
  have h : 16*(t-u)*(s.factorial:ℚ)/(s:ℚ)^8 ≤
      principal s s.factorial u - principal s s.factorial t := by
    unfold principal
    rw [div_sub_div _ _ du.1.ne' dt.1.ne']
    apply (div_le_div_iff₀ (by positivity) (mul_pos du.1 dt.1)).2
    have hv := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 16*(t-u)*(s.factorial:ℚ) from
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlt)) hf.le)
    unfold baseDen at *
    linarith only [hv]
  have old := (rounding hs' hf ht htu hp hpt).2
  have new := (rounding hs' hf hu huu hq hqu).1
  unfold bound
  simp only [Nat.add_sub_cancel,normalized,Nat.cast_add]
  linarith

open _root_.ChainReturns DirectedPacking

/-- Quantitative gain *after* the ceilings, valid for every m ≥ 4. -/
theorem improvement (m : ℕ) (hm : 4 ≤ m) :
    let s := 3*m+2
    let r := periodA m hm
    (bound (s+1) (priceP m) (priceT m):ℚ) +
      6*(s.factorial:ℚ)/((r:ℚ)*(s:ℚ)^8) ≤ (lower m hm:ℚ) := by
  intro s r
  have hs : 10 ≤ s := by unfold s; omega
  have hs' : (0:ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have hr : 0 < r := orderOf_pos _
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hbase : (r:ℚ)*(s:ℚ)^8 ≤ s.factorial := by exact_mod_cast enough m hm
  have ha := admissible m hm r hr
  have ho := admissible_directed m hm
  have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
  have hq : 1 ≤ P m := by unfold P; linarith [ho.p_nonneg]
  have hu := hq.trans ha.p_le_t
  have hd := (discount_range m r hm hr).1
  have hlt : T m r ≤ priceT m := sub_le_self _ hd.le
  have htu : priceT m ≤ (s:ℚ)^2/2 := by
    have hth := twoMean_threshold m (by omega)
    have hv : ((twoThreshold m : ℕ) : ℚ) = 2*(m:ℚ)*(m+1) := by simp [twoThreshold]
    unfold priceT s
    push_cast
    nlinarith
  have hc := compare s hs (priceP m) (priceT m) (P m) (T m r)
    ho.p_nonneg ho.p_le_t (hu.trans hlt) htu ha.p_nonneg ha.p_le_t hu hlt
  refine le_trans ?_ hc
  have hgap : 8*(s.factorial:ℚ)/((r:ℚ)*(s:ℚ)^8) ≤
      16*(priceT m-T m r)*(s.factorial:ℚ)/(s:ℚ)^8 := by
    rw [T, sub_sub_cancel, discount]
    field_simp
    nlinarith [(fee_bounds m hm).1]
  have h₁ : 1 ≤ (s.factorial:ℚ)/((r:ℚ)*(s:ℚ)^8) := (one_le_div (by positivity)).2 hbase
  rw [mul_div_assoc] at hgap
  rw [mul_div_assoc 6]
  linarith

theorem strict (m : ℕ) (hm : 4 ≤ m) :
    bound (3*m+2+1) (priceP m) (priceT m) + 6 ≤ lower m hm := by
  have h := improvement m hm
  have hr : (0:ℚ) < periodA m hm := by exact_mod_cast (orderOf_pos (step m hm))
  have hz : 6 ≤ 6*((3*m+2).factorial:ℚ)/((periodA m hm:ℚ)*((3*m+2:ℕ):ℚ)^8) := by
    apply (le_div_iff₀ (by positivity)).2
    have he : (periodA m hm:ℚ)*((3*m+2:ℕ):ℚ)^8 ≤ (3*m+2).factorial := by
      exact_mod_cast enough m hm
    linarith
  dsimp only at h
  exact_mod_cast (le_trans (add_le_add_right hz _) h)

end Peak
#print axioms Peak.improvement
#print axioms Peak.strict

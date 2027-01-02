import CrossGeneral

/-! Note VII, uncompiled research draft. GapLedger proves the counting lemma
and GapBound supplies the hypothesis used by gain3005 below. -/
namespace Cross
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
open MixedStrips MixedStrips.TwoSided Strip
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The initial band before the first A is dispensable. -/
theorem trimA (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
    {hk : 7 ≤ 3*m+2} {p : OverlapPath (3*m+2)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m+1-2) (pathA m ++ arc m) seg.deficitString := by
  obtain ⟨x,r,j,y,q,l,hx,hy,hr,hq,hj,hl,hit⟩ := alignment m hm hn
  apply collision _ hn seg [] (pathA m) (arc m) x r j y q l _ _ hr hq hj hl hit
  · have he : pathA m = arc m ++ (band m ++ repeatedCells (arc m ++ band m) (m-1)) := by
      unfold pathA
      conv => lhs; arg 2; rw [show m=m-1+1 by omega]
      rw [repeatedCells,List.append_assoc]
    rw [he]
    apply pair_start
    omega
  · simpa [arc,leftUnit] using pair_start (onePeriod m-1-1) (m-1) y (by omega) []

/-- Only one further full cell is needed after the fourth B. -/
theorem trimBE (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
    {hk : 7 ≤ 3*m+2} {p : OverlapPath (3*m+2)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m+1-2) (pathB m ++ eff (onePeriod m-1) (m-1)) seg.deficitString := by
  have hb : 2*m+3 ≤ onePeriod m := by unfold onePeriod; nlinarith
  apply collision _ hn seg [] (pathB m) (eff (onePeriod m-1) (m-1)) (2*m-2) (3*m-6) 0 0 0 0
    _ _ (by omega) (by omega) (by omega) (by omega)
    (alignB m hm hn (fun i hi => coordinateB m i hm hi))
  · have hh : pathB m = arcB m ++ (band m ++ repeatedCells (arcB m ++ band m) 2 ++ arcB m) := by
      simp [pathB,repeatedCells,List.append_assoc]
    rw [hh]
    apply pair_start
    omega
  · simpa [eff] using pair_start (onePeriod m-1) (m-1) 0 (by omega) []

namespace Gap

def width (m : ℕ) : ℚ := (m:ℚ) + 3
def rate (m R : ℕ) : ℚ := (R:ℚ) - 1 - 1 / width m
def price (m R : ℕ) : ℚ := (onePeriod m:ℚ) + (5 - 4 / width m) / (2 * rate m R)
def slope (m R : ℕ) : ℚ := 2 * oneMean m - 1 / rate m R

theorem transfer (m R : ℕ) (L len q z : ℚ)
    (hr : 0 < rate m R)
    (cap : width m * len + L + 3 ≤ width m * (((R:ℚ)-1)*(L+1)+3))
    (tiles : q ≤ 2*len) (loss : z ≤ oneMean m*q - L + (m:ℚ)^2) :
    2*z ≤ 2*price m R + slope m R*(q-1) := by
  have hw : 0 < width m := by unfold width; positivity
  have hlen : len ≤ rate m R*(L+1) + 3 - 2/width m := by
    apply le_of_mul_le_mul_left _ hw
    have idn : width m * (rate m R*(L+1) + 3 - 2/width m) =
        width m * (((R:ℚ)-1)*(L+1)+3) - L - 3 := by
      unfold rate
      field_simp [ne_of_gt hw, ne_of_gt hr]
      <;> ring
    rw [idn]
    linarith
  have hbase : (onePeriod m:ℚ) = oneMean m+(m:ℚ)^2+1 := by
    simp [onePeriod,oneMean]
    ring
  apply le_of_mul_le_mul_left _ hr
  have eqn : rate m R * (2*price m R + slope m R*(q-1)) =
      2*rate m R*(oneMean m*q + (m:ℚ)^2 + 1) - q + 6 - 4/width m := by
    unfold price slope
    rw [hbase]
    field_simp [ne_of_gt hw, ne_of_gt hr]
    <;> ring
  rw [eqn,show 4 / width m = 2 * (2 / width m) by simp only [div_eq_mul_inv]; ring]
  have h := mul_le_mul_of_nonneg_left loss hr.le
  linarith only [h,hlen,tiles]

noncomputable def lower (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2)
    (price m (returnOne m)) (slope m (returnOne m))

open SuperpermutationLowerBound.ChainReturns in
theorem at17 : lower 5 = 377929702570987 := by
  have hR : returnOne 5 = 30 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,price,slope,rate,width,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(326043321956314284/247099:ℚ)⌉₊ =
      1319484586973 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

open SuperpermutationLowerBound.ChainReturns in
theorem at20 : lower 6 = 2560989430180535813 := by
  have hR : returnOne 6 = 19 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,price,slope,rate,width,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(27243515042461605362738/4228835:ℚ)⌉₊ =
      6442321595063796 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

open SuperpermutationLowerBound.ChainReturns in
theorem at29 : lower 9 = 9157569217692330040707275487611 := by
  have hR : returnOne 9 = 187 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,price,slope,rate,width,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(157326867678310144212525436107651508/14408701:ℚ)⌉₊ =
      10918879340914225662155487585 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem gain3005
    (case29 : ∀ w : Almanac.Word 29, Almanac.IsSuperpermutation 29 w → lower 9 ≤ w.length)
    (n : ℕ) (hn : 15 ≤ n) (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    (GeneralThree.secondBound n:ℚ) + floorGain (n-1) ≤ (w.length:ℚ) := by
  by_cases he : n = 29
  · subst n
    refine le_trans ?_ (Nat.cast_le (α:=ℚ) |>.mpr (case29 w hw))
    rw [show GeneralThree.secondBound 29 = MixedStrips.TwoSided.mixedBound 9 from rfl,
      Cross.previous29, at29]
    norm_num [floorGain, Nat.factorial]
  · exact (Cross.away n hn he).trans (Nat.cast_le.mpr (Cross.all_words n w hw))

end Gap
end Cross

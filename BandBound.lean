import BandCollision

/-! Single-gap transfer to arbitrary words. This uses the same final-tile
accounting as GapBound and the larger price allowance 5 + 2/m. -/
namespace Cross.Band
open Cross.Gap (bar bar_cells)
open SuperpermutationLowerBound.Refinement.ChainReturns
open Strip (cut actual_cut nine)
open _root_.ChainReturns MixedStrips MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000


def rate (m R : ℕ) : ℚ := (R:ℚ) - 1 - 1 / width m
def price (m R : ℕ) : ℚ := (onePeriod m:ℚ) + (5 + 2 / width m) / (2 * rate m R)
def slope (m R : ℕ) : ℚ := 2 * oneMean m - 1 / rate m R

theorem transfer (m R : ℕ) (L len q z : ℚ)
    (hm : 3 ≤ m) (hr : 0 < rate m R)
    (cap : width m * len + L ≤ width m * (((R:ℚ)-1)*(L+1)+3))
    (tiles : q ≤ 2*len) (loss : z ≤ oneMean m*q - L + (m:ℚ)^2) :
    2*z ≤ 2*price m R + slope m R*(q-1) := by
  have hw : 0 < width m := by unfold width; exact_mod_cast (show 0 < m by omega)
  have hlen : len ≤ rate m R*(L+1) + 3 + 1/width m := by
    apply le_of_mul_le_mul_left _ hw
    have idn : width m * (rate m R*(L+1) + 3 + 1/width m) =
        width m * (((R:ℚ)-1)*(L+1)+3) - L := by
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
      2*rate m R*(oneMean m*q + (m:ℚ)^2 + 1) - q + 6 + 2/width m := by
    unfold price slope
    rw [hbase]
    field_simp [ne_of_gt hw, ne_of_gt hr]
    <;> ring
  rw [eqn,show 2 / width m = 2 * (1 / width m) by simp only [div_eq_mul_inv]; ring]
  have h := mul_le_mul_of_nonneg_left loss hr.le
  linarith only [h,hlen,tiles]

noncomputable def lower (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2)
    (price m (returnOne m)) (slope m (returnOne m))


theorem rate_ge (m R : ℕ) (hm : 3 ≤ m) (hR : 9 ≤ R) : 7 ≤ rate m R := by
  have hr : (9:ℚ) ≤ R := by exact_mod_cast hR
  have hq : 1 ≤ width m := by unfold width; exact_mod_cast (show 1 ≤ m by omega)
  have h := (div_le_one (show (0:ℚ)<width m by linarith)).2 hq
  unfold rate
  linarith

theorem admissible (m R : ℕ) (hm : 3 ≤ m) (hR : 9 ≤ R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1) (price m R) (slope m R) := by
  have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
  have hd := rate_ge m R hm hR
  have hpD : 0<rate m R := by linarith
  have hdi : 1 / rate m R ≤ 1/7 := (div_le_iff₀ hpD).2 (by linarith)
  have hwidth : 1 ≤ width m := by unfold width; linarith
  have hw : 0 < width m := by linarith
  have htwo : 2/width m ≤ 2 := (div_le_iff₀ hw).2 (by linarith)
  have hnum : 0 ≤ 5 + 2/width m := by positivity
  have hpin : (5 + 2/width m)/(2*rate m R) ≤ 9/14 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*rate m R)).2
    linarith
  have hp0 : 0 ≤ (5 + 2/width m)/(2*rate m R) := div_nonneg hnum (by positivity)
  have hmi : (0:ℚ) ≤ (m:ℚ)*((m:ℚ)-3) := mul_nonneg (by linarith) (by linarith)
  have hpP : 0 ≤ price m R := by unfold price; exact add_nonneg (Nat.cast_nonneg _) hp0
  have hpPT : price m R ≤ slope m R := by
    simp only [price,slope,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hpT : 0<slope m R := by unfold slope oneMean; nlinarith
  refine ⟨by omega,hpP,hpPT,hpT,?_⟩
  have hs : (6:ℚ) ≤ ((3*m+1:ℕ):ℚ)-4 := by push_cast; linarith
  have ht := mul_le_mul_of_nonneg_left hs (le_of_lt hpT)
  have hcmp : 4*price m R+6 ≤ 6*slope m R := by
    simp only [price,slope,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  linarith


def Certified (m : ℕ) : Prop := ∃ p, 1 ≤ p ∧ p+7 ≤ returnOne m ∧
  ∃ n, ∀ x ≤ 3*m+1, agree m p n x

theorem chain_sum {a m R k : ℕ} (hm : 3 ≤ m) (hm5 : 5 ≤ m) (hR : 9 ≤ R)
    (hk : 1 ≤ k) (hkR : k+7 ≤ R)
    {ls d : List ℕ} (H : RealizesChains a ls d)
    (hbound : ∀ x ∈ ls, x ≤ onePeriod m - 1)
    (hsucc : OneSuccessors m ls) (hne : ls ≠ [])
    (hE : ¬ CellFactor a (repeatedCells (eff (onePeriod m-1) (m-1)) R) d)
    (hAA : ¬ CellFactor a (patternAA (onePeriod m-1) (m-1) R) d)
    (hra : ¬ CellFactor a (chunkCells (bar (effChunk m) (aChunk m) (R-1) [aChunk m] m)) d)
    (hrb : ¬ CellFactor a (chunkCells (solo (effChunk m) (bChunk m) k)) d) :
    2*(ls.sum : ℚ) ≤ 2*price m R + slope m R*((ls.length : ℚ)-1) := by
  let cs := greedyChunks m ls
  let xs := cs.dropLast
  have hcs : cs ≠ [] := greedyChunks_ne_nil m hne
  let last := cs.getLast hcs
  have hvalid := greedy_one_valid m ls hbound hsucc
  have hi : ∀ x∈xs, OneInterior m x := fun x hx => hvalid.interior x hx
  have hexE : ¬ Packing.Factor (List.replicate (R-1+1) (effChunk m)) xs := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]
    intro hf
    apply hE
    simpa only [effCells] using interior_factor H hne (by simp; omega) hf
  have hexAA : ¬ Packing.Factor ([effChunk m] ++ [aChunk m] ++
      List.replicate (R-1) (effChunk m) ++ [aChunk m]) xs := by
    intro hf
    apply hAA
    simpa only [chunkCells_append,effCells,eCells,aCells,patternAA,strip] using
      interior_factor H hne (by simp) hf
  have hua : ¬ Packing.Factor (bar (effChunk m) (aChunk m) (R-1) [aChunk m] m) xs := by
    intro hf
    apply hra
    exact interior_factor H hne (by cases m <;> simp [bar]) hf
  have hub : ¬ Packing.Factor (solo (effChunk m) (bChunk m) k) xs := by
    intro hf
    apply hrb
    exact interior_factor H hne (by simp [solo]) hf
  have rules : Rules (effChunk m) (aChunk m) (bChunk m) (charge m) m (R-1) k xs := by
    refine ⟨hm5,by omega,hk,charge_eff m hm,
      fun x hx => charge_pos m hm x (hi x hx),
      fun x hx => charge_unit m hm x (hi x hx),hexE,?_,hua,hub⟩
    simpa [List.append_assoc] using hexAA
  have hc' := cap rules
  rw [Nat.cast_sub (by omega : 1≤R),Nat.cast_one] at hc'
  have htiles : xs.map Chunk.tile ++ [last.tile] = greedyTiles m ls := by
    rw [← greedyChunks_tiles]
    change xs.map Chunk.tile ++ [last.tile] = cs.map Chunk.tile
    rw [← List.dropLast_concat_getLast hcs]
    simp [xs,last]
  have hsize : ∀ tile ∈ xs.map Chunk.tile ++ [last.tile], tile.chains ≤ 2 := by
    rw [htiles]
    intro tile ht
    rcases greedyTiles_sizes m ls tile ht with h | h <;> omega
  have hcount := tile_count_le_twice_length _ hsize
  simp only [List.length_append,List.length_map,List.length_singleton] at hcount
  rw [htiles,greedyTiles_chainCount] at hcount

  have hh : (ls.length:ℚ) ≤ 2*((xs.length:ℚ)+1) := by exact_mod_cast hcount
  have hlast := oneFinal_loss m hm last (hvalid.last hcs)
  have hloss := tile_loss_sum (oneMean m) (xs.map Chunk.tile ++ [last.tile])
  rw [htiles,greedyTiles_chainCount,greedyTiles_chainLength] at hloss
  rw [← htiles] at hloss
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hloss
  rw [← sum_charge_cast m hm xs hi] at hloss
  have htotal : (ls.sum : ℚ) ≤ oneMean m*(ls.length : ℚ)-(xs.map (charge m)).sum+(m:ℚ)^2 := by
    linarith
  exact transfer m R _ _ _ _ hm (by linarith [rate_ge m R hm hR]) hc' hh htotal


theorem actual_packing (m : ℕ) (hm9 : 9 ≤ m) (cert : Certified m) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2) (by omega)
      (price m (returnOne m)) (slope m (returnOne m)) := by
  have hm5 : 5 ≤ m := by omega
  obtain ⟨k,hk,hkR,hs⟩ := cert
  have hm : 3 ≤ m := by omega
  intro p hp seg
  have hn : 7 ≤ 3*m+1 := by omega
  have hret := actual_segment_returnAvoidance hn seg
  have hmod : (3*m+1) % 3 = 1 := by omega
  have hdiv : (3*m+1) / 3 = m := by omega
  have hbasic : BasicCellAvoidance (3*m+1-2) (onePeriod m) seg.deficitString :=
    by simpa only [period_onePeriod] using hret.basic
  have hlocal : ResidueOneAvoidance (3*m+1-2) m seg.deficitString :=
    by simpa only [hdiv] using hret.residueOne hmod
  have hR := nine m hm
  have hpE : ¬ CellFactor (3*m+1-2)
      (repeatedCells (eff (onePeriod m-1) (m-1)) (returnOne m)) seg.deficitString := by
    unfold eff
    apply actual_periodic_pair_avoidance (3*m+1) hn p hp seg
    · have hb : 2 ≤ onePeriod m := by unfold onePeriod; nlinarith
      omega
    · omega
    · omega
    · exact SuperpermutationLowerBound.Refinement.ChainReturns.efficientOne_completed_pair_return m hm hn
  have ⟨ha,hb⟩ := actual_two_sided_exclusions m hm (by omega) seg
  have hAA : ¬ CellFactor (3*m+1-2)
      (patternAA (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using ha
  have hua : ¬ CellFactor (3*m+1-2)
      (chunkCells (bar (effChunk m) (aChunk m) (returnOne m-1) [aChunk m] m)) seg.deficitString := by
    rw [bar_cells,aCells]
    exact Cross.trimA m hm5 hn seg
  have hub := avoid m k hm9 hn hk hs seg
  change ChainPacking (3*m+1-2) (price m (returnOne m))
    (slope m (returnOne m)) seg.deficitString
  intro gaps hg before after hd
  let ls := chainLengths (3*m+1-2) gaps
  have hreal : RealizesChains (3*m+1-2) ls seg.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hsum : 2*(ls.sum : ℚ) ≤ 2*price m (returnOne m) +
      slope m (returnOne m)*((ls.length : ℚ)-1) := by
    by_cases hlen : 2 ≤ ls.length
    · have hper : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
      exact chain_sum hm hm5 hR hk hkR hreal (chain_bound_of_basic hper hreal hpos hbasic hlen)
        (oneSuccessors_of_avoidance hreal hpos hlocal) hne hpE hAA hua hub
    · have hlen1 : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x:ℚ) ≤ onePeriod m := by exact_mod_cast hb

      have posD : 0 < rate m (returnOne m) := by linarith [rate_ge m _ hm hR]
      have hw : 0 < width m := by unfold width; exact_mod_cast (show 0 < m by omega)
      have hcorr : 0 ≤ (5 + 2/width m)/(2*rate m (returnOne m)) := by positivity
      simp only [hx,List.sum_singleton,List.length_singleton,Nat.cast_one,sub_self,mul_zero,add_zero]
      unfold price
      linarith
  dsimp [ls] at hsum
  rw [chainLengths_sum,chainLengths_length] at hsum
  push_cast at hsum
  simpa only [show 3*m+1-2-2=3*m-3 by omega,show 3*m-1-2=3*m-3 by omega,add_sub_cancel_right] using hsum


theorem word_lower (m : ℕ) (hm : 9 ≤ m) (hc : Certified m)
    (w : Almanac.Word (3*m+2)) (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    lower m ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [show 3*m+2-1=3*m+1 by omega] using admissible m (returnOne m) (by omega) (nine m (by omega))
  · exact actual_packing m hm hc
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩



private theorem bez {a b : ℕ} (u v : ℕ) (h : u*a = v*b+1) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one,← Nat.dvd_one]
  have ha := (Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_left a u)
  have hb := (Nat.gcd_dvd_right a b).trans (Nat.dvd_mul_left b v)
  rw [h] at ha
  exact (Nat.dvd_add_iff_right hb).mpr ha

theorem certified9 (t : ℕ) : Certified (12*t+9) := by
  refine ⟨154*t^2+199*t+61,by omega,?_,true,family9 t⟩
  have hg : (14*t+11).Coprime (22*t+17) :=
    bez (77*t+65) (7*(7*t+6)) (by ring)
  rw [show 12*t+9=6*(2*t+1)+3 by ring,returnOne_residue_3,
    show 7*(2*t+1)+4=14*t+11 by ring,show 11*(2*t+1)+6=22*t+17 by ring,hg.lcm_eq_mul]
  nlinarith

theorem certified11even (t : ℕ) : Certified (24*t+11) := by
  refine ⟨308*t^2+295*t+70,by omega,?_,false,family11even t⟩
  have hg : (28*t+13).Coprime (44*t+21) :=
    (bez (7*(21*t+10)) (11*(21*t+10)+3) (a:=44*t+21) (b:=28*t+13) (by ring)).symm
  rw [show 24*t+11=6*(4*t+1)+5 by ring,returnOne_residue_5,
    show 7*(4*t+1)+6=28*t+13 by ring,show 11*(4*t+1)+10=44*t+21 by ring,hg.lcm_eq_mul]
  nlinarith

theorem certified11odd (t : ℕ) : Certified (24*t+23) := by
  refine ⟨924*t^2+1799*t+875,by omega,?_,false,family11odd t⟩
  have hg : (28*t+27).Coprime (44*t+43) :=
    (bez (7*(7*t+7)) (11*(7*t+7)+1) (a:=44*t+43) (b:=28*t+27) (by ring)).symm
  rw [show 24*t+23=6*(4*t+3)+5 by ring,returnOne_residue_5,
    show 7*(4*t+3)+6=28*t+27 by ring,show 11*(4*t+3)+10=44*t+43 by ring,hg.lcm_eq_mul]
  nlinarith

def active (m : ℕ) : Prop := m%12=9 ∨ m%12=11

theorem certified (m : ℕ) (ha : active m) : Certified m := by
  unfold active at ha
  rcases (show m=12*(m/12)+9 ∨ m=24*(m/24)+11 ∨ m=24*(m/24)+23 by omega) with h | h | h
  · rw [h]; exact certified9 (m/12)
  · rw [h]; exact certified11even (m/24)
  · rw [h]; exact certified11odd (m/24)

theorem family_word (m : ℕ) (ha : active m)
    (w : Almanac.Word (3*m+2)) (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    lower m ≤ w.length :=
  word_lower m (by unfold active at ha; omega) (certified m ha) w hw

end Cross.Band
#print axioms Cross.Band.family_word

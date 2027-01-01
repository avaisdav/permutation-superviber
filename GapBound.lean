import GapLedger
/-! Draft VII. Follow CrossBound for the greedy decomposition and the
packing-to-word transfer. The price, cap and final two bans are new. -/
namespace Cross.Gap
open Strip (cut actual_cut nine)
open _root_.ChainReturns MixedStrips MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem bar_cells (m R k : ℕ) (x : Chunk) (t : List Chunk) :
    chunkCells (bar (effChunk m) x (R-1) t k) =
      repeatedCells (chunkCells [x] ++ repeatedCells (eff (onePeriod m-1) (m-1)) (R-2)) k ++
      chunkCells t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : bar (effChunk m) x (R-1) t (k+1) =
        [x] ++ (List.replicate (R-2) (effChunk m) ++ bar (effChunk m) x (R-1) t k) := by
      simp [bar,Nat.sub_sub]
    rw [he,chunkCells_append,chunkCells_append,effCells,ih]
    simp only [repeatedCells,List.append_assoc]

theorem rate_ge (m R : ℕ) (hm : 3 ≤ m) (hR : 9 ≤ R) : 7 ≤ rate m R := by
  have hr : (9:ℚ) ≤ R := by exact_mod_cast hR
  have hq : 1 ≤ width m := by unfold width; linarith [Nat.cast_nonneg (α:=ℚ) m]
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
  have hfour : 4/width m ≤ 4 := (div_le_iff₀ hw).2 (by linarith)
  have hnum : 0 ≤ 5 - 4/width m := by linarith
  have hpin : (5 - 4/width m)/(2*rate m R) ≤ 9/14 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*rate m R)).2
    linarith [show 0 ≤ 4/width m by positivity]
  have hp0 : 0 ≤ (5 - 4/width m)/(2*rate m R) := div_nonneg hnum (by positivity)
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

theorem chain_sum {a m R : ℕ} (hm : 3 ≤ m) (hm5 : 5 ≤ m) (hR : 9 ≤ R)
    {ls d : List ℕ} (H : RealizesChains a ls d)
    (hbound : ∀ x ∈ ls, x ≤ onePeriod m - 1)
    (hsucc : OneSuccessors m ls) (hne : ls ≠ [])
    (hE : ¬ CellFactor a (repeatedCells (eff (onePeriod m-1) (m-1)) R) d)
    (hB : ¬ CellFactor a (patternRight (onePeriod m-1) (m-1) R) d)
    (hAA : ¬ CellFactor a (patternAA (onePeriod m-1) (m-1) R) d)
    (hBA : ¬ CellFactor a (patternBA (onePeriod m-1) (m-1) R) d)
    (hc : ¬ CellFactor a (cut (onePeriod m-1) (m-1) R ++ eff (onePeriod m-1) (m-1)) d)
    (hra : ¬ CellFactor a (chunkCells (bar (effChunk m) (aChunk m) (R-1) [aChunk m] m)) d)
    (hrb : ¬ CellFactor a (chunkCells (bar (effChunk m) (bChunk m) (R-1) [bChunk m,effChunk m] 3)) d) :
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
  have hexB : ¬ Packing.Factor (List.replicate (R-1) (effChunk m) ++ [bChunk m] ++ [effChunk m]) xs := by
    intro hf
    apply hB
    simpa only [chunkCells_append,effCells,bCells,eCells,patternRight,strip] using
      interior_factor H hne (by simp) hf
  have hexAA : ¬ Packing.Factor ([effChunk m] ++ [aChunk m] ++
      List.replicate (R-1) (effChunk m) ++ [aChunk m]) xs := by
    intro hf
    apply hAA
    simpa only [chunkCells_append,effCells,eCells,aCells,patternAA,strip] using
      interior_factor H hne (by simp) hf
  have hexBA : ¬ Packing.Factor ([bChunk m] ++ List.replicate (R-1) (effChunk m) ++
      [aChunk m]) xs := by
    intro hf
    apply hBA
    simpa only [chunkCells_append,effCells,bCells,aCells,patternBA,strip] using
      interior_factor H hne (by simp) hf

  have hcut : ¬ Packing.Factor ([aChunk m] ++ List.replicate (R-1-1) (effChunk m) ++
      [bChunk m] ++ [effChunk m]) xs := by
    intro hf
    apply hc
    simpa only [chunkCells_append,effCells,eCells,aCells,bCells,cut,Nat.sub_sub,
      show 1+1=2 by decide] using interior_factor H hne (by simp) hf
  have hua : ¬ Packing.Factor (bar (effChunk m) (aChunk m) (R-1) [aChunk m] m) xs := by
    intro hf
    apply hra
    exact interior_factor H hne (by cases m <;> simp [bar]) hf
  have hub : ¬ Packing.Factor (bar (effChunk m) (bChunk m) (R-1) [bChunk m,effChunk m] 3) xs := by
    intro hf
    apply hrb
    exact interior_factor H hne (by simp [bar]) hf
  have rules : Rules (effChunk m) (aChunk m) (bChunk m) (charge m) m (R-1) xs := by
    refine ⟨hm5,by omega,charge_eff m hm,
      fun x hx => charge_pos m hm x (hi x hx),
      fun x hx => charge_unit m hm x (hi x hx),hexE,?_,?_,?_,?_,hua,hub⟩
    · simpa [List.append_assoc] using hexB
    · simpa [List.append_assoc] using hexAA
    · simpa [List.append_assoc] using hexBA
    · simpa [List.append_assoc] using hcut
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
  exact transfer m R _ _ _ _ (by linarith [rate_ge m R hm hR]) hc' hh htotal

theorem actual_packing (m : ℕ) (hm5 : 5 ≤ m) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2) (by omega)
      (price m (returnOne m)) (slope m (returnOne m)) := by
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
  have ⟨hpB,_⟩ := MixedStrips.actual_mixed_exclusions m hm (by omega) seg
  have ⟨ha,hb⟩ := actual_two_sided_exclusions m hm (by omega) seg
  have hpB' : ¬ CellFactor (3*m+1-2)
      (patternRight (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using hpB
  have hAA : ¬ CellFactor (3*m+1-2)
      (patternAA (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using ha
  have hBA : ¬ CellFactor (3*m+1-2)
      (patternBA (onePeriod m-1) (m-1) (returnOne m)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using hb

  have hcut : ¬ CellFactor (3*m+1-2)
      (cut (onePeriod m-1) (m-1) (returnOne m) ++ eff (onePeriod m-1) (m-1)) seg.deficitString := by
    simpa only [show 3*m+1-2=3*m-1 by omega] using actual_cut m hm (by omega) seg
  have hua : ¬ CellFactor (3*m+1-2)
      (chunkCells (bar (effChunk m) (aChunk m) (returnOne m-1) [aChunk m] m)) seg.deficitString := by
    rw [bar_cells,aCells]
    exact Cross.trimA m hm5 hn seg
  have hub : ¬ CellFactor (3*m+1-2)
      (chunkCells (bar (effChunk m) (bChunk m) (returnOne m-1) [bChunk m,effChunk m] 3)) seg.deficitString := by
    rw [bar_cells,show [bChunk m,effChunk m] = [bChunk m] ++ [effChunk m] from rfl,
      chunkCells_append,bCells,eCells,← List.append_assoc]
    exact Cross.trimBE m hm5 hn seg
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
      exact chain_sum hm hm5 hR hreal (chain_bound_of_basic hper hreal hpos hbasic hlen)
        (oneSuccessors_of_avoidance hreal hpos hlocal) hne hpE hpB' hAA hBA hcut hua hub
    · have hlen1 : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x:ℚ) ≤ onePeriod m := by exact_mod_cast hb

      have posD : 0 < rate m (returnOne m) := by linarith [rate_ge m _ hm hR]
      have hw : 1 ≤ width m := by unfold width; linarith [Nat.cast_nonneg (α:=ℚ) m]
      have h4 : 4/width m ≤ 4 := (div_le_iff₀ (by linarith : 0 < width m)).2 (by linarith)
      have hcorr : 0 ≤ (5 - 4/width m)/(2*rate m (returnOne m)) :=
        div_nonneg (by linarith) (by positivity)
      simp only [hx,List.sum_singleton,List.length_singleton,Nat.cast_one,sub_self,mul_zero,add_zero]
      unfold price
      linarith
  dsimp [ls] at hsum
  rw [chainLengths_sum,chainLengths_length] at hsum
  push_cast at hsum
  simpa only [show 3*m+1-2-2=3*m-3 by omega,show 3*m-1-2=3*m-3 by omega,add_sub_cancel_right] using hsum

theorem word_lower (m : ℕ) (hm : 5 ≤ m)
    (w : Almanac.Word (3*m+2)) (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    lower m ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [show 3*m+2-1=3*m+1 by omega] using admissible m (returnOne m) (by omega) (nine m (by omega))
  · exact actual_packing m hm
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

theorem integer_word (n : ℕ) (hn : 15 ≤ n)
    (w : Almanac.Word n) (hw : Almanac.IsSuperpermutation n w) :
    GeneralThree.secondBound n + ⌈3005*Cross.scale (n-1)⌉₊ ≤ w.length := by
  have h := gain3005 (word_lower 9 (by decide)) n hn w hw
  have he : Cross.floorGain (n-1) = 3005*Cross.scale (n-1) := mul_div_assoc _ _ _
  rw [he] at h
  have hn' : GeneralThree.secondBound n ≤ w.length :=
    (Superviber.strict n hn).le.trans (Superviber.all_words n w hw)
  have hc : ⌈3005*Cross.scale (n-1)⌉₊ ≤ w.length-GeneralThree.secondBound n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn']
    linarith only [h]
  omega

end Cross.Gap
#print axioms Cross.Gap.word_lower
#print axioms Cross.Gap.integer_word

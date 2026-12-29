import StripReturn
import TwoSidedFinish
/-!
Word-level transfer for the shorter denominator. The greedy decomposition
and end cases are adapted from TwoSidedTransfer and TwoSidedFinish. The new
input consists of the cut exclusion and two near-full strip exclusions.
-/
namespace Strip
open _root_.ChainReturns MixedStrips MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 1600000

theorem chain_sum {a m R : ℕ} (hm : 3 ≤ m) (hR : 9 ≤ R)
    {ls d : List ℕ} (H : RealizesChains a ls d)
    (hbound : ∀ x ∈ ls, x ≤ onePeriod m - 1)
    (hsucc : OneSuccessors m ls) (hne : ls ≠ [])
    (hE : ¬ CellFactor a (repeatedCells (eff (onePeriod m-1) (m-1)) R) d)
    (hB : ¬ CellFactor a (patternRight (onePeriod m-1) (m-1) R) d)
    (hAA : ¬ CellFactor a (patternAA (onePeriod m-1) (m-1) R) d)
    (hBA : ¬ CellFactor a (patternBA (onePeriod m-1) (m-1) R) d)
    (hc : ¬ CellFactor a (cut (onePeriod m-1) (m-1) R ++ eff (onePeriod m-1) (m-1)) d)
    (hra : ¬ CellFactor a (chunkCells (run m R (onePeriod m) (aChunk m))) d)
    (hrb : ¬ CellFactor a (chunkCells (run m R (3*m) (bChunk m))) d) :
    2*(ls.sum : ℚ) ≤ 2*P m R + T m R*((ls.length : ℚ)-1) := by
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

  have hper : 0 < onePeriod m := by unfold onePeriod; positivity
  have hcut : ¬ Packing.Factor ([aChunk m] ++ List.replicate (R-1-1) (effChunk m) ++
      [bChunk m] ++ [effChunk m]) xs := by
    intro hf
    apply hc
    simpa only [chunkCells_append,effCells,eCells,aCells,bCells,cut,Nat.sub_sub,
      show 1+1=2 by decide] using interior_factor H hne (by simp) hf
  have hua : ¬ Packing.Factor (run m R (onePeriod m) (aChunk m)) xs := by
    intro hf
    exact hra (interior_factor H hne (run_pos _ _ _ _ hper) hf)
  have hub : ¬ Packing.Factor (run m R (3*m) (bChunk m)) xs := by
    intro hf
    exact hrb (interior_factor H hne (run_pos _ _ _ _ (by omega)) hf)
  have hc' := ledger (effChunk m) (aChunk m) (bChunk m) (charge m) xs
    (R-1) (onePeriod m) (3*m) (by omega) hper (by omega) (charge_eff m hm)
    (fun x hx => charge_pos m hm x (hi x hx))
    (fun x hx => charge_unit m hm x (hi x hx)) hexE hexB hexAA hexBA hcut hua hub
  have hD : ((↑(R-1:ℕ):ℚ)-1/((onePeriod m:ℚ)+(↑(3*m:ℕ):ℚ))) = D m R := by
    unfold D Q
    rw [Nat.cast_sub (by omega : 1≤R),Nat.cast_one,Nat.cast_add]
  rw [hD] at hc'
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

  have hq : (ls.length:ℚ) ≤ 2*D m R*((↑(xs.map (charge m)).sum:ℚ)+1)+10 := by
    have hh : (ls.length:ℚ) ≤ 2*((xs.length:ℚ)+1) := by exact_mod_cast hcount
    linarith only [hh,hc']
  have hlast := oneFinal_loss m hm last (hvalid.last hcs)
  have hloss := tile_loss_sum (oneMean m) (xs.map Chunk.tile ++ [last.tile])
  rw [htiles,greedyTiles_chainCount,greedyTiles_chainLength] at hloss
  rw [← htiles] at hloss
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hloss
  rw [← sum_charge_cast m hm xs hi] at hloss
  have htotal : (ls.sum : ℚ) ≤ oneMean m*(ls.length : ℚ)-(xs.map (charge m)).sum+(m:ℚ)^2 := by
    linarith
  exact pay m R _ _ _ hm hR hq htotal

theorem actual_packing (m : ℕ) (hm : 3 ≤ m) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2) (by omega)
      (P m (returnOne m)) (T m (returnOne m)) := by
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
  have hper' : 0 < onePeriod m := by unfold onePeriod; positivity
  have hua := run_avoid m hn seg _ hper' _ (retA m hm hn)
  have hub := run_avoid m hn seg (3*m) (by omega) _ (retB m hm hn)
  change ChainPacking (3*m+1-2) (P m (returnOne m))
    (T m (returnOne m)) seg.deficitString
  intro gaps hg before after hd
  let ls := chainLengths (3*m+1-2) gaps
  have hreal : RealizesChains (3*m+1-2) ls seg.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hsum : 2*(ls.sum : ℚ) ≤ 2*P m (returnOne m) +
      T m (returnOne m)*((ls.length : ℚ)-1) := by
    by_cases hlen : 2 ≤ ls.length
    · have hper : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
      exact chain_sum hm hR hreal (chain_bound_of_basic hper hreal hpos hbasic hlen)
        (oneSuccessors_of_avoidance hreal hpos hlocal) hne hpE hpB' hAA hBA hcut hua hub
    · have hlen1 : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x:ℚ) ≤ onePeriod m := by exact_mod_cast hb

      have posD : 0 < D m (returnOne m) := by linarith [Dge m _ hm hR]
      have hcorr : 0 ≤ 9/(2*D m (returnOne m)) := by positivity
      simp only [hx,List.sum_singleton,List.length_singleton,Nat.cast_one,sub_self,mul_zero,add_zero]
      unfold P
      linarith
  dsimp [ls] at hsum
  rw [chainLengths_sum,chainLengths_length] at hsum
  push_cast at hsum
  simpa only [show 3*m+1-2-2=3*m-3 by omega,show 3*m-1-2=3*m-3 by omega,add_sub_cancel_right] using hsum

noncomputable def lower (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2)
    (P m (returnOne m)) (T m (returnOne m))

theorem word_lower (m : ℕ) (hm : 3 ≤ m)
    (w : Almanac.Word (3*m+2)) (hw : Almanac.IsSuperpermutation (3*m+2) w) :
    lower m ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [show 3*m+2-1=3*m+1 by omega] using admissible m (returnOne m) hm (nine m hm)
  · exact actual_packing m hm
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

end Strip
#print axioms Strip.word_lower

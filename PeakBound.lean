import PeakReturn
/-!
From the charged-chunk count to a bound on arbitrary words. The segment
reduction and the one-chain case adapt DirectedPacking.lean. The underlying
graph and transfer theorems are imported unchanged.
-/
namespace Peak
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking (priceP priceT score)
set_option maxHeartbeats 1200000

theorem last_score (m : ℕ) (hm : 4 ≤ m) (x : Chunk) (h : TwoFinal m x) :
    -((m:ℚ)+3) ≤ score m x := by
  have hv : 3 ≤ twoThreshold m := by unfold twoThreshold; nlinarith
  have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
  have hh := twoMean_max m (by omega)
  have ht := twoMean_threshold m (by omega)
  cases x with
  | single a =>
    change a ≤ twoMax m at h
    have ha : (a:ℚ) ≤ twoMax m := by exact_mod_cast h
    simp [score,Chunk.tile,Tile.loss]
    linarith
  | pair a b =>
    change a ≤ twoMax m ∧ b ≤ twoThreshold m-1 at h
    have ha : (a:ℚ)+b+1 ≤ (twoMax m:ℚ)+twoThreshold m := by
      exact_mod_cast (show a+b+1 ≤ twoMax m+twoThreshold m by omega)
    simp [score,Chunk.tile,Tile.loss]
    linarith

theorem sum_bound (m : ℕ) (hm : 4 ≤ m)
    (r : ℕ) (hr : 0 < r) (hret : step m hm ^ r = 1)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    (hbound : ∀ x ∈ ls, x ≤ twoMax m)
    (hsucc : TwoSuccessors m ls) (hne : ls ≠ []) :
    2 * (ls.sum : ℚ) ≤ 2 * P m + T m r * ((ls.length : ℚ)-1) := by
  let cs := greedyChunks (twoThreshold m) ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
  let fin := cs.getLast hcs
  have hsplit : cs = cs.dropLast ++ [fin] := (List.dropLast_concat_getLast hcs).symm
  have hvalid := greedy_two_valid m ls hbound hsucc
  have hflatten : (cs.map Chunk.chains).flatten = ls := greedyChunks_flatten _ _
  have hf : ((cs.dropLast ++ [fin]).map Chunk.chains).flatten = ls := by
    rw [← hsplit]; exact hflatten
  have htotal := total m hm cs.dropLast hvalid.interior (actual_edges m hm segment H hf)
  have hlast := last_score m hm fin (hvalid.last hcs)
  have heval := DirectedPacking.score_sum m cs
  rw [hflatten] at heval
  have happ : (cs.map (score m)).sum =
      (cs.dropLast.map (score m)).sum + score m fin := by
    conv_lhs => rw [hsplit]
    simp
  rw [happ] at heval
  obtain ⟨h1,h2,_⟩ := fee_bounds m hm
  have hz := actual_short m hm r hr hret segment H hf
  have hc := shortZeroRuns_length_loss (cs.dropLast.map (mark m))
    (show 0 ≤ fee m by linarith) (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      unfold mark; split <;> simp) hz
  rw [List.length_map] at hc
  have hsz : (ls.length:ℚ) ≤ 2 * ((cs.dropLast.length:ℚ)+1) := by
    have h := size_le cs
    rw [hflatten] at h
    have he : cs.length = cs.dropLast.length+1 := by
      conv_lhs => rw [hsplit]
      simp
    rw [he] at h
    exact_mod_cast h
  have hdis := (discount_range m r hm hr).1
  have hg : discount m r * (ls.length:ℚ) ≤ (cs.dropLast.map (mark m)).sum + fee m := by
    have ha := mul_le_mul_of_nonneg_left hsz (show 0 ≤ fee m by linarith)
    unfold discount
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [ha,hc]
  unfold P T priceP
  unfold priceT at *
  linarith only [htotal,hlast,heval,hg,hdis,h2]


open SuperpermutationLowerBound in
theorem actual_packing (m : ℕ) (hm : 4 ≤ m)
    (r : ℕ) (hr : 0 < r) (hret : step m hm ^ r = 1) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (P m) (T m r) := by
  intro path hP segment
  change ChainPacking (3*m+2-2) (P m) (T m r) segment.deficitString
  have hn : 7 ≤ 3*m+2 := by omega
  have hold := actual_segment_returnAvoidance hn segment
  have hmod : (3*m+2) % 3 = 2 := by omega
  have hdiv : (3*m+2) / 3 = m := by omega
  have hperiod : period (3*m+2) = twoMax m + 1 := by
    simp [period, hmod, hdiv, twoMax]
    ring
  have hbasic : BasicCellAvoidance (3*m+2-2) (twoMax m+1)
      segment.deficitString := by simpa only [hperiod] using hold.basic
  have hlocal : ResidueTwoAvoidance (3*m+2-2) (twoThreshold m)
      segment.deficitString := by simpa [hdiv, twoThreshold] using hold.residueTwo hmod
  intro gaps hg before after hd
  let ls := chainLengths (3*m+2-2) gaps
  have hreal : RealizesChains (3*m+2-2) ls segment.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hs : 2 * (ls.sum : ℚ) ≤ 2 * P m + T m r * ((ls.length : ℚ)-1) := by
    by_cases hl : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by omega : 1 ≤ twoMax m+1) hreal hpos hbasic hl
      simp only [Nat.add_sub_cancel] at hb
      exact sum_bound m hm r hr hret segment hreal hb
        (twoSuccessors_of_avoidance (by omega) hreal hpos hlocal) hne
    · have hlen : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x : ℚ) ≤ (twoMax m : ℚ) + 1 := by exact_mod_cast hb
      rw [hx]
      simp only [List.sum_singleton, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.cast_one, sub_self, mul_zero, add_zero]
      dsimp [P, priceP]
      have hh := twoMean_max m (by omega)
      linarith
  dsimp [ls] at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  simpa only [show 3*m+2-2-2 = 3*m-2 by omega, add_sub_cancel_right] using hs


theorem admissible (m : ℕ) (hm : 4 ≤ m) (r : ℕ) (hr : 0 < r) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (P m) (T m r) := by
  have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
  have hv : ((twoThreshold m : ℕ) : ℚ) = 2*(m:ℚ)*(m+1) := by simp [twoThreshold]
  have hmean := twoMean_threshold m (by omega)
  have ha := (discount_range m r hm hr).2
  have hh : (0:ℚ) ≤ (m:ℚ) * ((m:ℚ)-4) := mul_nonneg (by linarith) (by linarith)
  have hp : 1 ≤ P m := by unfold P priceP; nlinarith
  have hpt : P m ≤ T m r := by unfold T P priceT priceP; nlinarith
  have ht : 0 < T m r := by linarith
  refine ⟨by omega, by linarith, hpt, ht, ?_⟩
  have hscale : (10:ℚ) ≤ ((3*m+2 : ℕ):ℚ)-4 := by push_cast; linarith
  have hmult := mul_le_mul_of_nonneg_left hscale ht.le
  linarith

open SuperpermutationLowerBound.ChainReturns in
theorem word_of_return (m : ℕ) (hm : 4 ≤ m)
    (r : ℕ) (hr : 0 < r) (hret : step m hm ^ r = 1)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    bound (3*m+2+1) (P m) (T m r) ≤ w.length := by
  apply word_bound_of_actualPacking (by omega)
  · simpa only [Nat.add_sub_cancel] using admissible m hm r hr
  · exact actual_packing m hm r hr hret
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

noncomputable def lower (m : ℕ) (hm : 4 ≤ m) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (P m) (T m (periodA m hm))

theorem word_lower (m : ℕ) (hm : 4 ≤ m)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    lower m hm ≤ w.length :=
  word_of_return m hm _ (orderOf_pos (step m hm)) (pow_orderOf_eq_one _) w hw

end Peak
#print axioms Peak.word_lower


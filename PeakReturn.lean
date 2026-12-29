import Peak
/-!
For alphabet size 3m+3 the only uncharged pair has its own return.
Use the actual permutation order, or any certified positive return time.
-/
namespace Peak
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking (priceP priceT score)
set_option maxHeartbeats 1200000

def step (m : ℕ) (hm : 4 ≤ m) : Equiv.Perm (Fin (3*m+2+1)) :=
  let H := cellRho (3*m+2) (by omega)
  let G := cellG (3*m+2) (by omega)
  H * G ^ (twoThreshold m-2) * H * G ^ (twoMax m-1)

noncomputable def periodA (m : ℕ) (hm : 4 ≤ m) : ℕ := orderOf (step m hm)

theorem actual_edges (m : ℕ) (hm : 4 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    {cs : List Chunk} {fin : Chunk} (hf : ((cs ++ [fin]).map Chunk.chains).flatten = ls) :
    Edges m cs := by
  intro pre a b post he hr
  by_contra h
  have hv : m+5 ≤ twoThreshold m := by unfold twoThreshold; nlinarith
  obtain ⟨u,hu⟩ : ∃ u, a.chains = u ++ [lastLen a] := by
    cases a with
    | single x => exact ⟨[],rfl⟩
    | pair x y => exact ⟨[x],rfl⟩
  obtain ⟨y, hby, hy⟩ : ∃ y, b.chains = [twoMax m,y] ∧ m+2 ≤ y := by
    rcases hr with hr|hr
    · exact ⟨twoThreshold m-2, by rw [hr]; rfl, by omega⟩
    · exact ⟨twoThreshold m-3, by rw [hr]; rfl, by omega⟩
  apply actual_directed_chain_triple m (by omega) segment H
    (pre := (pre.map Chunk.chains).flatten ++ u)
    (post := ((post ++ [fin]).map Chunk.chains).flatten)
    (show m+2 ≤ lastLen a by omega) hy
  rw [← hf,he]
  simp [hu,hby,List.append_assoc]

/-- The trailing chunk supplies the terminal boundary for the periodic factor.
This uses the factor extraction of pairs.PaidOne and pairs.CompletedFactors. -/
theorem actual_short (m : ℕ) (hm : 4 ≤ m)
    (r : ℕ) (hr : 0 < r) (hret : step m hm ^ r = 1)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    {cs : List Chunk} {fin : Chunk} (hf : ((cs ++ [fin]).map Chunk.chains).flatten = ls) :
    ShortZeroRuns r (cs.map (mark m)) := by
  have hv : 3 ≤ twoThreshold m := by unfold twoThreshold; nlinarith
  have hb : 2 ≤ twoMax m := by unfold twoMax; nlinarith
  have avoid := actual_periodic_pair_avoidance (3*m+2) (by omega) p hp segment
    (twoMax m-1) (twoThreshold m-2) r (by omega) (by omega) hr hret
  apply shortZeroRuns_of_map
  intro before middle after he hz
  have hmid : middle = List.replicate middle.length (A m) := by
    apply List.eq_replicate_of_mem
    intro x hx
    have h := hz x hx
    unfold mark at h
    split at h
    · assumption
    · linarith [(fee_bounds m hm).1]
  by_contra h
  let rest := List.replicate (middle.length-r) (A m) ++ after ++ [fin]
  have hrep : List.replicate middle.length (A m) =
      List.replicate r (A m) ++ List.replicate (middle.length-r) (A m) := by
    rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
  have eq : cs ++ [fin] = before ++ List.replicate r (A m) ++ rest := by
    rw [he,hmid,hrep]
    simp only [rest,List.append_assoc]
  exact avoid (H _ (repeated_pair_factor_of_chunks hf (twoMax m-1)
    (twoThreshold m-2) r hr (show rest ≠ [] by simp [rest]) eq))

theorem size_le (cs : List Chunk) :
    (cs.map Chunk.chains).flatten.length ≤ 2*cs.length := by
  induction cs with
  | nil => simp
  | cons a xs ih => simp only [List.length_flatten,List.map_map] at ih; cases a <;> simp [Chunk.chains] <;> omega

def discount (m r : ℕ) : ℚ := fee m / (2*r)
def P (m : ℕ) : ℚ := priceP m + 3/2
def T (m r : ℕ) : ℚ := priceT m - discount m r

theorem discount_range (m r : ℕ) (hm : 4 ≤ m) (hr : 0 < r) :
    0 < discount m r ∧ discount m r ≤ 1 := by
  obtain ⟨ha,hb,_⟩ := fee_bounds m hm
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  unfold discount
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩


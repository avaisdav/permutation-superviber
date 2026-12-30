import CrossFrame

/-! Excluding m+1 consecutive regular A blocks by an internal return. -/
namespace Cross
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
open MixedStrips Strip

theorem avoidA (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
    {hk : 7 ≤ 3*m+2} {p : OverlapPath (3*m+2)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m+1-2) (chunkCells (run m (returnOne m) (m+1) (aChunk m)))
      seg.deficitString := by
  rw [run_cells,aCells,cycle_rotate]
  obtain ⟨x,r,j,y,q,l,hx,hy,hr,hq,hj,hl,hit⟩ := alignment m hm hn
  apply collision _ hn seg (band m) (pathA m) (arc m) x r j y q l _ _ hr hq hj hl hit
  · have he : pathA m = arc m ++ (band m ++ repeatedCells (arc m ++ band m) (m-1)) := by
      unfold pathA
      conv => lhs; arg 2; rw [show m=m-1+1 by omega]
      rw [repeatedCells,List.append_assoc]
    rw [he]
    apply pair_start
    omega
  · simpa [arc,leftUnit] using pair_start (onePeriod m-1-1) (m-1) y (by omega) []

end Cross
#print axioms Cross.avoidA

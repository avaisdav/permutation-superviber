import StripCycles
import StripCollision
import StripPrice
/-!
Turn the two symbolic cycle computations into forbidden factors in an
actual segment. All repeated chunks used here have an outgoing boundary.
-/
namespace Strip
open _root_.ChainReturns MixedStrips MixedStrips.Packing
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 1400000

def run (m R r : ℕ) (x : Chunk) :=
  emitAll (effChunk m) (List.replicate r (unit (R-1) x))

theorem run_pos (m R r : ℕ) (x : Chunk) (hr : 0 < r) : run m R r x ≠ [] := by
  cases r with
  | zero => omega
  | succ r => simp [run,List.replicate_succ,emitAll,emit,unit]

theorem run_cells (m R r : ℕ) (x : Chunk) :
    chunkCells (run m R r x) =
      repeatedCells (repeatedCells (eff (onePeriod m-1) (m-1)) (R-2) ++ chunkCells [x]) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have he : run m R (r+1) x =
        (List.replicate (R-2) (effChunk m) ++ [x]) ++ run m R r x := by
      simp [run,emitAll,List.replicate_succ,emit,unit,List.append_assoc,Nat.sub_sub]
    rw [he,chunkCells_append,chunkCells_append,effCells,ih,repeatedCells]

theorem pred_two {K : Type} [Group K] (f : K) (R : ℕ) (hr : 2 ≤ R)
    (he : f^R = 1) : f^(R-2) = (f^2)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_add,Nat.sub_add_cancel hr,he]

section
variable (m : ℕ) (hm : 3 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "H" => cellRho (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
local notation "N" => cellNormalization (3*m+1) hn
local notation "R" => returnOne m
local notation "b" => (onePeriod m-1)
local notation "c" => (m-1)
include hm

theorem lastG : G^b = G⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  have hpos : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
  rw [← pow_succ,Nat.sub_add_cancel hpos,onePeriod]
  exact cellG_return_residue1 m hn

theorem near : N (repeatedCells (eff b c) (R-2)) = (F^2)⁻¹ := by
  have hb : 1 ≤ b := by unfold onePeriod; have := Nat.mul_le_mul hm (show 3 ≤ 2*m+1 by omega); omega
  rw [repeatedCells_normalization,eff,completedPair_normalization _ _ _ _ hb (by omega),
    lastG m hm hn]
  exact pred_two F R (by linarith [nine m hm]) (efficientOne_return m hm hn)

theorem retA : N (chunkCells (run m R (onePeriod m) (aChunk m))) = 1 := by
  have hb : 2 ≤ b := by unfold onePeriod; have := Nat.mul_le_mul hm (show 3 ≤ 2*m+1 by omega); omega
  rw [run_cells,aCells,repeatedCells_normalization,cellNormalization_append,near m hm hn,
    leftUnit,completedPair_normalization _ _ _ _ (by omega) (by omega),
    norm_unit_left G H b c (by omega),lastG m hm hn]
  change (F * G⁻¹ * (F^2)⁻¹)^onePeriod m = 1
  have hx : F * G⁻¹ * (F^2)⁻¹ = F * (F*G)⁻¹ * F⁻¹ := by group
  rw [hx,conj_pow,inv_pow,closeA m hm hn]
  simp

theorem retB : N (chunkCells (run m R (3*m) (bChunk m))) = 1 := by
  have hb : 1 ≤ b := by unfold onePeriod; have := Nat.mul_le_mul hm (show 3 ≤ 2*m+1 by omega); omega
  rw [run_cells,bCells,repeatedCells_normalization,cellNormalization_append,near m hm hn,
    rightUnit,completedPair_normalization _ _ _ _ hb (by omega),
    norm_unit_right G H b c (by omega),lastG m hm hn]
  change (H*G⁻¹*H⁻¹*F*(F^2)⁻¹)^(3*m) = 1
  have hx : H*G⁻¹*H⁻¹*F*(F^2)⁻¹ = (F*(H*G*H⁻¹))⁻¹ := by group
  rw [hx,inv_pow,closeB m hm hn]
  simp

end

theorem run_avoid (m : ℕ) (hn : 7 ≤ 3*m+1)
    {hk : 7 ≤ 3*m+2} {p : OverlapPath (3*m+2)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp)
    (r : ℕ) (hr : 0 < r) (x : Chunk)
    (he : cellNormalization (3*m+1) hn (chunkCells (run m (returnOne m) r x)) = 1) :
    ¬ CellFactor (3*m+1-2) (chunkCells (run m (returnOne m) r x)) seg.deficitString := by
  apply actual_identity_cell_avoidance _ hn p hp seg _ _ he
  rw [run_cells]
  apply repeatedCells_ne_nil _ hr
  cases x <;> simp [chunkCells,Chunk.chains,completedChains,completedChain]

end Strip
#print axioms Strip.retA
#print axioms Strip.retB

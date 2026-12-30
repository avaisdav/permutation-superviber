import CrossFrame
import CrossBase
/-!
B blocks return to a previously occupied slot after their fourth gap,
as soon as the next long chain starts.
-/
namespace Cross
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
open MixedStrips Strip
set_option maxHeartbeats 2000000

def arcB (m : ℕ) := rightUnit (onePeriod m-1) (m-1)
def pathB (m : ℕ) := repeatedCells (arcB m ++ band m) 3 ++ arcB m

section
variable (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
local notation "H" => cellRho (3*m+1) hn
local notation "K" => (H*G*H⁻¹)
local notation "N" => cellNormalization (3*m+1) hn
local notation "V" => Fin (3*m+1+1)
variable (hcoord : ∀ i : ℕ, i ≤ 3*m+1 → four m (cellUValue (3*m+1) i) = efficientOneValue m (efficientOneValue m (jump (3*m+1) (cellUValue (3*m+1) (dest (3*m+1) i)))))
include hm

theorem normB : (N (pathB m))⁻¹ = (F^2)⁻¹ * (F*K)^4 := by
  have hb : 2 ≤ onePeriod m-1 := by
    have h : 3 ≤ onePeriod m := by unfold onePeriod; nlinarith
    omega
  have h : N (arcB m) = K⁻¹*F := by
    unfold arcB rightUnit
    rw [completedPair_normalization _ _ _ _ (by omega) (by omega),
      norm_unit_right G H (onePeriod m-1) (m-1) (by omega),
      Strip.lastG m (by omega) hn]
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    rfl
  rw [pathB,cellNormalization_append,repeatedCells_normalization,
    cellNormalization_append,h,band,Strip.near m (by omega) hn]
  simp only [pow_succ,pow_zero,one_mul]
  group

include hcoord
theorem portB (i : V) :
    ((F*K)^4) (port _ hn 0 0 i) =
    (F^2) (((G^(2*m-2))⁻¹) (port _ hn (3*m-6) 0 i)) := by
  have hv (j : V) : ((F*K) j).val = bMap m j.val := by
    rw [Equiv.Perm.mul_apply,efficientOnePermutation,efficientOne_apply_val m (by omega) hn]
    simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,cellRho_apply_val,
      cellG_apply_val,cellRho_symm_apply_val]
    exact valB m _ (by omega) j.isLt
  have hz (j : V) : (((F*K)^4) j).val = four m j.val := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]
    unfold four
    change ((F*K) ((F*K) ((F*K) ((F*K) j)))).val = _
    rw [hv,hv,hv,hv]
  have hf (j : V) : (F j).val = efficientOneValue m j.val :=
    efficientOne_apply_val m (by omega) hn j
  apply Fin.ext
  rw [hz,sq,Equiv.Perm.mul_apply,hf,hf,jump_val m hm hn]
  unfold port
  simp only [cellU_apply_val,rotate_zero,dest_index m _ hm]
  exact hcoord i.val (by omega)

theorem alignB :
    Match (3*m+1) hn (pathB m) (2*m-2) (3*m-6) 0 0 0 0 := by
  intro i
  rw [normB m hm hn,pow_zero,inv_one,mul_one,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,portB m hm hn hcoord]
  simp only [Equiv.Perm.inv_def,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

include hn in
theorem avoidB {hk : 7 ≤ 3*m+2} {p : OverlapPath (3*m+2)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m+1-2) (chunkCells (run m (returnOne m) 5 (bChunk m)))
      seg.deficitString := by
  rw [run_cells,bCells]
  have hb : 2*m+3 ≤ onePeriod m := by unfold onePeriod; nlinarith
  have he : repeatedCells (band m ++ arcB m) 5 =
      band m ++ pathB m ++ (band m ++ arcB m) := by
    simp [pathB,repeatedCells,List.append_assoc]
  change ¬ CellFactor (3*m+1-2) (repeatedCells (band m ++ arcB m) 5) seg.deficitString
  rw [he]
  apply collision _ hn seg _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (alignB m hm hn hcoord)
  · have hh : pathB m = arcB m ++ (band m ++ repeatedCells (arcB m ++ band m) 2 ++ arcB m) := by
      simp [pathB,repeatedCells,List.append_assoc]
    rw [hh]
    apply pair_start
    omega
  · have hR := nine m (by omega)
    unfold band
    rw [show returnOne m-2 = returnOne m-3+1 by omega,repeatedCells,List.append_assoc]
    apply pair_start
    omega

end
end Cross
#print axioms Cross.avoidB

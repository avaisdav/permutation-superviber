import BandSeeds
import BandLedger

/-! The coordinate identity gives two actual positive-row collisions.
All exponents in the middle are evaluated in the forward convention. -/
namespace Cross.Band
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.PermutationVertex
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
open MixedStrips
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

def untwist (s i : ℕ) := if i=s then 3 else if i=3 then 2 else if i=2 then s else i

theorem short_val (m i : ℕ) (hm : 9 ≤ m) (hi : i ≤ 3*m+1) :
    cellRhoValue (3*m+1) (cellGInverseValue (3*m+1)
      (cellRhoInverseValue (3*m+1) (f m i))) = shortB m i := by
  grind (splits := 200) [cellRhoValue,cellGInverseValue,cellRhoInverseValue,efficientOneValue,shortB]

theorem coordinate9 (m i : ℕ) (hm : 9 ≤ m) (hi : i ≤ 3*m+1) :
    cellHalfOneValue (3*m+1) (cellHalfOneValue (3*m+1) (middle m true i)) =
      untwist (3*m+1) (cellHalfOneValue (3*m+1) (cellGInverseValue (3*m+1) i)) := by
  grind (splits := 250) [middle,cellHalfOneValue,cellGInverseValue,untwist]

theorem coordinate11 (m i : ℕ) (hm : 9 ≤ m) (hi : i ≤ 3*m+1) :
    cellHalfOneValue (3*m+1) (cellGValue (3*m+1) (middle m false i)) = i := by
  grind (splits := 120) [middle,cellHalfOneValue,cellGValue]

theorem slot9 (s i : ℕ) (hs : 28 ≤ s) (hi : i < s+1) :
    untwist s (cellUValue s (prefixRotateIndex (s+1) (s-1) 2 i)) =
      cellGValue s (cellUValue s (prefixRotateIndex (s+1) (s-1) (s-4)
        (prefixRotateIndex (s+1) s 2 i))) := by
  rw [rotate_once _ _ _ _ (by omega),rotate_once _ _ (s-4) _ (by omega),
      rotate_once _ _ _ _ (by omega)]
  grind (splits := 140) [untwist,cellUValue,cellGValue]

def stretch (m p : ℕ) := repeatedCells (eff (onePeriod m-1) (m-1)) p
def between (m p : ℕ) := stretch m p ++ (arcB m ++ stretch m p)

section
variable (m p : ℕ) (hm : 9 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
local notation "H" => cellRho (3*m+1) hn
local notation "K" => (H*G*H⁻¹)
local notation "N" => cellNormalization (3*m+1) hn
local notation "V" => Fin (3*m+1+1)
include hm

theorem norm_solo : N (between m p) = F^p * ((K⁻¹*F) * F^p) := by
  have hb : 2 ≤ onePeriod m-1 := by
    have h : 3 ≤ onePeriod m := by unfold onePeriod; nlinarith
    omega
  have h : N (arcB m) = K⁻¹*F := by
    unfold arcB rightUnit
    rw [completedPair_normalization _ _ _ _ (by omega) (by omega),
      norm_unit_right G H (onePeriod m-1) (m-1) (by omega),
      Strip.lastG m (by omega) hn]
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    all_goals rfl
  have he : N (stretch m p) = F^p := by
    rw [stretch,repeatedCells_normalization,eff,
      completedPair_normalization _ _ _ _ (by omega) (by omega),Strip.lastG m (by omega) hn]
    all_goals rfl
  simp only [between,cellNormalization_append,h,he,mul_assoc]

theorem evaluate (n : Bool) (hc : ∀ x ≤ 3*m+1, agree m p n x) (i : V) :
    (N (between m p) i).val = middle m n i.val := by
  have hc' (j : V) : ((K⁻¹*F) j).val = shortB m j.val := by
    have hf : (F j).val = efficientOneValue m j.val :=
      efficientOne_apply_val m (by omega) hn j
    rw [mul_inv_rev,mul_inv_rev,inv_inv,Equiv.Perm.mul_apply]
    simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,cellRho_apply_val,
      cellG_symm_apply_val,cellRho_symm_apply_val,hf]
    exact short_val m _ hm (by omega)
  rw [norm_solo m p hm hn,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    efficientOne_power_val m (by omega) hn,hc',efficientOne_power_val m (by omega) hn]
  exact hc i.val (by omega)

theorem align11 (hc : ∀ x ≤ 3*m+1, agree m p false x) :
    Match (3*m+1) hn (between m p) (2*m*m-1) 0 0 0 0 0 := by
  have he : G^(2*m*m-1) = N (between m p) := by
    apply Equiv.ext
    intro i
    apply (G^(m+1)).injective
    rw [← Equiv.Perm.mul_apply,← pow_add,
        show m+1+(2*m*m-1) = m*(2*m+1) by nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ 2*m*m)],
        cellG_return_residue1 m hn,Equiv.Perm.one_apply,pow_succ,Equiv.Perm.mul_apply]
    apply Fin.ext
    rw [cellG_pow_residueOne_val m (by omega),cellG_apply_val,evaluate m p hm hn false hc]
    exact (coordinate11 m _ hm (by omega)).symm
  intro i
  rw [he,pow_zero,inv_one,mul_one,mul_inv_cancel,Equiv.Perm.one_apply]

theorem align9 (hc : ∀ x ≤ 3*m+1, agree m p true x) :
    Match (3*m+1) hn (between m p) (m-1) 2 0 (2*m-1) (3*m+1-4) 2 := by
  have he (i : V) : ((G^(2*m)) (N (between m p) i)).val =
      untwist (3*m+1) (((G^(m-1)) i).val) := by
    rw [show 2*m=m+m by omega,pow_add,Equiv.Perm.mul_apply,
      cellG_pow_residueOne_val m (by omega),cellG_pow_residueOne_val m (by omega),
      evaluate m p hm hn true hc,cellG_pow_pred_residueOne_val m (by omega)]
    exact coordinate9 m _ hm (by omega)
  intro i
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  simp only [Equiv.Perm.inv_def]
  rw [← Equiv.eq_symm_apply,Equiv.symm_apply_eq]
  apply (G^(2*m)).injective
  apply Fin.ext
  rw [he,Equiv.apply_symm_apply]
  have hleft (z : V) : (G^(2*m)) ((G^(2*m-1)).symm z) = G z := by
    calc
      _ = (G * G^(2*m-1)) ((G^(2*m-1)).symm z) := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤2*m)]
      _ = _ := by rw [Equiv.Perm.mul_apply,Equiv.apply_symm_apply]
  rw [hleft,cellG_apply_val]
  unfold port
  simp only [cellU_apply_val,rotate_zero]
  exact (slot9 (3*m+1) i.val (by omega) i.isLt).symm

include hn in
theorem avoid (hp : 1 ≤ p) (hc : ∃ n, ∀ x ≤ 3*m+1, agree m p n x)
    {hk : 7 ≤ 3*m+2} {path : OverlapPath (3*m+2)} {align : IsBlockAligned path}
    (seg : BlockAlignedLightSegment hk path align) :
    ¬ CellFactor (3*m+1-2) (chunkCells (solo (effChunk m) (bChunk m) p)) seg.deficitString := by
  let z := eff (onePeriod m-1) (m-1)
  have he : chunkCells (solo (effChunk m) (bChunk m) p) = between m p ++ z := by
    have hrep : List.replicate (p+1) (effChunk m) =
        List.replicate p (effChunk m) ++ [effChunk m] := by
      rw [List.replicate_add]
      all_goals rfl
    unfold solo
    rw [hrep]
    change chunkCells (List.replicate p (effChunk m) ++ ([bChunk m] ++
      (List.replicate p (effChunk m) ++ [effChunk m]))) = _
    simp only [chunkCells_append,bCells,effCells,eCells,between,stretch,arcB,z,List.append_assoc]
  rw [he]
  have hb : 2*m*m+2 ≤ onePeriod m := by unfold onePeriod; nlinarith
  have first (x : ℕ) (hx : x+2 ≤ onePeriod m-1) : starts x (between m p) := by
    have hs : stretch m p = z ++ stretch m (p-1) := by
      unfold stretch
      conv => lhs; arg 2; rw [show p=p-1+1 by omega]
      rw [repeatedCells]
    unfold between
    rw [hs,List.append_assoc]
    exact pair_start (onePeriod m-1) (m-1) x hx _
  have last (y : ℕ) (hy : y+2 ≤ onePeriod m-1) : starts y z := by
    simpa [z,eff] using pair_start (onePeriod m-1) (m-1) y hy []
  obtain ⟨n,h⟩ := hc
  cases n
  · exact collision _ hn seg [] (between m p) z (2*m*m-1) 0 0 0 0 0
      (first _ (by omega)) (last _ (by omega)) (by omega) (by omega) (by omega)
      (by omega) (align11 m p hm hn h)
  · have hmul : m ≤ m*m := by nlinarith
    exact collision _ hn seg [] (between m p) z (m-1) 2 0 (2*m-1) (3*m+1-4) 2
      (first _ (by omega)) (last _ (by omega)) (by omega) (by omega) (by omega)
      (by omega) (align9 m p hm hn h)

end
end Cross.Band
#print axioms Cross.Band.avoid

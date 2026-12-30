import CrossSlots

/-! Transfer a collision inside two long chains to an actual forbidden factor. -/
namespace Cross
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.PermutationVertex
open MixedStrips
set_option maxHeartbeats 1600000

/-- Row r+1, slot j inside a full cell. -/
def port (s : ℕ) (hs : 7 ≤ s) (r j : ℕ) (i : Fin (s+1)) : Fin (s+1) :=
  cellU s hs ⟨prefixRotateIndex (s+1) (s-1) r (prefixRotateIndex (s+1) s j i),
    prefixRotateIndex_lt (by omega) (prefixRotateIndex_lt (by omega) i.isLt)⟩

def starts (x : ℕ) (w : List Bool) : Prop :=
  ∃ t, w = List.replicate x false ++ false :: t

theorem pair_start (b c x : ℕ) (hx : x+2 ≤ b) (tail : List Bool) :
    starts x (completedPair b c ++ tail) := by
  refine ⟨List.replicate (b-2-x) false ++ [true] ++ completedChain c ++ tail,?_⟩
  unfold completedPair completedChain
  rw [show b-1=x+(b-2-x+1) by omega,List.replicate_add,List.replicate_succ]
  simp [List.append_assoc]

def Match (s : ℕ) (hs : 7 ≤ s) (mid : List Bool) (x r j y q l : ℕ) : Prop :=
  ∀ i : Fin (s+1),
  ((cellG s hs)^x * (cellNormalization s hs mid)⁻¹ * ((cellG s hs)^y)⁻¹)
    (port s hs q l i) = port s hs r j i

theorem collision (s : ℕ) (hs : 7 ≤ s)
    {hk : 7 ≤ s+1} {p : OverlapPath (s+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp)
    (pre mid tail : List Bool) (x r j y q l : ℕ)
    (h1 : starts x mid) (h2 : starts y tail)
    (hr : r+4 ≤ s) (hq : q+4 ≤ s) (hj : j < s) (hl : l < s)
    (hit : Match s hs mid x r j y q l) :
    ¬ CellFactor (s-2) (pre ++ mid ++ tail) seg.deficitString := by
  obtain ⟨v,rfl⟩ : ∃ v, s=v+7 := ⟨s-7,by omega⟩
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  let u := pre ++ List.replicate x false
  let w := pre ++ mid ++ List.replicate y false
  have hu : pre ++ mid ++ tail = u ++ false :: (a ++ tail) := by
    simp [u,ha,List.append_assoc]
  have hw : pre ++ mid ++ tail = w ++ false :: b := by
    simp [w,hb,List.append_assoc]
  rw [show v+7-2=v+5 by omega]
  apply exclusion (v:=v) seg _ u w false false _ _ hu hw (r+1) (q+1) j l
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  · unfold w u
    rw [ha]
    simp only [cellWord_append,cellWord_cons,List.length_append,cellDigits,List.length_cons,
      Bool.false_eq_true,ite_false,List.length_replicate]
    omega
  · intro i
    have hz := hit i
    simp only [Equiv.Perm.mul_apply] at hz
    change ((SlotDetector.norm u)⁻¹) (port (v+7) _ r j i) = ((SlotDetector.norm w)⁻¹) (port (v+7) _ q l i)
    rw [← hz]
    unfold u w SlotDetector.norm
    simp only [cellNormalization_append,cellNormalization_replicate_false,mul_inv_rev,
      Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply]

theorem cycle_rotate (N A : List Bool) (k : ℕ) :
    repeatedCells (N ++ A) (k+1) = N ++ repeatedCells (A ++ N) k ++ A := by
  induction k with
  | zero => simp [repeatedCells]
  | succ k ih =>
    rw [repeatedCells,ih]
    simp [repeatedCells,List.append_assoc]

end Cross
#print axioms Cross.collision

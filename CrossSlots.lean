import CrossPower
/-! Equality of two actual slots after transposing a pair of labels. -/
namespace Cross
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.PermutationVertex
open MixedStrips
set_option maxHeartbeats 2600000

theorem slot_value (s k i : ℕ) (hk : 2 ≤ k) (hs : 3*k+6 ≤ s) (hi : i<s+1) :
    swapN (3*k+2) (3*k+3)
      (cellUValue s (prefixRotateIndex (s+1) (s-1) (3*k+2) i)) =
    swapN s (3*k+3)
      (cellUValue s (prefixRotateIndex (s+1) (s-1) (3*k)
        (prefixRotateIndex (s+1) s 2 i))) := by
  rw [rotate_once _ _ _ _ (by omega),rotate_once _ _ 2 _ (by omega),
      rotate_once _ _ (3*k) _ (by omega)]
  grind (splits := 100) [swapN,cellUValue]

theorem slot_eq (v k : ℕ) (hk : 2 ≤ k) (hs : 3*k+6 ≤ v+7) (i : Fin (v+8)) :
    swapN (3*k+2) (3*k+3) (index (3*k+2+1) 0 i).val =
    swapN (v+7) (3*k+3) (index (3*k+1) 2 i).val := by
  change swapN (3*k+2) (3*k+3)
      (cellUValue (v+7) (prefixRotateIndex (v+8) (v+6) (3*k+2)
        (prefixRotateIndex (v+8) (v+7) 0 i.val))) = _
  rw [rotate_zero]
  exact slot_value (v+7) k i.val hk hs i.isLt

section
variable (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "J" => tau m hn
local notation "V" => Fin (3*m+1+1)
local notation "U" => (⟨1,by omega⟩ : V)
local notation "W" => (⟨3,by omega⟩ : V)

def flipAt (x : ℕ) := G^(x+1) * J * (G^(x+1))⁻¹

theorem flip_val (x : ℕ) (i : V) :
    (flipAt m hn x i).val =
    swapN ((G^(x+1)) U).val ((G^(x+1)) W).val i.val := by
  rw [← swap_val]
  apply congrArg Fin.val
  unfold flipAt tau
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,
      Equiv.swap_apply_def,Equiv.swap_apply_def]
  have hu : (G^(x+1)).symm i = U ↔ i = (G^(x+1)) U := Equiv.symm_apply_eq _
  have hw : (G^(x+1)).symm i = W ↔ i = (G^(x+1)) W := Equiv.symm_apply_eq _
  simp only [hu,hw]
  split_ifs <;> simp only [Equiv.apply_symm_apply]

include hm
theorem walkA (k : ℕ) (hk : k ≤ 2*m+1) : ((G^k) U).val = ReturnCycle.a1 m k := by
  let w : ℕ → V := fun i => ⟨ReturnCycle.a1 m i,by
    have := ReturnCycle.a1_le m i (by omega); omega⟩
  have hw : w 0 = U := by apply Fin.ext; simp [w,ReturnCycle.a1]
  have h := ReturnCycle.pow_walk G w (2*m+1)
    (fun i hi => Fin.ext (ReturnCycle.a1_step m i (by omega) hi)) k hk
  rw [hw] at h
  exact congrArg Fin.val h

theorem walkB (k : ℕ) (hk : k < m) : ((G^k) W).val = 3*k+3 := by
  let w : ℕ → V := fun i => ⟨ReturnCycle.b1 m i,by
    have := ReturnCycle.b1_le m i (by omega); omega⟩
  have hw : w 0 = W := by apply Fin.ext; simp [w,ReturnCycle.b1,show 0<m by omega]
  have h := ReturnCycle.pow_walk G w m
    (fun i hi => Fin.ext (ReturnCycle.b1_step m i (by omega) hi)) k (by omega)
  rw [hw] at h
  rw [h]
  simp [w,ReturnCycle.b1,hk]

theorem small_flip (k : ℕ) (hp : 2 ≤ k) (hk : k < m) (i : V) :
    (flipAt m hn (k-1) i).val = swapN (3*k+2) (3*k+3) i.val := by
  rw [flip_val m hm hn,Nat.sub_add_cancel (by omega : 1 ≤ k),walkA m hm hn k (by omega),
      walkB m hm hn k hk]
  simp [ReturnCycle.a1,show k≠0 by omega,hk]

theorem far_flip (k y : ℕ) (hk : k < m) (hy : (2*m+1) ∣ y+2)
    (hy' : ∃ j, y+1 = k+m*j) (i : V) :
    (flipAt m hn y i).val = swapN (3*m+1) (3*k+3) i.val := by
  have ha : ((G^(y+2)) U) = U := by
    have h := cellG_pow_fix_walk (3*m+1) hn (ReturnCycle.a1 m) (2*m+1) (y+2)
      (fun j => ReturnCycle.a1_le m j (by omega))
      (fun j hj => ReturnCycle.a1_step m j (by omega) hj)
      (ReturnCycle.a1_closed m (by omega)) hy 0 (by omega)
    simpa [ReturnCycle.a1] using h
  have hu : ((G^(y+1)) U).val = 3*m+1 := by
    have hz : (G^(y+1)) U = G⁻¹ U := by
      apply (G).injective
      rw [← Equiv.Perm.mul_apply,← pow_succ',ha,Equiv.Perm.inv_def,Equiv.apply_symm_apply]
    rw [hz,Equiv.Perm.inv_def,cellG_symm_apply_val]
    simp [cellGInverseValue]
  obtain ⟨j,hj⟩ := hy'
  have hw : ((G^(y+1)) W).val = 3*k+3 := by
    have hb : (G^(m*j)) W = W := by
      have h := cellG_pow_fix_walk (3*m+1) hn (ReturnCycle.b1 m) m (m*j)
        (fun l => ReturnCycle.b1_le m l (by omega))
        (fun l hl => ReturnCycle.b1_step m l (by omega) hl)
        (ReturnCycle.b1_closed m (by omega)) (dvd_mul_right _ _) 0 (by omega)
      simpa [ReturnCycle.b1,show 0<m by omega] using h
    rw [hj,pow_add,Equiv.Perm.mul_apply,hb,walkB m hm hn k hk]
  rw [flip_val m hm hn,hu,hw]

end
end Cross
#print axioms Cross.far_flip
#print axioms Cross.slot_eq

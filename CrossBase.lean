import CrossHit

/-! A four-step identity for the second regular block. -/
namespace Cross
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.PermutationVertex
open MixedStrips Strip
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

def liftG (s i : ℕ) : ℕ := if i%3=0 then i else cellGValue s i
def jump (s i : ℕ) := cellGValue s (cellGValue s (liftG s i))

theorem half_double (m i : ℕ) (hm : 5 ≤ m) (hi : i ≤ 3*m+1) :
    cellHalfOneValue (3*m+1) (cellHalfOneValue (3*m+1) (liftG (3*m+1) i)) = i := by
  grind (splits := 75) [cellHalfOneValue,liftG,cellGValue]

theorem jump_val (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1) (i : Fin (3*m+1+1)) :
    (((cellG (3*m+1) hn)^(2*m-2))⁻¹ i).val = jump (3*m+1) i.val := by
  let G := cellG (3*m+1) hn
  let j : Fin (3*m+1+1) := if i.val%3=0 then i else G i
  have hj : j.val = liftG (3*m+1) i.val := by
    unfold j liftG G
    split <;> rfl
  have h : (G^(2*m)) j = i := by
    rw [show 2*m=m+m by omega,pow_add,Equiv.Perm.mul_apply]
    apply Fin.ext
    unfold G
    rw [cellG_pow_residueOne_val m (by omega),cellG_pow_residueOne_val m (by omega),hj]
    exact half_double m i.val hm (by omega)
  have he : (G^(2*m-2))⁻¹ i = (G^2) j := by
    apply (G^(2*m-2)).injective
    rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply,← Equiv.Perm.mul_apply,← pow_add,
      Nat.sub_add_cancel (by omega : 2 ≤ 2*m),h]
  change ((G^(2*m-2))⁻¹ i).val = _
  rw [he,sq,Equiv.Perm.mul_apply]
  unfold G
  rw [cellG_apply_val,cellG_apply_val,hj]
  rfl

def four (m i : ℕ) := bMap m (bMap m (bMap m (bMap m i)))

def dest (s i : ℕ) := if i < 6 then i+(s-7) else if i<s-1 then i-6 else i

theorem dest_index (m i : ℕ) (hm : 5 ≤ m) :
    prefixRotateIndex (3*m+1+1) (3*m+1-1) (3*m-6) i = dest (3*m+1) i := by
  rw [rotate_once _ _ _ _ (by omega)]
  unfold dest
  split_ifs <;> omega

end Cross

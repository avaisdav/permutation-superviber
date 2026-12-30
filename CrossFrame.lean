import CrossHit

/-! The orbit of a nearly full A block, viewed from the start of its gap. -/
namespace Cross
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open _root_.ChainReturns SuperpermutationBounds.ChainReturns
open MixedStrips
set_option maxHeartbeats 2000000

def band (m : ℕ) := repeatedCells (eff (onePeriod m-1) (m-1)) (returnOne m-2)
def arc (m : ℕ) := leftUnit (onePeriod m-1) (m-1)
def pathA (m : ℕ) := repeatedCells (arc m ++ band m) m

section
variable (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
local notation "H" => cellRho (3*m+1) hn
local notation "J" => tau m hn
local notation "V" => Fin (3*m+1+1)
local notation "N" => cellNormalization (3*m+1) hn
include hm

theorem normA : (N (pathA m))⁻¹ = G * (J * G^(m*m) * J) * G⁻¹ := by
  have hb : 2 ≤ onePeriod m-1 := by
    have h : 3 ≤ onePeriod m := by unfold onePeriod; nlinarith
    omega
  have h : N (arc m ++ band m) = (G*(F*G)*G⁻¹)⁻¹ := by
    unfold band arc leftUnit
    rw [cellNormalization_append,Strip.near m (by omega) hn,
      completedPair_normalization _ _ _ _ (by omega) (by omega),
      norm_unit_left G H (onePeriod m-1) (m-1) (by omega),
      Strip.lastG m (by omega) hn]
    change (F^2)⁻¹*(F*G⁻¹) = _
    group
  rw [pathA,repeatedCells_normalization,h,inv_pow,inv_inv,conj_pow,powerA m hm hn]

theorem frame (x y : ℕ) (he : G^(x+1) * G^(m*m) = G^(y+1)) :
    G^x * (N (pathA m))⁻¹ * (G^y)⁻¹ = flipAt m hn x * flipAt m hn y := by
  have hz : G^(m*m) = (G^(x+1))⁻¹ * G^(y+1) := (eq_inv_mul_iff_mul_eq).mpr he
  rw [normA m hm hn,hz]
  unfold flipAt
  rw [pow_succ,pow_succ]
  group

theorem match_of (x r j y q l : ℕ) (he : G^(x+1) * G^(m*m) = G^(y+1))
    (hh : ∀ i : V, flipAt m hn x (port _ hn r j i) = flipAt m hn y (port _ hn q l i)) :
    Match (3*m+1) hn (pathA m) x r j y q l := by
  intro i
  rw [frame m hm hn x y he,Equiv.Perm.mul_apply,← hh]
  have hinv : (flipAt m hn x)⁻¹ = flipAt m hn x := by
    unfold flipAt
    rw [mul_inv_rev,mul_inv_rev,inv_inv,show J⁻¹=J by simp [tau],mul_assoc]
  exact (show flipAt m hn x (flipAt m hn x (port _ hn r j i)) = _ by
    nth_rw 1 [← hinv]
    rw [Equiv.Perm.inv_def,Equiv.symm_apply_apply])

theorem port_agree (k y : ℕ) (hp : 2 ≤ k) (hk : k < m) (hs : 3*k+6 ≤ 3*m+1)
    (hy : (2*m+1) ∣ y+2) (hy' : ∃ j, y+1=k+m*j) (i : V) :
    flipAt m hn (k-1) (port _ hn (3*k+2) 0 i) = flipAt m hn y (port _ hn (3*k) 2 i) := by
  apply Fin.ext
  rw [small_flip m hm hn _ hp hk,far_flip m hm hn _ _ hk hy hy']
  unfold port
  simp only [cellU_apply_val,rotate_zero]
  exact slot_value (3*m+1) k i.val hp hs i.isLt

theorem alignment :
    ∃ x r j y q l : ℕ,
      x+4 ≤ onePeriod m ∧ y+4 ≤ onePeriod m ∧ r+4 ≤ 3*m+1 ∧ q+4 ≤ 3*m+1 ∧
      j < 3*m+1 ∧ l < 3*m+1 ∧ Match (3*m+1) hn (pathA m) x r j y q l := by
  let k := (m-1)/2
  have hp : 2 ≤ k := by unfold k; omega
  have hk : k < m := by unfold k; omega
  have hs : 3*k+6 ≤ 3*m+1 := by unfold k; omega
  have hb : k+4 ≤ onePeriod m := by unfold onePeriod; nlinarith
  by_cases ht : m=2*k+2
  · let y := k-1+m*m
    have hy : (2*m+1) ∣ y+2 := by
      refine ⟨k+1,?_⟩
      unfold y
      rw [show k-1+m*m+2=k+1+m*m by omega,ht]
      ring
    have hy' : ∃ j, y+1=k+m*j := ⟨m,by unfold y; omega⟩
    have hsize : y+4 ≤ onePeriod m := by unfold onePeriod y; nlinarith [show k-1 ≤ m by omega]
    refine ⟨k-1,3*k+2,0,y,3*k,2,by omega,hsize,by omega,by omega,by omega,by omega,?_⟩
    apply match_of m hm hn _ _ _ _ _ _ _ (port_agree m hm hn k y hp hk hs hy hy')
    rw [← pow_add,show k-1+1+m*m=y+1 by unfold y; omega]
  · have ht' : m=2*k+1 := by unfold k at *; omega
    let y := k-1+m*(m+1)
    have hy : (2*m+1) ∣ y+2 := by
      refine ⟨k+1,?_⟩
      unfold y
      rw [show k-1+m*(m+1)+2=k+1+m*(m+1) by omega,ht']
      ring
    have hy' : ∃ j, y+1=k+m*j := ⟨m+1,by unfold y; omega⟩
    have hsize : y+4 ≤ onePeriod m := by unfold onePeriod y; nlinarith [show k-1 ≤ m by omega]
    refine ⟨y,3*k,2,k-1,3*k+2,0,hsize,by omega,by omega,by omega,by omega,by omega,?_⟩
    apply match_of m hm hn _ _ _ _ _ _ _ (fun i => (port_agree m hm hn k y hp hk hs hy hy' i).symm)
    have he : y+1+m*m = k-1+1 + m*(2*m+1) := by unfold y; ring
    rw [← pow_add,he,pow_add,cellG_return_residue1 m hn,mul_one]

end
end Cross
#print axioms Cross.alignment

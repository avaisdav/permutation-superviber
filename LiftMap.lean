import LiftDef
namespace Lift
open _root_.ChainReturns SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 3000000

theorem form (m : ℕ) (hm : 4 ≤ m) (hn : 7 ≤ 3*m+2) :
    let G := cellG (3*m+2) hn
    let H := cellRho (3*m+2) hn
    Peak.step m hm = cellJ m (by omega) * (G⁻¹)^2 * H * (G⁻¹)^2 := by
  intro G H
  have hb : 1 ≤ twoMax m := by unfold twoMax; nlinarith
  have ht : 2 ≤ twoThreshold m := by unfold twoThreshold; nlinarith
  have hG : G^(twoMax m - 1) = (G⁻¹)^2 := by
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_add,show twoMax m-1+2=twoMax m+1 by omega,
      show twoMax m+1=(m+1)*(2*m+1) by unfold twoMax; ring]
    exact cellG_return_residue2 m hn
  have hJ : H * G^(twoThreshold m-2) = cellJ m (by omega) * (G⁻¹)^2 := by
    rw [inv_pow,← cellRho_pow_residueTwo m (by omega) hn]
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel ht]
    rfl
  change H * G ^ (twoThreshold m-2) * H * G ^ (twoMax m-1) = _
  rw [hG,hJ]

theorem formula (m x : ℕ) (hm : 4 ≤ m) (hx : x < 3*m+3) :
    let g := cellGInverseValue (3*m+2)
    let h := cellRhoValue (3*m+2)
    cellJValue (3*m+2) (g (g (h (g (g x))))) = next m x := by
  dsimp only
  by_cases hb : x ≤ 14
  · interval_cases x <;> norm_num [cellGInverseValue,cellRhoValue,cellJValue,next] <;>
      grind (splits := 40)
  have hg (y : ℕ) (hy : 9 ≤ y) :
      cellGInverseValue (3*m+2) (cellGInverseValue (3*m+2) y) = y-6 := by
    grind (splits := 24) [cellGInverseValue]
  have hh : cellRhoValue (3*m+2) (x-6) = x-5 := by
    unfold cellRhoValue; split_ifs <;> omega
  rw [hg x (by omega),hh,hg (x-5) (by omega)]
  grind (splits := 40) [cellJValue,next]

theorem val_step (m : ℕ) (hm : 4 ≤ m) (i : Fin (3*m+2+1)) :
    (Peak.step m hm i).val = next m i.val := by
  rw [form m hm (by omega)]
  simp only [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.inv_def]
  exact formula m _ hm i.isLt

theorem val_pow (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (i : Fin (3*m+2+1)) :
    ((Peak.step m hm ^ k) i).val = (next m)^[k] i.val := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, val_step, Function.iterate_succ_apply]

theorem descends (m x : ℕ) (hx : 12 < x) : next m x < x := by
  unfold next; split_ifs <;> omega

end Lift
#print axioms Lift.val_step

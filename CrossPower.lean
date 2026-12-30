import StripReturn

/-!
The m-th power of the A return is a conjugate of a power of G.
The conjugating transposition exchanges the two exceptional labels.
-/
namespace Cross
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
set_option maxHeartbeats 1800000

def swapN (a b x : ℕ) := if x=a then b else if x=b then a else x

theorem swap_val {n : ℕ} (a b i : Fin n) :
    (Equiv.swap a b i).val = swapN a.val b.val i.val := by
  simp only [Equiv.swap_apply_def,swapN,Fin.ext_iff]
  split_ifs <;> rfl

theorem rule (m x : ℕ) (hm : 5 ≤ m) (_hx : x ≤ 3*m+1) :
    swapN 1 3 (Strip.aMap m (swapN 1 3 x)) =
    if x%3=0 then cellGInverseValue (3*m+1) x else cellHalfOneValue (3*m+1) x := by
  grind (splits := 65) [Strip.aMap,swapN,cellGInverseValue,cellHalfOneValue]

def tau (m : ℕ) (hn : 7 ≤ 3*m+1) : Equiv.Perm (Fin (3*m+1+1)) :=
  Equiv.swap ⟨1,by omega⟩ ⟨3,by omega⟩

section
variable (m : ℕ) (hm : 5 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
local notation "V" => Fin (3*m+1+1)

local notation "J" => tau m hn
local notation "Z" => J * (F*G) * J
include hm

theorem conjugate_step (i : V) :
    (Z i).val = if i.val%3=0 then (G⁻¹ i).val else ((G^m) i).val := by
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,cellG_symm_apply_val,cellG_pow_residueOne_val m (by omega)]
  have hf (j : V) : ((F*G) j).val = Strip.aMap m j.val := by
    rw [Equiv.Perm.mul_apply,efficientOnePermutation,efficientOne_apply_val m (by omega) hn,
      cellG_apply_val]
    exact Strip.valA m _ (by omega) j.isLt
  unfold tau
  rw [swap_val,hf,swap_val]
  exact rule m i.val hm (by omega)

theorem short_pow (i : V) (hi : i.val%3=0) (k : ℕ) :
    ((Z)^k) i = ((G⁻¹)^k) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have h : Z i = G⁻¹ i := Fin.ext (by rw [conjugate_step m hm hn,ite_eq_left hi])
    have ht : (G⁻¹ i).val%3=0 := by
      rw [Equiv.Perm.inv_def,cellG_symm_apply_val]
      unfold cellGInverseValue
      split_ifs <;> omega
    rw [pow_succ,pow_succ,Equiv.Perm.mul_apply,h,ih _ ht,Equiv.Perm.mul_apply]

theorem long_pow (i : V) (hi : i.val%3≠0) (k : ℕ) :
    ((Z)^k) i = ((G^m)^k) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have h : Z i = (G^m) i := Fin.ext (by rw [conjugate_step m hm hn,ite_eq_right hi])
    have ht : ((G^m) i).val%3≠0 := by
      rw [cellG_pow_residueOne_val m (by omega)]
      unfold cellHalfOneValue
      split_ifs <;> omega
    rw [pow_succ,pow_succ,Equiv.Perm.mul_apply,h,ih _ ht,Equiv.Perm.mul_apply]

theorem powerA : (F*G)^m = J * G^(m*m) * J := by
  have hh : Z ^ m = G^(m*m) := by
    apply Equiv.ext
    intro i
    rw [pow_mul]
    by_cases hz : i.val%3=0
    · have hi : (G^m) i = i := by
        apply Fin.ext
        rw [cellG_pow_residueOne_val m (by omega)]
        unfold cellHalfOneValue
        split_ifs <;> omega
      rw [short_pow m hm hn i hz,inv_pow]
      have hi' : (G^m)⁻¹ i = i := by
        apply (G^m).injective
        simp only [Equiv.Perm.inv_def,Equiv.apply_symm_apply,hi]
      have aux (k : ℕ) : ((G^m)^k) i = i := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ,Equiv.Perm.mul_apply,hi,ih]
      rw [hi',aux]
    · exact long_pow m hm hn i hz m
  have hj : J⁻¹ = J := by simp [tau]
  have he : (J * (F*G) * J⁻¹)^m = J * (F*G)^m * J⁻¹ := conj_pow
  rw [hj,hh] at he
  rw [he]
  have hjj : J*J = 1 := by simpa only [hj] using mul_inv_cancel J
  rw [← mul_assoc,← mul_assoc,hjj,one_mul,mul_assoc,hjj,mul_one]
end
end Cross
#print axioms Cross.powerA

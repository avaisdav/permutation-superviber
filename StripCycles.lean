import TwoSidedTransfer
/-!
Exact return certificates for the two kinds of near-full strip in the
3m+2 branch. We use the coordinate formula for the efficient pair from
ReturnOneMap and the period convention of alternation.OneActualReturn.
-/
namespace Strip
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
set_option maxHeartbeats 2400000

/-- The inverse returns, after cyclically shifting the first product. -/
def aMap (m x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 3*m else if x = 2 then 3*m+1
  else if x = 3 then 2 else if x = 4 then 3 else if x = 6 then 1
  else if x % 3 = 0 then x-3 else if x % 3 = 1 then x-2 else x-1

def bMap (m x : ℕ) : ℕ :=
  if x = 1 then 2 else if x = 2 then 3*m-1 else if x = 3 then 3*m
  else if x = 3*m+1 then x else aMap m x

theorem valA (m x : ℕ) (hm : 3 ≤ m) (hx : x < 3*m+2) :
    efficientOneValue m (cellGValue (3*m+1) x) = aMap m x := by
  grind (splits := 90) [cellGValue, efficientOneValue, aMap]

theorem valB (m x : ℕ) (hm : 3 ≤ m) (hx : x < 3*m+2) :
    efficientOneValue m (cellRhoValue (3*m+1)
      (cellGValue (3*m+1) (cellRhoInverseValue (3*m+1) x))) = bMap m x := by
  grind (splits := 90) [cellRhoInverseValue,cellGValue,cellRhoValue,efficientOneValue,bMap,aMap]

/-- A cycle, tabulated in inverse order, closes at its first entry. -/
theorem cycle {f g : ℕ → ℕ} {k : ℕ} (he : g k = g 0)
    (hs : ∀ i, i < k → f (g (i+1)) = g i) : (f^[k]) (g 0) = g 0 := by
  have aux : ∀ j, j ≤ k → (f^[j]) (g j) = g 0 := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro h
      rw [Function.iterate_succ_apply,hs j (by omega)]
      exact ih (by omega)
  simpa only [he] using aux k le_rfl

def first (m t : ℕ) : ℕ := if t = 0 ∨ t = m then 1 else 3*t+3
def second (m t : ℕ) : ℕ := if t = 0 ∨ t = 2*m+1 then 2
  else if t = 1 then 3 else 3*(t/2)+1+t%2
def joined (m t : ℕ) : ℕ := if t = 3*m then 1 else if t < m then first m t
  else if t < 3*m-1 then second m (t-m+1) else 2

theorem first_return (m : ℕ) (hm : 3 ≤ m) : ((aMap m)^[m]) 1 = 1 := by
  have he : first m m = first m 0 := by simp [first]
  have h : ∀ i, i < m → aMap m (first m (i+1)) = first m i := by
    intro i hi
    grind (splits := 90) [first, aMap]
  simpa [first] using cycle he h

theorem second_return (m : ℕ) (hm : 3 ≤ m) : ((aMap m)^[2*m+1]) 2 = 2 := by
  have he : second m (2*m+1) = second m 0 := by simp [second]
  have h : ∀ i, i < 2*m+1 → aMap m (second m (i+1)) = second m i := by
    intro i hi
    grind (splits := 90) [second, aMap]
  simpa [second] using cycle he h


theorem joined_step (m : ℕ) (hm : 3 ≤ m) (i : ℕ) (hi : i < 3*m) :
    bMap m (joined m (i+1)) = joined m i := by
  grind (splits := 90) [joined,first,second,bMap,aMap]

theorem joined_return (m : ℕ) (hm : 3 ≤ m) : ((bMap m)^[3*m]) 1 = 1 := by
  have he : joined m (3*m) = joined m 0 := by unfold joined first; split_ifs <;> omega
  have hh := cycle he (joined_step m hm)
  rw [show joined m 0 = 1 by unfold joined first; split_ifs <;> omega] at hh
  exact hh

/-- A descending coordinate only needs a certificate at the return points. -/
theorem closes {n r : ℕ} (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ)
    (hv : ∀ i, (σ i).val = f i.val)
    (hs : ∀ x, x < n → f x < x ∨ (f^[r]) x = x) : σ^r = 1 := by
  have hp (k : ℕ) (i : Fin n) : ((σ ^ k) i).val = (f^[k]) i.val := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,Equiv.Perm.mul_apply,ih,hv,Function.iterate_succ_apply]
  have fix (x : ℕ) (i : Fin n) (he : i.val = x) : (σ^r) i = i := by
    induction x using Nat.strong_induction_on generalizing i with
    | h x ih =>
      rcases hs i.val i.isLt with h|h
      · apply σ.injective
        rw [← Equiv.Perm.mul_apply,← pow_succ',pow_succ,Equiv.Perm.mul_apply]
        exact ih (σ i).val (by rw [hv,← he]; exact h) (σ i) rfl
      · exact Fin.ext ((hp r i).trans h)
  exact Equiv.ext (fun i => fix i.val i rfl)

section
variable (m : ℕ) (hm : 3 ≤ m) (hn : 7 ≤ 3*m+1)
local notation "G" => cellG (3*m+1) hn
local notation "H" => cellRho (3*m+1) hn
local notation "F" => efficientOnePermutation m hn
include hm

theorem closeA : (F * G)^onePeriod m = 1 := by
  apply closes _ (aMap m)
  · intro i
    rw [Equiv.Perm.mul_apply,efficientOnePermutation,efficientOne_apply_val m hm hn,
      cellG_apply_val]
    exact valA m _ hm i.isLt
  intro x hx
  by_cases h : x = 0
  · right; subst x; exact Function.iterate_fixed (by simp [aMap]) _
  by_cases h' : x = 1
  · right; subst x
    exact iterate_fixed_multiple _ (first_return m hm) (dvd_mul_right _ _)
  by_cases h'' : x = 2
  · right; subst x
    exact iterate_fixed_multiple _ (second_return m hm) (dvd_mul_left _ _)
  left; unfold aMap; split_ifs <;> omega

theorem closeB : (F * (H * G * H⁻¹))^(3*m) = 1 := by
  apply closes _ (bMap m)
  · intro i
    rw [Equiv.Perm.mul_apply,efficientOnePermutation,efficientOne_apply_val m hm hn]
    simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,cellRho_apply_val,
      cellG_apply_val,cellRho_symm_apply_val]
    exact valB m _ hm i.isLt
  intro x hx
  by_cases h : x = 0 ∨ x = 3*m+1
  · right; apply Function.iterate_fixed
    unfold bMap aMap; split_ifs <;> omega
  by_cases h' : x = 1
  · right; subst x; exact joined_return m hm
  by_cases h'' : x = 2 ∨ x = 3
  · right
    have trans (i : ℕ) (hfix : ((bMap m)^[3*m]) i = i) :
        ((bMap m)^[3*m]) (bMap m i) = bMap m i := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',hfix]
    rcases h'' with rfl|rfl
    · simpa [bMap] using trans 1 (joined_return m hm)
    · have he : joined m m = 3 := by
        simp [joined,second,show m ≠ 0 by omega,show m ≠ 3*m by omega,show m < 3*m-1 by omega]
      have hwalk (k : ℕ) (hk : k ≤ 3*m) :
          ((bMap m)^[3*m]) (joined m (3*m-k)) = joined m (3*m-k) := by
        induction k with
        | zero => simpa [joined] using joined_return m hm
        | succ k ih =>
          have ht := trans _ (ih (by omega))
          rw [show 3*m-k = (3*m-(k+1))+1 by omega,joined_step m hm _ (by omega)] at ht
          exact ht
      simpa [show 3*m-2*m = m by omega,he] using hwalk (2*m) (by omega)
  left; unfold bMap aMap; split_ifs <;> omega

end
end Strip
#print axioms Strip.closeA
#print axioms Strip.closeB

import GapBound

/-! Note VIII. A four-point certificate for F^p C F^p.
The computation is done on natural coordinates, with injectivity and
periodicity inherited from the existing permutation. Uncompiled draft. -/
namespace Cross.Band
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationBounds.ChainReturns
open Function
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev f := efficientOneValue
def shift (m p : ℕ) := (f m)^[p]

def shortB (m x : ℕ) : ℕ :=
  let s := 3*m+1
  if x=0 then 0 else if x=1 then s-5 else if x=2 then s-6 else if x=3 then s-7
  else if x=4 then s-3 else if x=5 then s-4 else if x=6 then s-2
  else if x=7 then s-1 else if x=8 then s else if x=9 then 2 else if x=10 then 3
  else if x=11 then 4 else if x=12 then 1
  else if x%3=0 then x-9 else if x%3=1 then x-8 else x-7

def middle (m : ℕ) (nine : Bool) (x : ℕ) : ℕ :=
  if x=0 then 0 else if x=1 then 2 else if x=2 then 3*m+1 else if x=3 then 3*m
  else if x=4 then (if nine then 3 else 1)
  else if x=5 then (if nine then 1 else 4)
  else if x=6 then (if nine then 4 else 3)
  else if x%3=0 then x-3 else if x%3=1 then x-2 else x-1

def exceptional (nine : Bool) (x : ℕ) : Prop :=
  if nine then x=4 ∨ x=5 ∨ x=10 ∨ x=12 else x=5 ∨ x=6 ∨ x=8 ∨ x=12

def agree (m p : ℕ) (nine : Bool) (x : ℕ) : Prop :=
  shift m p (shortB m (shift m p x)) = middle m nine x

variable {m p x y : ℕ}

lemma shift_inj (hm : 9 ≤ m) (p : ℕ) (hx : x ≤ 3*m+1) (hy : y ≤ 3*m+1)
    (h : shift m p x = shift m p y) : x=y := by
  let i : Fin (3*m+1+1) := ⟨x, by omega⟩
  let j : Fin (3*m+1+1) := ⟨y, by omega⟩
  have he : i=j := by
    apply (efficientOnePermutation m (by omega) ^ p).injective
    apply Fin.ext
    rw [efficientOne_power_val m (by omega),efficientOne_power_val m (by omega)]
    exact h
  exact congrArg Fin.val he

lemma shift_le (hm : 9 ≤ m) (p : ℕ) (hx : x ≤ 3*m+1) : shift m p x ≤ 3*m+1 := by
  let i : Fin (3*m+1+1) := ⟨x, by omega⟩
  have h := ((efficientOnePermutation m (by omega) ^ p) i).isLt
  rw [efficientOne_power_val m (by omega)] at h
  exact Nat.le_of_lt_succ h

lemma step_inj (hm : 9 ≤ m) (hx : x ≤ 3*m+1) (hy : y ≤ 3*m+1)
    (h : f m x = f m y) : x=y := by
  apply shift_inj hm 1 hx hy
  simpa [shift] using h

lemma shift_step (m p x : ℕ) : shift m p (f m x) = f m (shift m p x) := by
  unfold shift
  rw [← iterate_succ_apply,iterate_succ_apply']

lemma shift_zero (m p : ℕ) : shift m p 0 = 0 :=
  iterate_fixed (show f m 0 = 0 by simp [f,efficientOneValue]) p

lemma move (hm : 9 ≤ m) (hx : x ≤ 3*m+1) (hy : y ≤ 3*m+1)
    (eqn : shift m p (f m x) = f m y) : shift m p x = y := by
  rw [shift_step] at eqn
  exact step_inj hm (shift_le hm p hx) hy eqn

lemma shortened_le (hm : 9 ≤ m) (hx : x ≤ 3*m+1) : shortB m x ≤ 3*m+1 := by
  simp only [shortB]
  split_ifs <;> omega

lemma middle_le (hm : 9 ≤ m) (n : Bool) (hx : x ≤ 3*m+1) : middle m n x ≤ 3*m+1 := by
  unfold middle
  split_ifs <;> omega

lemma short_commute (hm : 9 ≤ m) (hx : x ≤ 3*m+1)
    (ex : x≠8 ∧ x≠9 ∧ x≠11 ∧ x≠13) :
    f m (shortB m x) = shortB m (f m x) := by
  by_cases hz : x ≤ 18
  · interval_cases x <;> first | omega | (simp (disch := omega) [shortB,f,efficientOneValue] <;> omega)
  · grind (splits := 150) [shortB,f,efficientOneValue]

lemma middle_commute (hm : 9 ≤ m) (n : Bool) (hx : x ≤ 3*m+1)
    (ex : ¬ exceptional n x) : f m (middle m n x) = middle m n (f m x) := by
  cases n <;> simp [exceptional] at ex
  all_goals
    by_cases hz : x ≤ 18
    · interval_cases x <;> first | omega | (simp (disch := omega) [middle,f,efficientOneValue] <;> omega)
    · grind (splits := 150) [middle,f,efficientOneValue]

structure Seeds (m p : ℕ) (n : Bool) : Prop where
  exact_on : ∀ x, exceptional n x → agree m p n x
  covers : ∀ y, y=8 ∨ y=9 ∨ y=11 ∨ y=13 →
    ∃ x, exceptional n x ∧ shift m p x = y

lemma backward {n : Bool} (hm : 9 ≤ m) (H : Seeds m p n) (hx : x ≤ 3*m+1)
    (ha : agree m p n (f m x)) : agree m p n x := by
  by_cases e : exceptional n x
  · exact H.exact_on x e
  have hbad : shift m p x ≠ 8 ∧ shift m p x ≠ 9 ∧ shift m p x ≠ 11 ∧ shift m p x ≠ 13 := by
    by_contra h
    obtain ⟨z,hz,hz'⟩ := H.covers (shift m p x) (by omega)
    have hle : z ≤ 3*m+1 := by cases n <;> simp [exceptional] at hz <;> omega
    have he : z = x := shift_inj hm p hle hx hz'
    subst z
    exact e hz
  unfold agree at *
  apply step_inj hm (shift_le hm p (shortened_le hm (shift_le hm p hx))) (middle_le hm n hx)
  rw [← shift_step,short_commute hm (shift_le hm p hx) hbad,← shift_step,middle_commute hm n hx e]
  exact ha

lemma walk_back {n : Bool} (hm : 9 ≤ m) (H : Seeds m p n) (k : ℕ)
    (hx : x ≤ 3*m+1) (ha : agree m p n (((f m)^[k]) x)) : agree m p n x := by
  induction k generalizing x with
  | zero => exact ha
  | succ k ih =>
    rw [iterate_succ_apply] at ha
    exact backward hm H hx (ih (Nat.le_of_lt_succ (efficientOneValue_lt (m:=m) (x:=x) (by omega) (by omega))) ha)

lemma forward {n : Bool} (hm : 9 ≤ m) (H : Seeds m p n)
    (hx : x ≤ 3*m+1) (ha : agree m p n x) : agree m p n (f m x) := by
  have hp := Strip.nine m (by omega)
  apply walk_back hm H (returnOne m-1) (Nat.le_of_lt_succ (efficientOneValue_lt (m:=m) (x:=x) (by omega) (by omega)))
  rw [← iterate_succ_apply,Nat.sub_add_cancel (by omega : 1 ≤ returnOne m)]
  have he : shift m (returnOne m) x = x := by
    let i : Fin (3*m+1+1) := ⟨x,by omega⟩
    have hr : efficientOnePermutation m (by omega) ^ returnOne m = 1 :=
      efficientOne_return m (by omega) _
    have hi := efficientOne_power_val m (by omega) (by omega) (returnOne m) i
    rw [hr] at hi
    exact hi.symm
  change agree m p n (shift m (returnOne m) x)
  rwa [he]

lemma extend {n : Bool} (hm : 9 ≤ m) (H : Seeds m p n)
    (h1 : agree m p n 1) (h2 : agree m p n 2) (h3 : agree m p n 3)
    (h4 : agree m p n 4) (h5 : agree m p n 5) (x : ℕ) (hx : x ≤ 3*m+1) :
    agree m p n x := by
  obtain ⟨k,hk⟩ := efficientOneValue_reaches_anchor m x
  apply walk_back hm H k hx
  generalize he : ((f m)^[k]) x = y
  have hy : y ≤ 5 := by rw [← he]; exact hk
  interval_cases y
  · simp [agree,shift_zero,shortB,middle]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end Cross.Band

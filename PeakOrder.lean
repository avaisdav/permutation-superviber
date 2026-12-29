import PeakBound

namespace Peak
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

/-- A uniform return bound that does not require evaluating a permutation. -/
theorem lcm_le (xs : Multiset ℕ) : xs.lcm ≤ 2^xs.sum := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | @cons a xs ih =>
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Multiset.sum_cons, pow_add]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hx : xs.lcm = 0
    · simp [hx]
    exact (Nat.lcm_le_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hx)).trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le ih)

theorem order_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : orderOf σ ≤ 2^n := by
  rw [← σ.lcm_cycleType]
  apply (lcm_le _).trans
  exact Nat.pow_le_pow_right (by decide) (by simpa using σ.sum_cycleType_le)

theorem order15 : periodA 4 (by decide) = 20 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · apply Equiv.ext; decide +kernel
  intro p hp hd
  have h : ∀ i : Fin 21, Nat.Prime i.val → i.val ∣ 20 → i.val = 2 ∨ i.val = 5 := by
    decide +kernel
  have hp' : p = 2 ∨ p = 5 := h ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases hp' with rfl|rfl
  · intro e
    exact (by decide +kernel : (step 4 (by decide) ^ (20/2:ℕ)) 2 ≠ 2)
      (congrArg (fun f : Equiv.Perm (Fin 15) => f 2) e)
  · intro e
    exact (by decide +kernel : (step 4 (by decide) ^ (20/5:ℕ)) 1 ≠ 1)
      (congrArg (fun f : Equiv.Perm (Fin 15) => f 1) e)

theorem order18 : periodA 5 (by decide) = 24 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · apply Equiv.ext; decide +kernel
  intro p hp hd
  have h : ∀ i : Fin 25, Nat.Prime i.val → i.val ∣ 24 → i.val = 2 ∨ i.val = 3 := by
    decide +kernel
  have hp' : p = 2 ∨ p = 3 := h ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases hp' with rfl|rfl
  · intro e
    exact (by decide +kernel : (step 5 (by decide) ^ (24/2:ℕ)) 1 ≠ 1)
      (congrArg (fun f : Equiv.Perm (Fin 18) => f 1) e)
  · intro e
    exact (by decide +kernel : (step 5 (by decide) ^ (24/3:ℕ)) 3 ≠ 3)
      (congrArg (fun f : Equiv.Perm (Fin 18) => f 3) e)

/-- Above the two small cases the factorial absorbs even the worst-case order. -/
theorem growth (s : ℕ) (hs : 20 ≤ s) : 2^(s+1)*s^8 ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (show 5*(s+1) ≤ 6*s by omega) 8
    rw [mul_pow,mul_pow] at h
    norm_num at h
    have h5 : (s+1)^8 ≤ 5*s^8 := by omega
    rw [Nat.factorial_succ,pow_succ 2 (s+1)]
    calc
      _ ≤ (2^(s+1)*2)*(5*s^8) := Nat.mul_le_mul_left _ h5
      _ = 10*(2^(s+1)*s^8) := by ring
      _ ≤ (s+1)*s.factorial := Nat.mul_le_mul (by omega) ih

theorem enough (m : ℕ) (hm : 4 ≤ m) :
    periodA m hm * (3*m+2)^8 ≤ (3*m+2).factorial := by
  by_cases h : m = 4
  · subst m; rw [order15]; decide
  by_cases h' : m = 5
  · subst m; rw [order18]; decide
  exact (Nat.mul_le_mul_right _ (order_le _)).trans (growth _ (by omega))

end Peak
#print axioms Peak.enough

import SwingIdentity

/-! Proof of the six anchor values in Std. Only the five short descents
are specific to the efficient permutation. The proof works at every h. -/
namespace Cross.Swing.Chart
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def walk (s : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => walk s t (F s x)

variable {s a b x y z : Nat}

theorem joinWalk (s a b x : Nat) : walk s (a+b) x = walk s b (walk s a x) := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih => rw [Nat.succ_add,walk,walk,ih]

theorem link (p : walk s a x = y) (q : walk s b y = z) : walk s (a+b) x = z := by
  rw [joinWalk,p,q]

theorem commuteWalk (s a x : Nat) : walk s a (F s x) = F s (walk s a x) := by
  change walk s (a+1) x = _
  rw [joinWalk]
  rfl

theorem keep (p : walk s a x = x) (t : Nat) : walk s (a*t) x = x := by
  induction t with
  | zero => simp [walk]
  | succ t ih => rw [Nat.mul_succ,joinWalk,ih,p]

theorem boundedF (hs : 22 ≤ s) (hx : x ≤ s) : F s x ≤ s := by
  grind (splits := 60) [F]

theorem boundedWalk (hs : 22 ≤ s) (t x : Nat) (hx : x ≤ s) : walk s t x ≤ s := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih _ (boundedF hs hx)

theorem injF (hs : 22 ≤ s) (hm : s%3 = 1)
    (x y : Nat) (hx : x ≤ s) (hy : y ≤ s) (he : F s x = F s y) : x = y := by
  grind (splits := 160) [F]

theorem step11 (s t : Nat) : walk s (2*t+2) (9*t+11) = 3 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)+2=2*t+2+1+1 by omega,walk,walk]
    have e : F s (F s (9*(t+1)+11)) = 9*t+11 := by grind (splits := 70) [F]
    rw [e,ih]

theorem step10 (s t : Nat) : walk s (2*t+1) (9*t+10) = 5 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega,walk,walk]
    have e : F s (F s (9*(t+1)+10)) = 9*t+10 := by grind (splits := 70) [F]
    rw [e,ih]

theorem step6 (s t : Nat) : walk s (t+1) (6*t+6) = 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk]
    have e : F s (6*(t+1)+6) = 6*t+6 := by grind (splits := 40) [F]
    rw [e,ih]

theorem step4 (s t : Nat) : walk s (2*t) (9*t+4) = 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega,walk,walk]
    have e : F s (F s (9*(t+1)+4)) = 9*t+4 := by grind (splits := 70) [F]
    rw [e,ih]

theorem step9 (s t : Nat) : walk s (t+1) (6*t+9) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk]
    have e : F s (6*(t+1)+9) = 6*t+9 := by grind (splits := 40) [F]
    rw [e,ih]

def exp (t : Nat) := 28*(t*t)+27*t+4

theorem expansion (t : Nat) :
    exp t = (14*t+3)*(2*t+1)+(7*t+1) ∧ exp t + 1 = (4*t+1)*(7*t+5) := by
  unfold exp
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm t 2,
    Nat.mul_left_comm t 7,Nat.mul_left_comm t 5,Nat.mul_one,Nat.one_mul]
  omega

theorem seeds (t s : Nat) (ht : 1 ≤ t) (hs : s=18*t+4) :
    ∀ x, x ≤ 5 → walk s (exp t) x = P s x := by
  have hs' : 22 ≤ s := by omega
  have ic := injF hs' (by omega)
  have hw := boundedWalk hs' (exp t)
  have a1 : walk s (4*t+1) 1 = 3 := by
    have z : F s 1 = 9*(2*t-1)+11 := by simp [F] <;> omega
    rw [show 4*t+1=(2*(2*t-1)+2)+1 by omega,walk,z]
    exact step11 s (2*t-1)
  have a2 : walk s (4*t) 2 = 5 := by
    have z : F s 2 = 9*(2*t-1)+10 := by simp [F] <;> omega
    rw [show 4*t=(2*(2*t-1)+1)+1 by omega,walk,z]
    exact step10 s (2*t-1)
  have a3 : walk s (3*t+1) 3 = 2 := by
    have z : F s 3 = 6*(3*t-1)+6 := by simp [F] <;> omega
    rw [show 3*t+1=(3*t-1+1)+1 by omega,walk,z]
    exact step6 s (3*t-1)
  have a4 : walk s (4*t+1) 4 = 4 := by
    have z : F s 4 = 9*(2*t)+4 := by simp [F] <;> omega
    rw [show 4*t+1=(2*(2*t))+1 by omega,walk,z]
    exact step4 s (2*t)
  have a5 : walk s (3*t+1) 5 = 1 := by
    have z : F s 5 = 6*(3*t-1)+9 := by simp [F] <;> omega
    rw [show 3*t+1=(3*t-1+1)+1 by omega,walk,z]
    exact step9 s (3*t-1)
  have c1 : walk s (14*t+3) 1 = 1 := by
    have hc := link (link a1 a3) (link a2 a5)
    rw [show 14*t+3=((4*t+1)+(3*t+1))+((4*t)+(3*t+1)) by omega]
    exact hc
  have c2 : walk s (14*t+3) 2 = 2 := by
    have hc := link (link a2 a5) (link a1 a3)
    rw [show 14*t+3=((4*t)+(3*t+1))+((4*t+1)+(3*t+1)) by omega]
    exact hc
  have c3 : walk s (14*t+3) 3 = 3 := by
    have hc := link (link a3 a2) (link a5 a1)
    rw [show 14*t+3=((3*t+1)+(4*t))+((3*t+1)+(4*t+1)) by omega]
    exact hc
  have c5 : walk s (14*t+3) 5 = 5 := by
    have hc := link (link a5 a1) (link a3 a2)
    rw [show 14*t+3=((3*t+1)+(4*t+1))+((3*t+1)+(4*t)) by omega]
    exact hc
  have h1 : walk s (exp t) 1 = 6 := by
    apply ic _ 6 (hw 1 (by omega)) (by omega)
    rw [← commuteWalk]
    change walk s (exp t+1) 1 = 2
    rw [(expansion t).1,Nat.add_assoc,joinWalk,keep c1,
      show 7*t+1+1=(4*t+1)+(3*t+1) by omega,link a1 a3]
  have h2 : walk s (exp t) 2 = 1 := by
    rw [(expansion t).1,joinWalk,keep c2,show 7*t+1=4*t+(3*t+1) by omega,link a2 a5]
  have h3 : walk s (exp t) 3 = 5 := by
    rw [(expansion t).1,joinWalk,keep c3,show 7*t+1=3*t+1+4*t by omega,link a3 a2]
  have h4 : walk s (exp t) 4 = 8 := by
    apply ic _ 8 (hw 4 (by omega)) (by omega)
    rw [← commuteWalk]
    change walk s (exp t+1) 4 = 4
    rw [(expansion t).2,keep a4]
  have h5 : walk s (exp t) 5 = 7 := by
    apply ic _ 7 (hw 5 (by omega)) (by omega)
    rw [← commuteWalk]
    change walk s (exp t+1) 5 = 3
    rw [(expansion t).1,Nat.add_assoc,joinWalk,keep c5,
      show 7*t+1+1=(3*t+1)+(4*t+1) by omega,link a5 a1]
  have h0 : walk s (exp t) 0 = 0 := by
    have h : walk s 1 0 = 0 := by rfl
    simpa only [Nat.one_mul] using keep h (exp t)
  intro x hx
  have hc : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem halfPower (t s : Nat) (ht : 1 ≤ t) (hs : s=18*t+4)
    (x : Nat) (hx : x ≤ s) : walk s (exp t) x = P s x := by
  have hs' : 22 ≤ s := by omega
  exact identify hs' (by omega) _ (injF hs' (by omega)) (boundedWalk hs' (exp t))
    (commuteWalk s (exp t)) (seeds t s ht hs) x hx

end Cross.Swing.Chart
#print axioms Cross.Swing.Chart.halfPower

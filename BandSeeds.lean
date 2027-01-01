import BandTransport

/-! Note VIII. Evaluate the four exceptional points from the anchor walks. -/
namespace Cross.Band
open SuperpermutationLowerBound.Refinement.ChainReturns
open Function
set_option maxHeartbeats 3000000

private lemma shifted {m x r p k j y : ℕ} (fix : ((f m)^[r]) x=x)
    (hp : p=k+r*j) (ha : ((f m)^[k]) x=y) : shift m p x=y := by
  unfold shift
  rw [hp,iterate_add_apply,iterate_fixed_multiple _ fix (dvd_mul_right r j),ha]

private lemma ending {m x r p k j y : ℕ} (hm : 9 ≤ m) (hx : x ≤ 3*m+1)
    (hy : y ≤ 3*m+1) (fix : ((f m)^[r]) x=x)
    (hp : p+1=k+r*j) (ha : ((f m)^[k]) x=f m y) : shift m p x=y := by
  have he := shifted fix hp ha
  apply step_inj hm (shift_le hm p hx) hy
  unfold shift at *
  rwa [iterate_succ_apply'] at he

theorem ninth (h p j k : ℕ) (hh : 1 ≤ h)
    (ha : p=4*h+2+(7*h+4)*j)
    (hz : p+1=(4*h+2+(3*h+2))+(11*h+6)*k) :
    ∀ x ≤ 3*(6*h+3)+1, agree (6*h+3) p true x := by
  let m := 6*h+3
  have hm : 9 ≤ m := by unfold m; omega
  have hl : 3 ≤ 6*h+3 := by omega
  have q2 : shift m p 2 = 3 :=
    shifted (anchor_cycle_r3_a2 h hl) ha (anchor_r3_a2 h hl)
  have q4 : shift m p 4 = 9 := by
    refine ending hm (by omega) (by omega) (anchor_cycle_r3_a4 h hl) hz ?_
    simpa [m,f,efficientOneValue] using
      iterate_chain_step _ (anchor_r3_a4 h hl) (anchor_r3_a5 h hl)
  have q5 : shift m p 5 = 8 := by
    refine ending hm (by omega) (by omega) (anchor_cycle_r3_a5 h hl) hz ?_
    rw [Nat.add_comm (4*h+2) (3*h+2)]
    simpa [m,f,efficientOneValue] using
      iterate_chain_step _ (anchor_r3_a5 h hl) (anchor_r3_a1 h hl)
  have qs : shift m p (3*m+1) = 1 := by
    rw [show 3*m+1 = f m 4 by simp [f,efficientOneValue],shift_step,q4]
    rfl
  have q10 : shift m p 10 = 13 := by
    apply move hm (by omega) (by omega)
    exact q5
  have q6 : shift m p 6 = 7 := by
    apply move hm (by omega) (by omega)
    exact q2
  have q12 : shift m p 12 = 11 := by
    apply move hm (by omega) (by omega)
    exact q6
  have H : Seeds m p true := by
    constructor
    · intro x hx
      simp [exceptional] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [agree,q4,q5,q10,q12,q2,qs,shortB,middle]
    · intro y hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨5,by simp [exceptional],q5⟩
      · exact ⟨4,by simp [exceptional],q4⟩
      · exact ⟨12,by simp [exceptional],q12⟩
      · exact ⟨10,by simp [exceptional],q10⟩
  have g4 := H.exact_on 4 (by simp [exceptional])
  have g5 := H.exact_on 5 (by simp [exceptional])
  have g6 : agree m p true 6 :=
    forward hm H (x:=12) (by omega) (H.exact_on 12 (by simp [exceptional]))
  have g2 : agree m p true 2 := forward hm H (x:=6) (by omega) g6
  have g1 : agree m p true 1 := by
    apply walk_back hm H (4*h+2) (by omega)
    change agree m p true (((efficientOneValue (6*h+3))^[4*h+2]) 1)
    rwa [anchor_r3_a1 h hl]
  have g3 : agree m p true 3 := by
    apply walk_back hm H (3*h+2) (by omega)
    change agree m p true (((efficientOneValue (6*h+3))^[3*h+2]) 3)
    rwa [anchor_r3_a3 h hl]
  exact extend hm H g1 g2 g3 g4 g5

theorem eleventh (h p j k : ℕ) (hh : 1 ≤ h)
    (ha : p+1=3*h+3+(7*h+6)*j)
    (hz : p=4*h+3+(11*h+10)*k) :
    ∀ x ≤ 3*(6*h+5)+1, agree (6*h+5) p false x := by
  let m := 6*h+5
  have hm : 9 ≤ m := by unfold m; omega
  have hl : 3 ≤ 6*h+5 := by omega
  have q2 : shift m p 2 = 4 :=
    shifted (anchor_cycle_r5_a2 h hl) hz (anchor_r5_a2 h hl)
  have q4 : shift m p 4 = 7 := by
    have hz' : p+1=4*h+4+(11*h+10)*k := by omega
    exact ending hm (by omega) (by omega) (anchor_cycle_r5_a4 h hl) hz' (anchor_r5_a4 h hl)
  have q5 : shift m p 5 = 9 :=
    ending hm (by omega) (by omega) (anchor_cycle_r5_a5 h hl) ha (anchor_r5_a5 h hl)
  have qs : shift m p (3*m+1) = 3 := by
    rw [show 3*m+1 = f m 4 by simp [f,efficientOneValue],shift_step,q4]
    rfl
  have q6 : shift m p 6 = 8 := by
    apply move hm (by omega) (by omega)
    exact q2
  have q8 : shift m p 8 = 11 := by
    apply move hm (by omega) (by omega)
    exact q4
  have q12 : shift m p 12 = 13 := by
    apply move hm (by omega) (by omega)
    exact q6
  have H : Seeds m p false := by
    constructor
    · intro x hx
      simp [exceptional] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [agree,q4,q5,q6,q8,q12,q2,qs,shortB,middle]
    · intro y hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨6,by simp [exceptional],q6⟩
      · exact ⟨5,by simp [exceptional],q5⟩
      · exact ⟨8,by simp [exceptional],q8⟩
      · exact ⟨12,by simp [exceptional],q12⟩
  have g5 := H.exact_on 5 (by simp [exceptional])
  have g2 : agree m p false 2 :=
    forward hm H (x:=6) (by omega) (H.exact_on 6 (by simp [exceptional]))
  have g4 : agree m p false 4 :=
    forward hm H (x:=8) (by omega) (H.exact_on 8 (by simp [exceptional]))
  have g1 : agree m p false 1 := by
    apply walk_back hm H (4*h+3) (by omega)
    change agree m p false (((efficientOneValue (6*h+5))^[4*h+3]) 1)
    rwa [anchor_r5_a1 h hl]
  have g3 : agree m p false 3 := by
    apply walk_back hm H (3*h+3) (by omega)
    change agree m p false (((efficientOneValue (6*h+5))^[3*h+3]) 3)
    rwa [anchor_r5_a3 h hl]
  exact extend hm H g1 g2 g3 g4 g5

theorem family9 (t : ℕ) : ∀ x ≤ 3*(12*t+9)+1,
    agree (12*t+9) (154*t^2+199*t+61) true x := by
  rw [show 12*t+9=6*(2*t+1)+3 by ring]
  exact ninth (2*t+1) _ (11*t+5) (7*t+3) (by omega) (by ring) (by ring)

theorem family11even (t : ℕ) : ∀ x ≤ 3*(24*t+11)+1,
    agree (24*t+11) (308*t^2+295*t+70) false x := by
  rw [show 24*t+11=6*(4*t+1)+5 by ring]
  exact eleventh (4*t+1) _ (11*t+5) (7*t+3) (by omega) (by ring) (by ring)

theorem family11odd (t : ℕ) : ∀ x ≤ 3*(24*t+23)+1,
    agree (24*t+23) (924*t^2+1799*t+875) false x := by
  rw [show 24*t+23=6*(4*t+3)+5 by ring]
  exact eleventh (4*t+3) _ (33*t+32) (21*t+20) (by omega) (by ring) (by ring)

end Cross.Band
#print axioms Cross.Band.family9
#print axioms Cross.Band.family11even
#print axioms Cross.Band.family11odd

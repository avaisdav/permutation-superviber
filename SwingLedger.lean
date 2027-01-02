import Std

/-! Note IX. A weighted bound from the two consecutive forbidden central
lengths k+1, k+2, plus the long-run rule at k+3. All counts are natural.
The hypotheses are literal factor exclusions on a string of chunks. -/
namespace Cross.Swing
-- A separate Std target makes the combinatorial core checkable without mathlib.
variable {α : Type}

def Occurs (p xs : List α) : Prop := ∃ u v, xs = u ++ p ++ v

def Stops (pat ys : List α) : Prop := ∀ z, ys ≠ pat ++ z

def TailOf (ys xs : List α) : Prop := ∃ p, xs = p ++ ys


section
variable {e : α} {xs ys : List α}

theorem dropHead (p : List α) (h : TailOf (p ++ ys) xs) : TailOf ys xs := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q ++ p, by rw [List.append_assoc,hq]⟩

theorem noHead {pat : List α} (h : ¬ Occurs pat xs) (ht : TailOf ys xs) :
    Stops pat ys := by
  obtain ⟨p,hp⟩ := ht
  intro z hz
  exact h ⟨p,z,by simp only [hp,hz,List.append_assoc]⟩

theorem stripHead (p : List α) {pat : List α}
    (h : Stops (p ++ pat) (p ++ ys)) : Stops pat ys := by
  intro z hz
  apply h z
  rw [hz,List.append_assoc]


def Ready (e : α) (ys : List α) : Prop := ∀ x t, ys = x :: t → x ≠ e

theorem peel (e : α) (ys : List α) :
    ∃ r zs, ys = List.replicate r e ++ zs ∧ Ready e zs := by
  classical
  induction ys with
  | nil => exact ⟨0,[],rfl,by simp [Ready]⟩
  | cons x t ih =>
    by_cases hx : x=e
    · obtain ⟨r,z,hz,h⟩ := ih
      exact ⟨r+1,z,by simp [hx,hz,List.replicate_succ],h⟩
    · refine ⟨0,x::t,rfl,?_⟩
      rintro y s hh
      cases hh
      exact hx


theorem runCost {w : α → Nat} (hz : w e = 0) (n : Nat) :
    ((List.replicate n e).map w).sum = 0 := by
  induction n with
  | zero => simp
  | succ i ih => simp only [List.replicate_succ,List.map_cons,List.sum_cons,hz,ih,Nat.zero_add]

end
set_option maxHeartbeats 3000000

variable {e a b x : α} {d k r : Nat} {w : α → Nat} {xs ys : List α}

def short (a b x : α) := x = a ∨ x = b
def bridge (e x y : α) (t k : Nat) :=
  e :: x :: (List.replicate t e ++ y :: List.replicate (k+4) e)

structure Rules (e a b : α) (w : α → Nat) (d k : Nat) (xs : List α) : Prop where
  gap : k + 9 ≤ d
  scale : d + 12 ≤ 3*k
  zero : w e = 0
  pos : ∀ x ∈ xs, x ≠ e → 1 ≤ w x
  unit : ∀ x ∈ xs, w x = 1 → short a b x
  run : ¬ Occurs (List.replicate (d+1) e) xs
  right : ¬ Occurs (List.replicate d e ++ [b,e]) xs
  aa : ¬ Occurs (e :: a :: (List.replicate d e ++ [a])) xs
  ba : ¬ Occurs (b :: (List.replicate d e ++ [a])) xs
  large : ∀ y, short a b y →
    ¬ Occurs (List.replicate (k+3) e ++ y :: List.replicate (k+4) e) xs
  pair : ∀ x y t, short a b x → short a b y → (t=k+1 ∨ t=k+2) →
    ¬ Occurs (bridge e x y t k) xs

def limit (e a b : α) (k : Nat) (ys : List α) :=
  ∀ y, short a b y → Stops (y :: List.replicate (k+4) e) ys

inductive Credit (e a b : α) (xs : List α) (d k : Nat) (ys : List α) : Nat → Prop
  | start : Credit e a b xs d k ys (d-k+3)
  | cold (he : TailOf (e :: ys) xs) : Credit e a b xs d k ys (d-k+1)
  | warm (he : TailOf (e :: ys) xs) (hl : limit e a b k ys) :
      Credit e a b xs d k ys 2
  | full (ha : Stops [a] ys) (hb : Stops [b,e] ys) :
      Credit e a b xs d k ys 0

theorem repAdd (p q : Nat) (v : α) :
    List.replicate (p+q) v = List.replicate p v ++ List.replicate q v := by
  induction p with
  | zero => simp
  | succ p ih => simp only [Nat.succ_add,List.replicate_succ,ih,List.cons_append]

theorem lastE (ht : TailOf (List.replicate r e ++ ys) xs) (hr : 0 < r) :
    TailOf (e :: ys) xs := by
  apply dropHead (List.replicate (r-1) e)
  change TailOf (List.replicate (r-1) e ++ (List.replicate 1 e ++ ys)) xs
  rw [← List.append_assoc,← repAdd,Nat.sub_add_cancel hr]
  exact ht

variable (H : Rules e a b w d k xs)
include H

theorem maxRun (ht : TailOf (List.replicate r e ++ ys) xs) : r ≤ d := by
  apply Nat.le_of_not_gt
  intro h
  apply noHead H.run ht (List.replicate (r-(d+1)) e ++ ys)
  rw [← List.append_assoc,← repAdd,Nat.add_sub_of_le h]

theorem long (ht : TailOf (List.replicate r e ++ ys) xs) (hr : k+3 ≤ r) :
    limit e a b k ys := by
  have ht' : TailOf (List.replicate (k+3) e ++ ys) xs := by
    apply dropHead (List.replicate (r-(k+3)) e)
    rw [← List.append_assoc,← repAdd,Nat.sub_add_cancel hr]
    exact ht
  intro y hy
  exact stripHead (List.replicate (k+3) e) (noHead (H.large y hy) ht')

theorem cleanStep (hx : short a b x) (hr : 0 < r)
    (he : TailOf (e :: x :: (List.replicate r e ++ ys)) xs) :
    ∃ Q, Credit e a b xs d k ys Q ∧
      2*(r+1) + Q ≤ (d+k+1) + (d-k+1) ∧
      (r ≤ k+3 → 2*(r+1) + Q ≤ (d+k+1) + 2) := by
  have ht : TailOf (List.replicate r e ++ ys) xs := dropHead [e,x] he
  have hrd := maxRun H ht
  have hg := H.gap
  have here := lastE ht hr
  by_cases h : r=d
  · subst r
    have ha : Stops [a] ys := by
      rcases hx with hxa | hxb
      · subst x
        exact stripHead (e :: a :: List.replicate d e) (noHead H.aa he)
      · subst x
        exact stripHead (b :: List.replicate d e) (noHead H.ba (dropHead [e] he))
    exact ⟨0,.full ha (stripHead (List.replicate d e) (noHead H.right ht)),by omega⟩
  by_cases hsmall : r ≤ k
  · exact ⟨_,.cold here,by omega⟩
  have guard₁ : limit e a b k ys := by
    by_cases hl : k+3 ≤ r
    · exact long H ht hl
    intro y hy
    have hb := H.pair x y r hx hy (by omega)
    exact stripHead (e :: x :: List.replicate r e) (noHead hb he)
  exact ⟨2,.warm here guard₁,by omega⟩

theorem advance {P : Nat}
    (ht : TailOf (x :: (List.replicate r e ++ ys)) xs)
    (hx : x ≠ e) (hp : Credit e a b xs d k (x :: (List.replicate r e ++ ys)) P) :
    ∃ Q, Credit e a b xs d k ys Q ∧
      2*(r+1) + Q ≤ (d+k+1)*w x + P := by
  have mem : x ∈ xs := by
    obtain ⟨p,he⟩ := ht
    rw [he]
    simp
  have hw := H.pos x mem hx
  have ht₁ : TailOf (List.replicate r e ++ ys) xs := dropHead [x] ht
  have hrd := maxRun H ht₁
  have hg := H.gap
  have hs := H.scale
  by_cases bad : r=0 ∨ 2 ≤ w x
  · refine ⟨_,.start,?_⟩
    rcases bad with h | h
    · have h₁ := Nat.mul_le_mul_left (d+k+1) hw
      omega
    · have h₂ := Nat.mul_le_mul_left (d+k+1) h
      omega
  have hr : 0 < r := by omega
  have hu : w x = 1 := by omega
  have hu' := H.unit x mem hu
  rw [hu,Nat.mul_one]
  cases hp with
  | start =>
    by_cases hl : k+3 ≤ r
    · exact ⟨2,.warm (lastE ht₁ hr) (long H ht₁ hl),by omega⟩
    · exact ⟨_,.cold (lastE ht₁ hr),by omega⟩
  | cold he =>
    obtain ⟨Q,hQ,h₁,_⟩ := cleanStep H hu' hr he
    exact ⟨Q,hQ,h₁⟩
  | warm he hl =>
    have hshort : r ≤ k+3 := by
      apply Nat.le_of_not_gt
      intro h
      apply hl x hu' (List.replicate (r-(k+4)) e ++ ys)
      rw [List.cons_append,← List.append_assoc,← repAdd,Nat.add_sub_of_le h]
    obtain ⟨Q,hQ,_,h₂⟩ := cleanStep H hu' hr he
    exact ⟨Q,hQ,h₂ hshort⟩
  | full ha hb =>
    rcases hu' with rfl | rfl
    · exact (ha _ rfl).elim
    · cases r with
      | zero => omega
      | succ i =>
        exact (hb (List.replicate i e ++ ys) (by simp [List.replicate_succ])).elim

theorem suffixBound (ys : List α) (P : Nat) (ht : TailOf ys xs)
    (hy : Ready e ys) (hp : Credit e a b xs d k ys P) :
    2*ys.length ≤ (d+k+1)*(ys.map w).sum + P := by
  cases hys : ys with
  | nil => simp
  | cons x t =>
    obtain ⟨r,z,hz,hready⟩ := peel e t
    have hx := hy x t hys
    rw [hys] at ht hp
    subst t
    obtain ⟨Q,hQ,hs⟩ := advance H ht hx hp
    have ht' : TailOf z xs := dropHead (x :: List.replicate r e) ht
    have ih := suffixBound z Q ht' hready hQ
    simp only [List.length_cons,List.length_append,List.length_replicate,List.map_cons,
      List.map_append,List.sum_cons,List.sum_append,runCost H.zero,Nat.zero_add]
    rw [Nat.mul_add (d+k+1)]
    omega
termination_by ys.length
decreasing_by
  rw [hys,List.length_cons,List.length_append,List.length_replicate]
  omega

theorem cap : 2*(xs.length+1) ≤ (d+k+1)*(xs.map w).sum + 2*d + 4 := by
  obtain ⟨r,z,hz,hready⟩ := peel e xs
  have ht : TailOf (List.replicate r e ++ z) xs := ⟨[],hz⟩
  have ht' := dropHead _ ht
  have hrd := maxRun H ht
  have hg := H.gap
  rw [hz]
  simp only [List.length_append,List.length_replicate,List.map_append,
    List.sum_append,runCost H.zero,Nat.zero_add]
  by_cases hl : k+3 ≤ r
  · have h := suffixBound H z _ ht' hready (.warm (lastE ht (by omega)) (long H ht hl))
    omega
  · have h := suffixBound H z _ ht' hready .start
    omega

end Cross.Swing
#print axioms Cross.Swing.cap

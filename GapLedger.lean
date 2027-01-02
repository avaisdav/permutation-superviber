import GapDraft

/-! Note VII. A suffix induction for the seven forbidden factors.
This is a draft pending Lean elaboration. -/
namespace Cross.Gap
open MixedStrips
set_option maxHeartbeats 4000000

variable {α : Type}

def bar (e x : α) (d : ℕ) (tail : List α) : ℕ → List α
  | 0 => tail
  | i+1 => x :: (List.replicate (d-1) e ++ bar e x d tail i)

def Stops (pat ys : List α) : Prop := ∀ z, ys ≠ pat ++ z

def TailOf (ys xs : List α) : Prop := ∃ p, xs = p ++ ys

variable {e a b x : α} {m d : ℕ} {w : α → ℕ} {xs ys zs : List α}

lemma dropHead (p : List α) (h : TailOf (p ++ ys) xs) : TailOf ys xs := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q ++ p, by rw [List.append_assoc,hq]⟩

lemma noHead {pat : List α} (h : ¬ Packing.Factor pat xs) (ht : TailOf ys xs) :
    Stops pat ys := by
  obtain ⟨p,hp⟩ := ht
  intro z hz
  exact h ⟨p,z,by simp only [hp,hz,List.append_assoc]⟩

lemma stripHead (p : List α) {pat : List α}
    (h : Stops (p ++ pat) (p ++ ys)) : Stops pat ys := by
  intro z hz
  apply h z
  rw [hz,List.append_assoc]

lemma descend {t : List α} {i : ℕ}
    (h : Stops (bar e x d t (i+1)) (x :: (List.replicate (d-1) e ++ ys))) :
    Stops (bar e x d t i) ys := by
  intro z hz
  apply h z
  simp [bar,hz,List.append_assoc]

def Ready (e : α) (ys : List α) : Prop := ∀ x t, ys = x :: t → x ≠ e

lemma peel (e : α) (ys : List α) :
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

structure Rules (e a b : α) (w : α → ℕ) (m d : ℕ) (xs : List α) : Prop where
  hm : 5 ≤ m
  hd : 6 ≤ d
  zero : w e = 0
  pos : ∀ x ∈ xs, x ≠ e → 1 ≤ w x
  unit : ∀ x ∈ xs, w x = 1 → x=a ∨ x=b
  run : ¬ Packing.Factor (List.replicate (d+1) e) xs
  right : ¬ Packing.Factor (List.replicate d e ++ [b,e]) xs
  aa : ¬ Packing.Factor (e :: a :: (List.replicate d e ++ [a])) xs
  ba : ¬ Packing.Factor (b :: (List.replicate d e ++ [a])) xs
  cut : ¬ Packing.Factor (a :: (List.replicate (d-1) e ++ [b,e])) xs
  banA : ¬ Packing.Factor (bar e a d [a] m) xs
  banB : ¬ Packing.Factor (bar e b d [b,e] 3) xs

inductive Credit (e a b : α) (m d : ℕ) (ys : List α) : ℚ → Prop
  | loose : Credit e a b m d ys (4 * width m)
  | dead (ha : Stops [a,e] ys) (hb : Stops [b,e] ys) : Credit e a b m d ys 0
  | live (u v : ℕ) (sw : v=0 ∨ u=m)
      (ha : Stops (bar e a d [a] u) ys)
      (hb : Stops (bar e b d [b,e] v) ys)
      (haa : Stops (a :: (List.replicate d e ++ [a])) ys) :
      Credit e a b m d ys (width m + u + v)

def score (m d : ℕ) (w : α → ℕ) (ys : List α) : ℚ :=
  width m * ys.length - (width m * d - 1) * (ys.map w).sum

lemma scoreRun (m d r : ℕ) (h : w e = 0) (ys : List α) :
    score m d w (List.replicate r e ++ ys) =
    width m * r + score m d w ys := by
  simp [score,List.map_replicate,List.sum_replicate,h] <;> ring

lemma scoreStep (m d r : ℕ) (h : w e = 0) (x : α) (ys : List α) :
    score m d w (x :: (List.replicate r e ++ ys)) =
    width m * ((r:ℚ)+1) - (width m * d - 1) * w x + score m d w ys := by
  simp [score,List.map_replicate,List.sum_replicate,h] <;> ring

variable (H : Rules e a b w m d xs)
include H

lemma maxRun {r : ℕ} (ht : TailOf (List.replicate r e ++ ys) xs) : r ≤ d := by
  by_contra! h
  apply noHead H.run ht (List.replicate (r-(d+1)) e ++ ys)
  rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le h]

lemma afterRun {r : ℕ} (ht : TailOf (List.replicate r e ++ ys) xs) (hr : 0 < r) :
    Stops (a :: (List.replicate d e ++ [a])) ys := by
  have he : TailOf ([e] ++ ys) xs := by
    apply dropHead (List.replicate (r-1) e)
    rw [← List.append_assoc,show [e] = List.replicate 1 e from rfl,
      ← List.replicate_add,Nat.sub_add_cancel hr]
    exact ht
  exact stripHead [e] (noHead H.aa he)

lemma reset {r : ℕ} (ht : TailOf (List.replicate r e ++ ys) xs) (hr : 0 < r) :
    Credit e a b m d ys (width m + m + (3:ℕ)) := by
  have ht' := dropHead _ ht
  exact .live m 3 (.inr rfl) (noHead H.banA ht') (noHead H.banB ht') (afterRun H ht hr)

lemma wide : 8 ≤ width m := by
  have hm : (5:ℚ) ≤ m := by exact_mod_cast H.hm
  unfold width
  linarith

lemma advance {r : ℕ} {P : ℚ}
    (ht : TailOf (x :: (List.replicate r e ++ ys)) xs)
    (hx : x ≠ e)
    (hp : Credit e a b m d (x :: (List.replicate r e ++ ys)) P) :
    ∃ Q, Credit e a b m d ys Q ∧
      width m * ((r:ℚ)+1) - (width m*d - 1) * w x + Q ≤ P := by
  have mem : x ∈ xs := by
    obtain ⟨p,he⟩ := ht
    rw [he]
    simp
  have hw := H.pos x mem hx
  have ht₁ : TailOf (List.replicate r e ++ ys) xs := dropHead [x] ht
  have ht₂ := dropHead _ ht₁
  have hrd := maxRun H ht₁
  have hM := wide H
  have hM₀ : 0 ≤ width m := by linarith
  have hd : (6:ℚ) ≤ d := by exact_mod_cast H.hd
  have hmd : 6 * width m ≤ width m * d := by nlinarith
  have hrq : (r:ℚ) ≤ d := by exact_mod_cast hrd
  have hrm := mul_le_mul_of_nonneg_left hrq hM₀
  have hP : 0 ≤ P := by
    cases hp with
    | loose => linarith
    | dead => exact le_rfl
    | live u v => exact add_nonneg (add_nonneg hM₀ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_cases bad : r=0 ∨ 2 ≤ w x
  · refine ⟨_,.loose,?_⟩
    have hbase : 0 ≤ width m * d - 1 := by linarith
    rcases bad with h | h
    · subst r
      have hq : (1:ℚ) ≤ w x := by exact_mod_cast hw
      have hh := mul_le_mul_of_nonneg_left hq hbase
      rw [Nat.cast_zero]
      linarith only [hh,hP,hmd,hM]
    · have hq : (2:ℚ) ≤ w x := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_left hq hbase
      linarith only [hh,hP,hmd,hM,hrm]
  have hr : 0 < r := by omega
  have hu : w x = 1 := by omega
  have hx' := H.unit x mem hu
  rw [hu,Nat.cast_one,mul_one]
  have hstart : ∃ z, x :: (List.replicate r e ++ ys) = [x,e] ++ z := by
    cases r with
    | zero => omega
    | succ i => exact ⟨List.replicate i e ++ ys,by simp [List.replicate_succ]⟩
  cases hp with
  | loose =>
    refine ⟨_,reset H ht₁ hr,?_⟩
    push_cast
    unfold width at hM hrm ⊢
    linarith only [hM,hrm]
  | dead ha hb =>
    obtain ⟨z,hz⟩ := hstart
    rcases hx' with rfl | rfl
    · exact (ha z hz).elim
    · exact (hb z hz).elim
  | live u v sw ha hb haa =>
    have hu' : x=a → 0 < u := by
      intro h
      by_contra! hzero
      have : u=0 := by omega
      subst u
      subst x
      exact ha (List.replicate r e ++ ys) rfl
    have hv' : x=b → 0 < v := by
      intro h
      by_contra! hzero
      have : v=0 := by omega
      subst v
      subst x
      obtain ⟨z,hz⟩ := hstart
      exact hb z hz
    have huv : (1:ℚ) ≤ (u:ℚ)+v := by
      have : 1 ≤ u + v := by
        rcases hx' with h | h
        · have := hu' h
          omega
        · have := hv' h
          omega
      exact_mod_cast this
    by_cases hfull : r=d
    · subst r
      have noA : Stops [a] ys := by
        rcases hx' with h | h
        · subst x
          exact stripHead (a :: List.replicate d e) haa
        · subst x
          exact stripHead (b :: List.replicate d e) (noHead H.ba ht)
      have noB : Stops [b,e] ys := stripHead (List.replicate d e) (noHead H.right ht₁)
      refine ⟨0,.dead (fun z hz => noA (e::z) hz) noB,?_⟩
      linarith only [huv]
    by_cases hnear : r=d-1
    · subst r
      have hnext := afterRun H ht₁ hr
      rcases hx' with h | h
      · have hu₀ := hu' h
        subst x
        cases u with
        | zero => omega
        | succ i =>
          have hcut : Stops [b,e] ys :=
            stripHead (a :: List.replicate (d-1) e) (noHead H.cut ht)
          refine ⟨_,.live i 0 (.inl rfl) (descend ha) hcut hnext,?_⟩
          rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one,Nat.cast_succ,Nat.cast_zero]
          linarith only [Nat.cast_nonneg (α:=ℚ) v]
      · have hv₀ := hv' h
        have hem : u=m := by omega
        subst x
        subst u
        cases v with
        | zero => omega
        | succ j =>
          refine ⟨_,.live m j (.inr rfl) (noHead H.banA ht₂) (descend hb) hnext,?_⟩
          rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one,Nat.cast_succ]
          linarith
    · have hs : (r:ℚ)+2 ≤ d := by exact_mod_cast (show r+2 ≤ d by omega)
      have hh := mul_le_mul_of_nonneg_left hs hM₀
      refine ⟨_,reset H ht₁ hr,?_⟩
      push_cast
      unfold width at hh ⊢
      linarith only [hh,huv]

lemma suffixBound (ys : List α) (P : ℚ) (ht : TailOf ys xs)
    (hy : Ready e ys) (hp : Credit e a b m d ys P) :
    score m d w ys ≤ P := by
  cases hys : ys with
  | nil =>
    have hM := wide H
    simp only [score,List.length_nil,List.map_nil,List.sum_nil,Nat.cast_zero,mul_zero,sub_zero]
    cases hp with
    | loose => linarith
    | dead => exact le_rfl
    | live u v => exact add_nonneg (add_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  | cons x t =>
    obtain ⟨r,z,hz,hready⟩ := peel e t
    have hx := hy x t hys
    rw [hys] at ht hp
    subst t
    obtain ⟨Q,hQ,hs⟩ := advance H ht hx hp
    have ht' : TailOf z xs := dropHead (x :: List.replicate r e) ht
    have ih := suffixBound z Q ht' hready hQ
    rw [scoreStep m d r H.zero]
    exact (add_le_add le_rfl ih).trans hs
termination_by ys.length
decreasing_by
  rw [hys,List.length_cons,List.length_append,List.length_replicate]
  omega

theorem cap :
    width m * ((xs.length:ℚ)+1) + (xs.map w).sum + 3 ≤
    width m * ((d:ℚ)*(((xs.map w).sum:ℚ)+1)+3) := by
  suffices hs : score m d w xs ≤ width m * d + 2 * width m - 3 by
    unfold score at hs
    linarith only [hs]
  obtain ⟨r,z,hz,hready⟩ := peel e xs
  have ht : TailOf (List.replicate r e ++ z) xs := ⟨[],hz⟩
  have ht' := dropHead _ ht
  have hrd := maxRun H ht
  have hM := wide H
  have hM₀ : 0 ≤ width m := by linarith
  rw [hz,scoreRun m d r H.zero]
  by_cases hzero : r=0
  · subst r
    have hs := suffixBound H z _ ht' hready .loose
    have hd : (6:ℚ) ≤ d := by exact_mod_cast H.hd
    rw [Nat.cast_zero]
    have hh := mul_le_mul_of_nonneg_left hd hM₀
    linarith only [hh,hs,hM]
  have hr : 0 < r := by omega
  by_cases hfull : r=d
  · subst r
    have hb : Stops [b,e] z := stripHead (List.replicate d e) (noHead H.right ht)
    have hs := suffixBound H z _ ht' hready
      (.live m 0 (.inl rfl) (noHead H.banA ht') hb (afterRun H ht hr))
    rw [Nat.cast_zero] at hs
    unfold width at hs ⊢
    linarith only [hs]
  · have hs := suffixBound H z _ ht' hready (reset H ht hr)
    have hh := mul_le_mul_of_nonneg_left
      (show (r:ℚ)+1 ≤ d by exact_mod_cast (show r+1 ≤ d by omega)) hM₀
    push_cast at hs
    unfold width at hs hh hM ⊢
    linarith only [hs,hh,hM]

end Cross.Gap
#print axioms Cross.Gap.cap

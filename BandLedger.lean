import GapLedger

/-! Note VIII. A single B cannot lie between two long runs.
A short run pays for the loss of all restrictions on the next gap. -/
namespace Cross.Band
open MixedStrips
open Cross.Gap (bar Stops TailOf dropHead noHead stripHead descend Ready peel)
set_option maxHeartbeats 4000000
variable {α : Type} {e a b x : α} {m d p : ℕ} {w : α → ℕ} {xs ys : List α}

def solo (e b : α) (p : ℕ) := List.replicate p e ++ (b :: List.replicate (p+1) e)

structure Rules (e a b : α) (w : α → ℕ) (m d p : ℕ) (xs : List α) : Prop where
  hm : 5 ≤ m
  hd : p+6 ≤ d
  hp : 1 ≤ p
  zero : w e = 0
  pos : ∀ x ∈ xs, x ≠ e → 1 ≤ w x
  unit : ∀ x ∈ xs, w x = 1 → x=a ∨ x=b
  run : ¬ Packing.Factor (List.replicate (d+1) e) xs
  aa : ¬ Packing.Factor (e :: a :: (List.replicate d e ++ [a])) xs
  banA : ¬ Packing.Factor (bar e a d [a] m) xs
  single : ¬ Packing.Factor (solo e b p) xs

def width (m : ℕ) : ℚ := m

inductive Credit (e a b : α) (m d p : ℕ) (ys : List α) : ℚ → Prop
  | loose : Credit e a b m d p ys (4 * width m)
  | dead (ha : Stops [a] ys) (hb : Stops (b :: List.replicate (p+1) e) ys) :
      Credit e a b m d p ys 0
  | live (u : ℕ) (ha : Stops (bar e a d [a] u) ys)
      (hb : Stops (b :: List.replicate (p+1) e) ys)
      (haa : Stops (a :: (List.replicate d e ++ [a])) ys) :
      Credit e a b m d p ys (width m + u)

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

variable (H : Rules e a b w m d p xs)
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


lemma noB {r : ℕ} (ht : TailOf (List.replicate r e ++ ys) xs) (hr : p ≤ r) :
    Stops (b :: List.replicate (p+1) e) ys := by
  have ht' : TailOf (List.replicate p e ++ ys) xs := by
    apply dropHead (List.replicate (r-p) e)
    rw [← List.append_assoc,← List.replicate_add,Nat.sub_add_cancel hr]
    exact ht
  exact stripHead (List.replicate p e) (noHead H.single ht')

lemma reset {r : ℕ} (ht : TailOf (List.replicate r e ++ ys) xs) (hr : p ≤ r) :
    Credit e a b m d p ys (width m + m) :=
  .live m (noHead H.banA (dropHead _ ht)) (noB H ht hr) (afterRun H ht (H.hp.trans hr))

lemma wide : 5 ≤ width m := by
  unfold width
  exact_mod_cast H.hm

lemma advance {r : ℕ} {P : ℚ}
    (ht : TailOf (x :: (List.replicate r e ++ ys)) xs)
    (hx : x ≠ e)
    (hp : Credit e a b m d p (x :: (List.replicate r e ++ ys)) P) :
    ∃ Q, Credit e a b m d p ys Q ∧
      width m * ((r:ℚ)+1) - (width m*d - 1) * w x + Q ≤ P := by
  have mem : x ∈ xs := by
    obtain ⟨p,he⟩ := ht
    rw [he]
    simp
  have hw := H.pos x mem hx
  have ht₁ : TailOf (List.replicate r e ++ ys) xs := dropHead [x] ht
  have hrd := maxRun H ht₁
  have hM := wide H
  have hM₀ : 0 ≤ width m := by linarith
  have hd : (6:ℚ) ≤ d := by exact_mod_cast (show 6 ≤ d by have := H.hd; omega)
  have hmd : 6 * width m ≤ width m * d := by nlinarith
  have hrq : (r:ℚ) ≤ d := by exact_mod_cast hrd
  have hrm := mul_le_mul_of_nonneg_left hrq hM₀
  have hP : 0 ≤ P := by
    cases hp with
    | loose => linarith
    | dead => exact le_rfl
    | live u => exact add_nonneg hM₀ (Nat.cast_nonneg _)
  have hgap := H.hd
  by_cases bad : r ≤ p ∨ 2 ≤ w x
  · refine ⟨_,.loose,?_⟩
    have hbase : 0 ≤ width m * d - 1 := by linarith
    rcases bad with h | h
    · have hq : (1:ℚ) ≤ w x := by exact_mod_cast hw
      have hh := mul_le_mul_of_nonneg_left hq hbase
      have hs : (r:ℚ)+6 ≤ d := by exact_mod_cast (show r+6 ≤ d by omega)
      have hshort := mul_le_mul_of_nonneg_left hs hM₀
      linarith only [hh,hP,hshort,hM]
    · have hq : (2:ℚ) ≤ w x := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_left hq hbase
      linarith only [hh,hP,hmd,hM,hrm]
  have hr : p+1 ≤ r := by omega
  have hu : w x = 1 := by omega
  have hx' := H.unit x mem hu
  rw [hu,Nat.cast_one,mul_one]
  have forceA (hb : Stops (b :: List.replicate (p+1) e)
      (x :: (List.replicate r e ++ ys))) : x=a := by
    refine hx'.resolve_right ?_
    intro he
    apply hb (List.replicate (r-(p+1)) e ++ ys)
    rw [he,List.cons_append,← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le hr]
  cases hp with
  | loose =>
    refine ⟨_,reset H ht₁ (by omega),?_⟩
    unfold width at hM hrm ⊢
    linarith only [hM,hrm]
  | dead ha hb =>
    have he := forceA hb
    subst x
    exact (ha (List.replicate r e ++ ys) rfl).elim
  | live u ha hb haa =>
    have he := forceA hb
    subst x
    cases u with
    | zero => exact (ha (List.replicate r e ++ ys) rfl).elim
    | succ i =>
      have hnext := noB H ht₁ (by omega)
      rw [Nat.cast_succ]
      by_cases hfull : r=d
      · subst r
        have hn : Stops [a] ys := stripHead (a :: List.replicate d e) haa
        refine ⟨0,.dead hn hnext,?_⟩
        linarith only [Nat.cast_nonneg (α:=ℚ) i]
      by_cases hnear : r=d-1
      · subst r
        refine ⟨_,.live i (descend ha) hnext (afterRun H ht₁ (by omega)),?_⟩
        rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
        linarith
      · have hs : (r:ℚ)+2 ≤ d := by exact_mod_cast (show r+2 ≤ d by omega)
        have hh := mul_le_mul_of_nonneg_left hs hM₀
        refine ⟨_,reset H ht₁ (by omega),?_⟩
        unfold width at hh ⊢
        linarith only [hh,Nat.cast_nonneg (α:=ℚ) i]

lemma suffixBound (ys : List α) (P : ℚ) (ht : TailOf ys xs)
    (hy : Ready e ys) (hp : Credit e a b m d p ys P) :
    score m d w ys ≤ P := by
  cases hys : ys with
  | nil =>
    have hM := wide H
    simp only [score,List.length_nil,List.map_nil,List.sum_nil,Nat.cast_zero,mul_zero,sub_zero]
    cases hp with
    | loose => linarith
    | dead => exact le_rfl
    | live u => exact add_nonneg (by linarith) (Nat.cast_nonneg _)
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
    width m * ((xs.length:ℚ)+1) + (xs.map w).sum ≤
    width m * ((d:ℚ)*(((xs.map w).sum:ℚ)+1)+3) := by
  suffices hs : score m d w xs ≤ width m * d + 2 * width m by
    unfold score at hs
    linarith only [hs]
  obtain ⟨r,z,hz,hready⟩ := peel e xs
  have ht : TailOf (List.replicate r e ++ z) xs := ⟨[],hz⟩
  have ht' := dropHead _ ht
  have hrd := maxRun H ht
  have hM := wide H
  have hM₀ : 0 ≤ width m := by linarith
  rw [hz,scoreRun m d r H.zero]
  by_cases h : p ≤ r
  · have hs := suffixBound H z _ ht' hready (reset H ht h)
    have hh := mul_le_mul_of_nonneg_left (show (r:ℚ) ≤ d by exact_mod_cast hrd) hM₀
    unfold width at hs hh ⊢
    linarith only [hs,hh]
  · have hs := suffixBound H z _ ht' hready .loose
    have hd := H.hd
    have hh := mul_le_mul_of_nonneg_left
      (show (r:ℚ)+6 ≤ d by exact_mod_cast (show r+6 ≤ d by omega)) hM₀
    linarith only [hs,hh,hM]

end Cross.Band
#print axioms Cross.Band.cap

import DirectedPacking
import pairs.CompletedFactors

/-!
A second return in the 3m+3 branch. The chunk encoding, directed collision
and transfer are those in the bundled proof of Bucciotti's bound 65.
The walk below charges every interior chunk except a single type A.
-/
namespace Peak
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking (priceP priceT score)
set_option maxHeartbeats 900000

def A (m : ℕ) := Chunk.pair (twoMax m - 1) (twoThreshold m - 2)
def fee (m : ℕ) : ℚ := if m = 4 then 1 else 2
def mark (m : ℕ) (x : Chunk) : ℚ := if x = A m then 0 else fee m
abbrev lastLen : Chunk → ℕ
  | .single x => x
  | .pair _ y => y
def reserve (m : ℕ) (x : Chunk) : ℚ := if lastLen x ≤ m+1 then 4 else 0

theorem fee_bounds (m : ℕ) (hm : 4 ≤ m) :
    1 ≤ fee m ∧ fee m ≤ 2 ∧ fee m ≤ (m : ℚ) - 3 := by
  unfold fee
  split
  · subst m; norm_num
  · have : (5:ℚ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
    refine ⟨by norm_num, le_rfl, ?_⟩
    linarith

theorem local_step (m : ℕ) (hm : 4 ≤ m) (x : Chunk) (hx : TwoInterior m x) :
    mark m x + reserve m x ≤ score m x +
      (if DirectedPacking.right m x then 4 else 0) := by
  have hv : 2*m + 9 ≤ twoThreshold m := by unfold twoThreshold; nlinarith
  have hd : twoMax m = twoThreshold m + m := by unfold twoMax twoThreshold; ring
  have ht := twoMean_threshold m (by omega)
  have hh := twoMean_twice m
  obtain ⟨_, h2, h3⟩ := fee_bounds m hm
  have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
  cases x with
  | single a =>
    change a ≤ twoThreshold m at hx
    simp [mark, A, reserve, lastLen, score, DirectedPacking.right, Chunk.tile, Tile.loss]
    split
    · have h : (a:ℚ)+2 ≤ twoThreshold m := by exact_mod_cast (show a+2 ≤ twoThreshold m by omega)
      linarith
    · have h : (a:ℚ) ≤ twoThreshold m := by exact_mod_cast hx
      linarith
  | pair a b =>
    change a ≤ twoMax m ∧ twoThreshold m < a ∧ b ≤ twoThreshold m - 1 ∧
      (twoThreshold m + 2 ≤ a → b ≤ twoThreshold m - 2) at hx
    have hsum : a+b ≤ twoMax m + (twoThreshold m-2) := by omega
    have hsum' : (a:ℚ)+b ≤ (twoMax m:ℚ) + ((twoThreshold m-2:ℕ):ℚ) := by exact_mod_cast hsum
    have hmark : mark m (.pair a b) ≤ 2 := by unfold mark; split <;> linarith
    simp only [score, Chunk.tile, Tile.loss, Nat.cast_ofNat, reserve, lastLen]
    by_cases hb : b ≤ m+1
    · have h : (a:ℚ)+b+4 ≤ (twoMax m:ℚ) + ((twoThreshold m-2:ℕ):ℚ) := by
        exact_mod_cast (show a+b+4 ≤ twoMax m + (twoThreshold m-2) by omega)
      rw [ite_eq_left hb]; split <;> linarith
    rw [ite_eq_right hb]
    split
    · linarith
    next hr =>
      simp only [DirectedPacking.right, Chunk.pair.injEq] at hr
      by_cases he : a = twoMax m-1 ∧ b = twoThreshold m-2
      · have h : (a:ℚ)+b+1 ≤ (twoMax m:ℚ) + ((twoThreshold m-2:ℕ):ℚ) := by
          exact_mod_cast (show a+b+1 ≤ twoMax m + (twoThreshold m-2) by omega)
        rw [mark, ite_eq_left (show Chunk.pair a b = A m by simp [A, he.1, he.2])]
        linarith
      · have h : (a:ℚ)+b+2 ≤ (twoMax m:ℚ) + ((twoThreshold m-2:ℕ):ℚ) := by
          exact_mod_cast (show a+b+2 ≤ twoMax m + (twoThreshold m-2) by omega)
        linarith

def Edges (m : ℕ) (xs : List Chunk) : Prop := ∀ pre a b post,
  xs = pre ++ a :: b :: post → DirectedPacking.right m b → lastLen a ≤ m+1

theorem walk (m : ℕ) (hm : 4 ≤ m) (x : Chunk) (xs : List Chunk)
    (hi : ∀ a ∈ xs, TwoInterior m a) (he : Edges m (x::xs)) :
    (xs.map (mark m)).sum ≤ (xs.map (score m)).sum + reserve m x := by
  induction xs generalizing x with
  | nil => simp [reserve]; split <;> norm_num
  | cons a xs ih =>
    have hl := local_step m hm a (hi a (by simp))
    have h := ih a (fun z hz => hi z (by simp [hz]))
      (fun pre b c post h => he (x :: pre) b c post (by simp [h]))
    have hpay : (if DirectedPacking.right m a then (4:ℚ) else 0) ≤ reserve m x := by
      unfold reserve
      split
      next hr => rw [ite_eq_left (he [] x a xs rfl hr)]
      · split <;> norm_num
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem total (m : ℕ) (hm : 4 ≤ m) (xs : List Chunk)
    (hi : ∀ a ∈ xs, TwoInterior m a) (he : Edges m xs) :
    (xs.map (mark m)).sum ≤ (xs.map (score m)).sum + 4 := by
  cases xs with
  | nil => norm_num
  | cons a xs =>
    have hl := local_step m hm a (hi a (by simp))
    have h := walk m hm a xs (fun z hz => hi z (by simp [hz])) he
    simp only [List.map_cons, List.sum_cons]
    split at hl <;> linarith


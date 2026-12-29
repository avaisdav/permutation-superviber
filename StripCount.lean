import TwoSidedTransfer
/-!
A stability estimate for the two-sided ledger. Runs of size d-1 followed by
a unit gap can come in two types. Their order matters, so the argument keeps
the literal block list until the last counting step.
-/
namespace Strip
open MixedStrips MixedStrips.TwoSided MixedStrips.Packing _root_.ChainReturns
set_option maxHeartbeats 1000000

def bad (d : ℕ) (x : Run) : ℕ :=
  if x.size = d-1 ∧ x.afterCost = 1 then 0 else 1

theorem byFulls (d : ℕ) (hd : 6 ≤ d) (xs : List Run)
    (hs : ∀ x ∈ xs, x.size ≤ d) (hc : ∀ x ∈ xs, 1 ≤ x.afterCost) :
    mass xs + (xs.map (bad d)).sum + 4*zeros xs ≤
      (d-1)*xs.length + 2*fulls d xs + extraGapCost xs := by
  induction xs with
  | nil => simp [mass,zeros,fulls,extraGapCost]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hy := hc x (by simp)
    have ht := ih (fun z hz => hs z (by simp [hz])) (fun z hz => hc z (by simp [hz]))
    have hl : x.size + bad d x + 4*Zero x ≤ d-1 + 2*Full d x + (x.afterCost-1) := by
      simp only [bad,TwoSided.Zero,Full]; split_ifs <;> omega
    simp only [mass,zeros,fulls,extraGapCost,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem stable (d L : ℕ) (hd : 6 ≤ d) (xs : List Run)
    (hs : ∀ x ∈ xs, x.size ≤ d) (hc : ∀ x ∈ xs, 1 ≤ x.afterCost)
    (h : NoInteriorFull d xs) (hcost : (xs.map Run.afterCost).sum ≤ L+1) :
    mass xs + (xs.map (bad d)).sum ≤ (d-1)*(L+1)+4 := by
  have hf := full_count d xs hc h
  have hs' := byFulls d hd xs hs hc
  have he := extraGapCost_reserve xs hc
  have ht := Nat.mul_le_mul_left (d-1) (show extraGapCost xs+xs.length ≤ L+1 by omega)
  rw [Nat.mul_add] at ht
  have h5 := Nat.mul_le_mul_right (extraGapCost xs) (show 5 ≤ d-1 by omega)
  omega

theorem sorted {α : Type} (a b : α) (xs : List α)
    (h : ∀ x ∈ xs, x=a ∨ x=b) (hno : ¬ Factor [a,b] xs) :
    ∃ i j, xs = List.replicate i b ++ List.replicate j a := by
  induction xs with
  | nil => exact ⟨0,0,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,j,he⟩ := ih (fun z hz => h z (by simp [hz]))
      (fun hf => hno (factor_append_left [x] hf))
    rcases h x (by simp) with rfl|rfl
    · cases i with
      | zero => exact ⟨0,j+1,by simp [he,List.replicate_succ]⟩
      | succ i =>
        exact False.elim (hno ⟨[],List.replicate i b ++ List.replicate j x,
          by simp [he,List.replicate_succ]⟩)
    · exact ⟨i+1,j,by simp [he,List.replicate_succ]⟩

def unit {α : Type} (d : ℕ) (a : α) : Block α := ⟨d-1,some a⟩

theorem mono_bound {α : Type} (e a : α) (d r i : ℕ)
    {bs pre post : List (Block α)}
    (he : bs = pre ++ List.replicate i (unit d a) ++ post)
    (hn : ¬ Factor (emitAll e (List.replicate r (unit d a))) (emitAll e bs)) :
    i < r := by
  by_contra h
  apply hn
  refine ⟨emitAll e pre,emitAll e (List.replicate (i-r) (unit d a) ++ post),?_⟩
  have hrep : List.replicate i (unit d a) = List.replicate r (unit d a) ++
      List.replicate (i-r) (unit d a) := by rw [← List.replicate_add,Nat.add_sub_of_le (by omega)]
  rw [he,hrep]
  simp only [emitAll,List.flatMap_append,List.append_assoc]

theorem cut_factor {α : Type} (e a b : α) (d : ℕ) (hd : 2 ≤ d)
    {bs pre post : List (Block α)} {z : Block α} (hz : z.size = d-1)
    (he : bs = pre ++ unit d a :: unit d b :: z :: post) :
    Factor ([a] ++ List.replicate (d-1) e ++ [b] ++ [e]) (emitAll e bs) := by
  refine ⟨emitAll e pre ++ List.replicate (d-1) e,
    List.replicate (d-2) e ++ z.gap.toList ++ emitAll e post,?_⟩
  have hz' : List.replicate z.size e = e :: List.replicate (d-2) e := by
    rw [show z.size = d-2+1 by omega,List.replicate_succ]
  simp [he,emitAll,emit,unit,hz',List.append_assoc]

/-- Drop the last block of a zero interval. Each remaining block has an
actual gap and a following positive block. Thus B* A* is forced. -/
theorem short {α : Type} (e a b : α) (w : α → ℕ) (d u v : ℕ)
    (hd : 2 ≤ d) (hu : 0 < u) (_hv : 0 < v) (bs : List (Block α))
    (hvalid : Valid w bs)
    (hunit : ∀ x ∈ emitAll e bs, w x=1 → x=a ∨ x=b)
    (hcut : ¬ Factor ([a] ++ List.replicate (d-1) e ++ [b] ++ [e]) (emitAll e bs))
    (hA : ¬ Factor (emitAll e (List.replicate u (unit d a))) (emitAll e bs))
    (hB : ¬ Factor (emitAll e (List.replicate v (unit d b))) (emitAll e bs)) :
    ShortZeroRuns (u+v) (bs.map (fun t => (bad d (label w t):ℚ))) := by
  apply shortZeroRuns_of_map
  intro pre mid post he hz
  by_cases h : mid = []
  · simp [h]; omega
  let z := mid.getLast h
  let ys := mid.dropLast
  have hs : mid = ys ++ [z] := (List.dropLast_concat_getLast h).symm
  have hgood : ∀ t ∈ mid, t.size = d-1 ∧ (label w t).afterCost = 1 := by
    intro t ht
    have hx := hz t ht
    unfold bad at hx
    split at hx
    · exact ‹(label w t).size = d-1 ∧ (label w t).afterCost = 1›
    · norm_num at hx
  have htypes : ∀ t ∈ ys, t = unit d a ∨ t = unit d b := by
    intro t ht
    obtain ⟨l,r,ht'⟩ := List.append_of_mem ht
    have hm : t ∈ mid := by rw [hs]; simp [ht]
    have hbs : bs = (pre ++ l) ++ (t :: (r ++ z :: post)) := by
      rw [he,hs,ht']; simp [List.append_assoc]
    have hg : ∃ x, t.gap = some x := by
      rw [hbs] at hvalid
      have hl := valid_drop (by simp : t :: (r ++ z :: post) ≠ []) hvalid
      cases r with
      | nil => obtain ⟨⟨x,hx,_⟩,_⟩ := hl; exact ⟨x,hx⟩
      | cons y r => obtain ⟨⟨x,hx,_⟩,_⟩ := hl; exact ⟨x,hx⟩
    obtain ⟨x,hx⟩ := hg
    obtain ⟨hsize,hcost⟩ := hgood t hm
    have hw : w x = 1 := by simpa [label,hx] using hcost
    have hmem := gap_mem e t (by rw [he]; simp [hm] : t∈bs) hx
    have hte : t = unit d x := by cases t; simp_all only [unit]
    rcases hunit x hmem hw with rfl|rfl
    · exact Or.inl hte
    · exact Or.inr hte
  have hno : ¬ Factor [unit d a,unit d b] ys := by
    rintro ⟨l,r,hy⟩
    apply hcut
    cases r with
    | nil =>
      apply cut_factor e a b d hd (pre:=pre++l) (post:=post) (hgood z (by rw [hs]; simp)).1
      rw [he,hs,hy]; simp [List.append_assoc]
    | cons x r =>
      apply cut_factor e a b d hd (pre:=pre++l) (post:=r++z::post)
        (hgood x (by rw [hs,hy]; simp)).1
      rw [he,hs,hy]; simp [List.append_assoc]
  obtain ⟨i,j,hy⟩ := sorted _ _ ys htypes hno
  have hi := mono_bound e b d v i (bs:=bs) (pre:=pre)
    (post:=List.replicate j (unit d a) ++ z::post)
    (by rw [he,hs,hy]; simp [List.append_assoc]) hB
  have hj := mono_bound e a d u j (bs:=bs) (pre:=pre++List.replicate i (unit d b))
    (post:=z::post) (by rw [he,hs,hy]; simp [List.append_assoc]) hA
  rw [hs,hy]; simp; omega

end Strip

import Sixteen
namespace Sixteen
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
set_option maxHeartbeats 1300000

theorem basic (xs : List ℕ) (h : ∀ x ∈ xs, x = 13 ∨ x ≤ 11) :
    xs.sum ≤ 13*xs.length ∧ (xs.sum+2 ≤ 13*xs.length ∨ xs = List.replicate xs.length 13) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hb,ht⟩ := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    simp only [List.sum_cons,List.length_cons,List.replicate_succ]
    refine ⟨by omega,?_⟩
    rcases ht with ht|ht
    · left; omega
    rcases ha with ha|ha
    · right; rw [ha]; exact congrArg (13::·) ht
    · left; omega

theorem core (xs : List ℕ) (h : ∀ x ∈ xs, x = 13 ∨ x ≤ 11) (hr : Rule xs) :
    6*xs.sum ≤ 76*xs.length+12 := by
  suffices ∀ k : ℕ, ∀ ys : List ℕ, ys.length = k → (∀ x ∈ ys, x=13 ∨ x≤11) →
      Rule ys → 6*ys.sum ≤ 76*ys.length+12 from this _ xs rfl h hr
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ys hk hy hz
    by_cases hsm : k ≤ 6
    · have := (basic ys hy).1; omega
    let l := ys.take 6
    let r := ys.drop 6
    have he : ys = l ++ r := (List.take_append_drop _ _).symm
    have hl : l.length = 6 := by simp [l,hk,show 6 ≤ k by omega]
    have hun : ys.length = l.length+r.length := by rw [← List.length_append,← he]
    have hrec (pre rest : List ℕ) (he' : ys = pre ++ rest) (hlt : rest.length < k) :
        6*rest.sum ≤ 76*rest.length+12 :=
      ih _ hlt rest rfl (fun t ht => hy t (by rw [he']; simp [ht]))
        (hz.middle (left:=pre) (right:=[]) (by simpa using he'))
    have hloc := basic l (fun x hx => hy x (by rw [he]; simp [hx]))
    rcases hloc.2 with h₁|h₁
    · have ht := hrec _ _ he (by omega)
      rw [he,List.sum_append,List.length_append]; omega
    rw [hl] at h₁
    have hrpos : 0 < r.length := by omega
    obtain ⟨z,zs,he'⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hrpos)
    have hx := hz [] z zs (by simp [he,he',h₁])
    rw [he',List.length_cons] at hun
    have ht := hrec (l++[z]) zs (by simp [he,he']) (by omega)
    rw [he,he',List.sum_append,List.sum_cons,List.length_append,List.length_cons]
    omega

def width : ℚ := 76/6
def edge : ℚ := 16/6

theorem group_bound {ls d pre post : List ℕ} {gs : List (List ℕ)}
    (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 (completedChains pat) d)
    (he : ls = pre ++ gs.flatten ++ post) (hp : post ≠ [])
    (hj : Joined 9 gs)
    (ha : ∀ x ∈ gs, Alternate 8 9 x ∨ Alternate 9 8 x)
    (hs : ∀ x ∈ gs, x.length ≤ 13) :
    (gs.flatten.length:ℚ) ≤ width*gs.length+edge := by
  have h : 6*(gs.map List.length).sum ≤ 76*gs.length+16 := by
    have hr := rule hreal hcap he hp hj ha
    cases gs with
    | nil => simp
    | cons a as' =>
      have h₁ := hs a (by simp)
      by_cases hz : as' = []
      · subst as'; simp; omega
      obtain ⟨l,z,hl⟩ : ∃ l z, as' = l ++ [z] :=
        ⟨_,_,(List.dropLast_concat_getLast hz).symm⟩
      subst as'
      have h₂ := hs z (by simp)
      have hg : ∀ x ∈ l.map List.length, x = 13 ∨ x ≤ 11 := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨u,v,hu⟩ := List.append_of_mem hy
        have hm : y ∈ a :: (l ++ [z]) := by simp [hy]
        by_cases hy' : y.length = 13
        · exact Or.inl hy'
        exact Or.inr (short_internal_loses_two (b:=9) (R:=7) (by decide) hj
          (before:=a::u) (after:=v++[z]) (x:=y) (by simp [hu,List.append_assoc])
          (by simp) (by simp) (by have := hs y hm; omega) (ha y hm))
      have hc := core _ hg (hr.middle (left:=[a.length]) (right:=[z.length]) (by simp))
      simp at hc ⊢
      omega
  rw [List.length_flatten]
  have h' : 6*((gs.map List.length).sum:ℚ) ≤ 76*(gs.length:ℚ)+16 := by exact_mod_cast h
  unfold width edge; linarith
end Sixteen
#print axioms Sixteen.group_bound

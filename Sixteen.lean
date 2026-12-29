import ReturnBound
import PaidBranchEntry

/-!
A right extension of the six-copy collision at n = 16.
We keep the old slot detector, alternation decomposition, and endpoint
transfer. The extension needs only three more chains, instead of 13.
-/
namespace Sixteen
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
open GeneralAlt.CollisionFormula
set_option maxRecDepth 90000
set_option maxHeartbeats 3000000

def pat := (List.replicate 6 (piece 9 7)).flatten ++ [8,9,8]

theorem hit : collision (15-7) (completedChains pat) := by
  refine ⟨(⟨0, by decide⟩, 1, 1), (⟨677, by decide⟩, 0, 0), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def Rule (xs : List ℕ) : Prop :=
  ∀ l y r, xs = l ++ List.replicate 6 13 ++ y :: r → y ≤ 2

theorem rule {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 (completedChains pat) d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined 9 xs)
    (halt : ∀ x ∈ xs, Alternate 8 9 x ∨ Alternate 9 8 x) :
    Rule (xs.map List.length) := by
  intro left y right heq
  have heq' : xs.map List.length = left ++ (List.replicate 6 13 ++ y::right) := by
    simpa only [List.append_assoc] using heq
  obtain ⟨ls₁, rest, hs, _, hrest⟩ := List.map_eq_append_iff.mp heq'
  obtain ⟨mid, tail, hrst, hmid, htail⟩ := List.map_eq_append_iff.mp hrest
  cases tail with
  | nil => contradiction
  | cons z zs =>
    have hy : z.length = y := (List.cons.inj htail).1
    have hsplit : xs = ls₁ ++ mid ++ z :: zs := by simp [hs,hrst,List.append_assoc]
    have hl : mid.length = 6 := by simpa using congrArg List.length hmid
    have hj : Joined 9 mid := by
      intro before after x w h
      apply hjoin (ls₁ ++ before) (after ++ z::zs)
      simp [hsplit,h,List.append_assoc]
    have hf : ∀ x ∈ mid, x.length = 13 ∧ (Alternate 8 9 x ∨ Alternate 9 8 x) := by
      intro x hx
      have hm : x.length ∈ List.replicate 6 13 := hmid ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
      exact ⟨(List.mem_replicate.mp hm).2,halt x (by simp [hsplit,hx])⟩
    have hw := full_joined_group (b:=9) (R:=7) (by decide) (by decide) (by omega) hj hf
    rw [hl] at hw
    have hhead : z.head? = some 8 := by
      have he' : xs = (ls₁ ++ List.replicate 5 (piece 9 7)) ++ piece 9 7 :: z :: zs := by
        rw [hsplit,hw,show List.replicate 6 (piece 9 7) =
          List.replicate 5 (piece 9 7) ++ [piece 9 7] by rfl]
        simp [List.append_assoc]
      exact (hjoin _ _ _ _ he').2
    by_contra hn
    have hz := halt z (by simp [hsplit])
    obtain ⟨t,ht⟩ : ∃ t, z = [8,9,8] ++ t := by
      match z with
      | [] | [_] | [_,_] => simp at hy; omega
      | a::b::c::t =>
        simp [Alternate] at hz
        simp at hhead
        exact ⟨t,by simp; omega⟩
    have he' : ls = (pre ++ ls₁.flatten) ++ pat ++ (t ++ zs.flatten ++ post) := by
      rw [he,hsplit,hw,ht]
      simp [pat,List.append_assoc]
    apply hcap
    apply hreal
    rw [he']
    exact completedChains_factor _ _ _ (by decide) (by simp [hp])

theorem Rule.middle {xs left mid right : List ℕ} (h : Rule xs)
    (he : xs = left ++ mid ++ right) : Rule mid := by
  intro l y r e
  apply h (left ++ l) y (r ++ right)
  rw [he,e]
  simp [List.append_assoc]


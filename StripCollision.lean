import TwoSidedTransfer
/-!
A leading cell can be removed from the right exclusion of MixedPatterns.
The same two slots are still present, with their normalizations translated
by a common left factor G.
-/
namespace Strip
open MixedStrips MixedStrips.TwoSided
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationBounds.ChainReturns
open _root_.ChainReturns
set_option maxHeartbeats 1100000

def cut (b c R : ℕ) :=
  leftUnit b c ++ repeatedCells (eff b c) (R-2) ++ rightUnit b c

theorem reinstate (b c R : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ R) :
    beforeRight b c R = [false] ++ cut b c R := by
  unfold beforeRight strip
  rw [show R-1=R-2+1 by omega, repeatedCells]
  have he : eff b c = [false] ++ leftUnit b c := by
    simp only [eff,leftUnit,completedPair,completedChain]
    rw [show b-1=b-1-1+1 by omega]
    simp [List.replicate_succ]
  nth_rw 1 [he]
  simp only [cut,List.append_assoc]

section
variable (v b c R : ℕ)
local notation "G" => cellG (v+7) (by omega)
local notation "H" => cellRho (v+7) (by omega)
local notation "N" => cellNormalization (v+7) (by omega)

theorem inverse_cut (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 2 ≤ R)
    (horder : (H*G^c*H*G^b)^R=1) :
    (N (cut b c R))⁻¹ = G*(H*G*H⁻¹) := by
  have hz := inverse_beforeRight v b c R (by omega) hc (by omega) horder
  have he : N [false] = G := by
    simp
  rw [reinstate b c R hb hr,cellNormalization_append,he,mul_inv_rev] at hz
  rw [← hz]; group

theorem collision (hb : 3 ≤ b) (hc : 2 ≤ c) (hr : 2 ≤ R)
    (hpred : G^b=G⁻¹) (horder : (H*G^c*H*G^b)^R=1)
    {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (cut b c R ++ eff b c) seg.deficitString := by
  have ht : ∃ t, cut b c R = List.replicate (b-2) false ++ true :: t := by
    refine ⟨completedChain c ++ repeatedCells (eff b c) (R-2) ++ rightUnit b c,?_⟩
    simp [cut,leftUnit,completedPair,completedChain,List.append_assoc,Nat.sub_sub]
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := pair_starts_false (b:=b) (c:=c) (by omega)
  have hp₁ : cut b c R ++ eff b c =
      List.replicate (b-2) false ++ true :: (t ++ eff b c) := by
    simp [ht,List.append_assoc]
  have hp₂ : cut b c R ++ eff b c = cut b c R ++ false :: u := by rw [eff,hu]
  apply exclusion seg _ _ _ _ _ _ _ hp₁ hp₂ 0 1 (v+7-4) 0
    (by simp) (by simp) (by simp) (by simp)
  · rw [ht,cellWord_append]
    simp
  · intro i
    change ((N (List.replicate (b-2) false))⁻¹) (index 0 (v+7-4) i) =
      ((N (cut b c R))⁻¹) (index 1 0 i)
    rw [cellNormalization_replicate_false,replica_prev2 G b (by omega) hpred,
      inverse_cut v b c R (by omega) hc hr horder,← turn_short_to_full]
    have h : G^3 * turn (v+7) (by omega) = G*(H*G*H⁻¹) := by
      unfold turn transfer
      group
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun f : Equiv.Perm (Fin (v+8)) => f (index 1 0 i)) h
end

theorem actual_cut (m : ℕ) (hm : 3 ≤ m)
    {k : ℕ} (heq : k=3*m+2) {hk : 7 ≤ k} {p : OverlapPath k}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (3*m-1) (cut (onePeriod m-1) (m-1) (returnOne m) ++
        eff (onePeriod m-1) (m-1)) seg.deficitString := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
  have hk' : k=v+8 := by omega
  subst hk'
  have hS : v+7=3*m+1 := by omega
  have hb0 : 3*3 ≤ m*(2*m+1) := Nat.mul_le_mul hm (by omega)
  have hb : 3 ≤ onePeriod m-1 := by unfold onePeriod; omega
  have hc : 2 ≤ m-1 := by omega
  have hr := returnOne_ge_two m hm
  have hn : 7 ≤ 3*m+1 := by omega
  have hpG : (cellG (3*m+1) hn)^(onePeriod m-1) = (cellG (3*m+1) hn)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    have hpos : 1 ≤ onePeriod m := by unfold onePeriod; nlinarith
    rw [← pow_succ,Nat.sub_add_cancel hpos,onePeriod]
    exact cellG_return_residue1 m hn
  have hret := efficientOne_completed_pair_return m hm hn
  have transport (s : ℕ) (he : s = 3*m+1) (hs : 7 ≤ s) :
      (cellG s hs)^(onePeriod m-1) = (cellG s hs)⁻¹ ∧
      (cellRho s hs * (cellG s hs)^(m-1) * cellRho s hs *
        (cellG s hs)^(onePeriod m-1))^returnOne m = 1 := by
    subst s
    exact ⟨hpG, hret⟩
  have ⟨hpred,horder⟩ := transport (v+7) hS (by omega)
  rw [show 3*m-1=v+5 by omega]
  exact collision v _ _ _ hb hc hr hpred horder seg

end Strip
#print axioms Strip.actual_cut

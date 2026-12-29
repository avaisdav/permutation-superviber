import TwoSidedEntry
import SixteenCount
/-!
Adapt the rational ledger of ReturnLedger and the chain transfer of
PaidBranchFinish to a single alphabet size. The group estimate is
Sixteen.group_bound. Both numerical parameters are rational.
-/
namespace Sixteen
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns PaidMotif
open Descent (interceptPrice slope toPrices)
set_option maxHeartbeats 1500000

theorem weighted (b R : ℕ) (hb : b=9) (hr : R=7)
    {ls pre post mid d : List ℕ} (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 (completedChains pat) d) (hp : post ≠ [])
    (he : ls = pre ++ mid ++ post)
    (hsize : ∀ g ∈ mid.splitBy (groupRel b), ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    let U := badChars b mid
    let J := edgeCount (nearEdge b) mid
    let Z := edgeCount (zeroEdge b) mid
    let C : ℚ := width
    let E : ℚ := edge
    (mid.length:ℚ) ≤ C*J+(C+E)*(U+Z+1)+U := by
  intro U J Z C E
  let gs := mid.splitBy (groupRel b)
  have hn (g) (hg : g ∈ gs) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hc (g) (hg : g ∈ gs) : g.IsChain (fun x y => groupRel b x y) :=
    List.isChain_of_mem_splitBy hg
  have hf : gs.flatten = mid := List.flatten_splitBy _ _
  have hlocal : ∀ g∈gs, g.length ≤
      C*(edgeCount (nearEdge b) g : ℚ) + (C+E)*(goodMark b g : ℚ) +
       (badChars b g : ℚ) := by
    intro g hm
    rcases good_chain_or_single b g (hn g hm) (hc g hm) with hh | ⟨x,rfl,hx⟩
    · obtain ⟨gl,gr,hg⟩ := List.mem_iff_append.mp hm
      have hmf : mid = gl.flatten ++ g ++ gr.flatten := by
        rw [← hf,hg]
        simp [List.append_assoc]
      have hl : ls = (pre ++ gl.flatten) ++ g ++ (gr.flatten ++ post) := by
        simp [he,hmf,List.append_assoc]
      have hc' := hc g hm
      subst b; subst R
      have HH := group_bound hreal hcap
        (gs := g.splitBy altRel) (pre:=pre++gl.flatten) (post:=gr.flatten++post)
        (by simpa using hl) (by simp [hp]) (joined_of_split hc' )
        (fun x hx => alternate_in_split hh hx) (hsize g hm)
      rw [List.flatten_splitBy,split_count _ _ (hn g hm),alt_edge_count 9 g hh hc'] at HH
      rw [mark_good 9 g hh,badChars_zero 9 g hh]
      dsimp [C,E]
      push_cast at HH
      linarith
    · simp [mark_single_bad b x hx,edgeCount,badChars,badChar,hx]
  have H := sum_group_bounds b 1 C E gs (by simpa only [one_mul] using hlocal)
  have HJ := edge_flatten (nearEdge b) gs
  have HU := sum_good_bad b gs hn hc
  rw [hf] at H HJ HU
  have hC : 0 ≤ C := by norm_num [C,width]
  have hE : 0 ≤ E := by norm_num [E,edge]
  have HJQ : ((gs.map (edgeCount (nearEdge b))).sum : ℚ) ≤ J := by
    dsimp [J]
    exact_mod_cast HJ
  have hG : goodCount b gs ≤ U+Z+1 := by
    by_cases hm : mid = []
    · simp [gs,goodCount,hm]
    · have ht := split_count (groupRel b) mid hm
      have hbnd := bad_edges_bound b mid
      change gs.length = _ at ht
      dsimp [U,Z]
      omega
  have HGQ : (goodCount b gs : ℚ) ≤ (U+Z+1 : ℕ) := by exact_mod_cast hG
  have dJ := mul_le_mul_of_nonneg_left HJQ hC
  have dG := mul_le_mul_of_nonneg_left HGQ (add_nonneg hC hE)
  dsimp [U] at *
  push_cast at dG ⊢
  linarith



theorem packingCount (b R : ℕ) (hb : b=9) (hr : R=7)
    {ls pre post d : List ℕ} (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 (completedChains pat) d) (hp : post ≠ [])
    (he : ls = pre ++ interior ls ++ post)
    (hbound : ∀ x∈ls, 1≤x ∧ x≤b) (htrap : FourChainTrap b ls)
    (halt : BoundedAlternation (2*R-1) (interiorLosses b ls)) :
    ((ls.length-2 : ℕ):ℚ) ≤
      (width) * ((2*lossMass b ls - (ls.length-3)+1 : ℕ):ℚ) + (edge) := by
  let B : ℚ := ordinaryBadCount b ls
  let W : ℚ := oneCount ls
  let A : ℚ := excessWitness b ls
  let U := badChars b (interior ls)
  let Z := edgeCount (zeroEdge b) (interior ls)
  let J := edgeCount (nearEdge b) (interior ls)
  let N := 2*lossMass b ls - (ls.length-3)+1
  have HS := weighted b R hb hr hreal hcap hp he
    (chain_piece_cap b R (by omega) (by omega) halt)
  change ((interior ls).length:ℚ) ≤ (width)*J + ((width)+(edge))*(U+Z+1)+U at HS
  rw [interior_length] at HS
  have hc : 0 ≤ width := by norm_num [width]
  have he0 : 0 ≤ edge := by norm_num [edge]
  have hU : (U:ℚ) ≤ B+W := by
    dsimp [U,B,W]
    rw [bad_chars_interior b ls (by omega) (fun x hx => (hbound x hx).2)]
    exact_mod_cast interiorLosses_removed b ls
  have hZ : (Z:ℚ) ≤ 2*W := by
    dsimp [Z,W]; rw [edge_zero_interior]
    exact_mod_cast doubleMax_count_le_twice_singletons ls hbound htrap
  have hJ : (J:ℚ) ≤ A := by
    dsimp [J,A]; rw [edge_near_interior]
    exact_mod_cast doubleNearMax_count_le_excess (b:=b) (by omega) ls
  have hpay := weighted_defect_payment (b:=b) (by omega) ls hbound htrap
  have hN : 2*B+8*W+A+1 ≤ (N:ℚ) := by
    have hm : 4 ≤ b-3 := by omega
    have hn := Nat.mul_le_mul_right (oneCount ls) (show 8 ≤ 2*(b-3) by omega)
    have ht : 2*ordinaryBadCount b ls + 8*oneCount ls + excessWitness b ls + 1 ≤ N := by
      dsimp [N]
      omega
    dsimp [B,W,A]
    exact_mod_cast ht
  have hB : edge+1 ≤ width := by norm_num [edge,width]
  have hW : 3*((edge))+1 ≤ 5*(width) := by norm_num [edge,width]
  have c := mul_le_mul_of_nonneg_left hJ hc
  have z := mul_le_mul_of_nonneg_left (show (U:ℚ)+Z+1≤B+3*W+1 by linarith)
    (add_nonneg hc he0)
  have n := mul_le_mul_of_nonneg_left hN hc
  have p := mul_le_mul_of_nonneg_right hB (show 0≤B by positivity)
  have ww := mul_le_mul_of_nonneg_right hW (show 0≤W by positivity)
  change ((ls.length-2 : ℕ):ℚ) ≤ (width)*(N:ℚ)+(edge)
  linarith

theorem sum16 {hk : 7 ≤ 16} {p : OverlapPath 16} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains 13 ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*interceptPrice 9 width edge +
      slope 9 width*((ls.length:ℚ)-1) := by
  have hpair : GeneralAlt.Both 5 7 := radius_both 5 (by decide)
  have hcap := GeneralAlt.CollisionFormula.excludes_at (n:=15) (by decide) hit segment
  let m := 5
  let R := 7
  have H := actual_segment_returnAvoidance (by decide : 7≤3*5) segment
  have hp' : period 15 = 10 := by decide
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  have hprice : (b:ℚ)+1 ≤ interceptPrice b width edge := by
    norm_num [m,b,interceptPrice,width,edge]
  have hprices : 4*(b:ℚ) ≤ 2*interceptPrice b width edge+slope b width := by
    norm_num [m,b,interceptPrice,width,edge,slope]
  by_cases htwo : 2≤ls.length
  · have hb := chain_bound_of_basic (by rw [hp']; omega) hreal hpos H.basic htwo
    rw [hp'] at hb
    by_cases hthree : 3≤ls.length
    · have ht := fourChainTrap_of_universal hreal (H.residueZero (by omega))
      rw [hp'] at ht
      have HH : BoundedAlternation (2*R-1) (interiorLosses b ls) := by
        obtain ⟨h₁,h₂⟩ := hpair segment
        exact GeneralAlt.interiorCut (by omega) (by dsimp [b]; omega) hb hreal
          (by simpa [b,m,R,show 2*m-1-1=2*m-2 by omega] using h₁)
          (by simpa [b,m,R,show 2*m-1-1=2*m-2 by omega] using h₂)
      obtain ⟨pre,post,hpost,he⟩ := interior_decomp ls hthree
      have Hcount := packingCount b R rfl rfl hreal hcap hpost he (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact toPrices b width edge (by norm_num [width]) ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*interceptPrice b width edge + slope b width*((2:ℚ)-1)
      rw [show (2:ℚ)-1=1 by norm_num,mul_one]
      linarith only [hq,hprices]
  · have hlen : ls.length = 1 := by
      have := List.length_pos_iff.mpr hne
      omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hx : (x:ℚ) ≤ (b:ℚ)+1 := by
      have hh := hpb x (by simp)
      exact_mod_cast (show x≤b+1 by dsimp [b]; omega)
    simp only [List.sum_singleton,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.cast_one,sub_self,mul_zero,add_zero]
    change 2*(x:ℚ) ≤ 2*interceptPrice b width edge
    linarith

theorem packing : SuperpermutationLowerBound.ChainReturns.ActualPacking 16 (by decide)
      (interceptPrice 9 width edge) (slope 9 width) := by
  let m := 5
  intro P hP segment
  change ChainPacking (3*m-2) (interceptPrice 9 width edge) (slope 9 width) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by decide : 3≤3*5-2) hg hd
  have H := sum16 segment hrz
    (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  simpa only [add_sub_cancel_right,show 3*m-2-2=11 by rfl] using H


noncomputable def lower := SuperpermutationLowerBound.ChainReturns.bound 16
  (interceptPrice 9 width edge) (slope 9 width)

theorem word (w : Almanac.Word 16) (hw : Almanac.IsSuperpermutation 16 w) :
    lower ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by decide)
  · constructor <;> norm_num [interceptPrice,slope,width,edge]
  · exact packing
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩

end Sixteen
#print axioms Sixteen.word

namespace Sixteen
open SuperpermutationLowerBound.ChainReturns
theorem exact_lower : lower = 22318554324981 := by
  unfold lower Descent.slope Descent.interceptPrice
  norm_num [bound,lam,intercept,width,edge,Nat.factorial]
  have h : ⌈(10831466790124378/122959:ℚ)⌉₊ = 88090068968 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous : GeneralThree.secondBound 16 = 22318554324833 := by
  have he : GeneralThree.secondBound 16 = bound 16
      (PaidMotif.priceP 9 7 7) (PaidMotif.priceT 9 7 7) := rfl
  rw [he]
  norm_num [bound,lam,intercept,PaidMotif.priceP,PaidMotif.priceT,PaidMotif.C,PaidMotif.E,Nat.factorial]
  have h : ⌈(6342220684788514/71997:ℚ)⌉₊ = 88090068820 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]
end Sixteen

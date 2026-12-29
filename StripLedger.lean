import StripCount
/-!
Combining the stability estimate with the block encoding in TwoSidedLedger.
The encoding and basic length and cost equations follow that file.
-/
namespace Strip
open MixedStrips MixedStrips.TwoSided MixedStrips.Packing _root_.ChainReturns
set_option maxHeartbeats 1200000

theorem ledger {α : Type} (e a b : α) [DecidableEq α] (w : α → ℕ) (xs : List α)
    (d u v : ℕ) (hd : 6 ≤ d) (hu : 0 < u) (hvpos : 0 < v) (h0 : w e=0)
    (hpos : ∀ x∈xs, x ≠ e → 1 ≤ w x)
    (hunit : ∀ x∈xs, w x=1 → x=a ∨ x=b)
    (hE : ¬ Factor (List.replicate (d+1) e) xs)
    (hR : ¬ Factor (List.replicate d e ++ [b] ++ [e]) xs)
    (hAA : ¬ Factor ([e] ++ [a] ++ List.replicate d e ++ [a]) xs)
    (hBA : ¬ Factor ([b] ++ List.replicate d e ++ [a]) xs)
    (hcut : ¬ Factor ([a] ++ List.replicate (d-1) e ++ [b] ++ [e]) xs)
    (hA : ¬ Factor (emitAll e (List.replicate u (unit d a))) xs)
    (hB : ¬ Factor (emitAll e (List.replicate v (unit d b))) xs) :
    (xs.length:ℚ)+1 ≤ (((d:ℚ)-1/(u+v))*(((xs.map w).sum:ℚ)+1))+5 := by
  have huv : (1:ℚ) ≤ (u:ℚ)+v := by exact_mod_cast (show 1 ≤ u+v by omega)
  let bs := blocks e xs
  let runs := bs.map (label w)
  have he : emitAll e bs = xs := emitAll_pack e xs
  have hv : Valid w bs := valid_blocks e w xs hpos
  have hh : ∀ r∈runs, 1 ≤ r.afterCost := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact valid_cost hv t ht
  have hp := noInterior_blocks d (by omega) e a b w bs hv
  rw [he] at hp
  have hsum := sum_cost_emit e w h0 bs hv
  rw [he] at hsum
  have hsum' : (runs.map Run.afterCost).sum = (xs.map w).sum+1 := by
    simpa only [runs,List.map_map,Function.comp_def] using hsum
  have hlen := length_emitAll e w hv
  rw [he] at hlen
  have hlen' : xs.length + 1 = mass runs + runs.length := by simpa [runs] using hlen
  have hne : 1 ≤ runs.length := by simp [runs,bs,blocks]
  have hcost := extraGapCost_reserve runs hh
  have hs : ∀ x ∈ runs, x.size ≤ d := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    by_contra hs
    have hloc := block_factor e t ht
    rw [he] at hloc
    exact hE (factor_replicate e (by simpa [label] using (show d+1 ≤ (label w t).size by omega)) hloc)
  have hm := stable d (xs.map w).sum hd runs hs hh (hp hunit hR hAA hBA) hsum'.le
  have hshort := short e a b w d u v (by omega) hu hvpos bs hv
  rw [he] at hshort
  have hz : ShortZeroRuns (u+v) (runs.map (fun t => (bad d t:ℚ))) := by
    simpa only [runs,List.map_map,Function.comp_def] using hshort hunit hcut hA hB
  have hlenQ := shortZeroRuns_length_loss _ (show (0:ℚ)≤1 by norm_num) (by
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    unfold bad; split <;> norm_num) hz
  have hcast : (runs.map (fun t => (bad d t:ℚ))).sum = ((runs.map (bad d)).sum:ℚ) := by
    simp [Nat.cast_list_sum,Function.comp_def]
  rw [List.length_map,hcast,Nat.cast_add,one_mul] at hlenQ
  have hlen₁ : (runs.length:ℚ) ≤ ((xs.map w).sum:ℚ)+1 := by
    exact_mod_cast (show runs.length ≤ (xs.map w).sum+1 by omega)
  have hlen₂ : (xs.length:ℚ)+1 = (mass runs:ℚ) + runs.length := by exact_mod_cast hlen'
  have hmQ : (mass runs:ℚ) + (runs.map (bad d)).sum ≤
      ((d:ℚ)-1)*(((xs.map w).sum:ℚ)+1)+4 := by
    have hq := Nat.cast_le (α:=ℚ) |>.mpr hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hq
    simpa only [Nat.cast_list_sum] using hq
  have hpay : (1/((u:ℚ)+v))*runs.length ≤ ((runs.map (bad d)).sum:ℚ)+1 := by
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by linarith)).2
    linarith only [hlenQ]
  have hsmall : 1/((u:ℚ)+v) ≤ 1 := (div_le_one (by linarith)).2 huv
  have hp' := mul_le_mul_of_nonneg_left hlen₁ (sub_nonneg.mpr hsmall)
  linarith only [hp',hpay,hmQ,hlen₂]

end Strip
#print axioms Strip.ledger

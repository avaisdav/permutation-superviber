import AlmanacDefs
import CrossGeneral

namespace AlmanacSubmission

/-- The explicit bound in Note VI. Cross.sharp compares it to bound 65 for all n ≥ 15. -/
theorem earlier_collisions : ∀ (n : Nat) (w : Almanac.Word n),
    Almanac.IsSuperpermutation n w → Cross.lowerAll n ≤ w.length := Cross.all_words

end AlmanacSubmission

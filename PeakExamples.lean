import PeakCompare
namespace Peak
open SuperpermutationLowerBound.ChainReturns DirectedPacking _root_.ChainReturns
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

theorem previous15 : bound 15 (priceP 4) (priceT 4) = 1401154860916 := by
  norm_num [bound,lam,intercept,priceP,priceT,twoMean,twoMax,twoThreshold,Nat.factorial]
  have h : ⌈(42281471230856/6709:ℚ)⌉₊ = 6302201704 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at15 : lower 4 (by decide) = 1401154860965 := by
  unfold lower
  rw [order15]
  norm_num [bound,lam,intercept,P,T,discount,fee,priceP,priceT,twoMean,twoMax,twoThreshold,Nat.factorial]
  have h : ⌈(1690735779486933/268277:ℚ)⌉₊ = 6302201753 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum15 (w : Almanac.Word 15) (hw : Almanac.IsSuperpermutation 15 w) :
    1401154860965 ≤ w.length := at15 ▸ word_lower 4 (by decide) w hw

theorem previous18 : bound 18 (priceP 5) (priceT 5) = 6779149503652748 := by
  norm_num [bound,lam,intercept,priceP,priceT,twoMean,twoMax,twoThreshold,Nat.factorial]
  have h : ⌈(325098309279741915/15416:ℚ)⌉₊ = 21088369828733 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at18 : lower 5 (by decide) = 6779149503715131 := by
  unfold lower
  rw [order18]
  norm_num [bound,lam,intercept,P,T,discount,fee,priceP,priceT,twoMean,twoMax,twoThreshold,Nat.factorial]
  have h : ⌈(15599383534006171808/739715:ℚ)⌉₊ = 21088369891116 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem minimum18 (w : Almanac.Word 18) (hw : Almanac.IsSuperpermutation 18 w) :
    6779149503715131 ≤ w.length := at18 ▸ word_lower 5 (by decide) w hw

end Peak
#print axioms Peak.minimum15
#print axioms Peak.minimum18

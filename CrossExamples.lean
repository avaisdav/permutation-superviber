import CrossPrice
import StripExamples
namespace Cross
open _root_.ChainReturns SuperpermutationLowerBound.ChainReturns
open SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

noncomputable def lower (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2)
    (P m (returnOne m)) (T m (returnOne m))

theorem at17 : lower 5 = 377929702570966 := by
  have hR : returnOne 5 = 30 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,P,T,D,Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(897678351617944142/680325:ℚ)⌉₊ = 1319484586952 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at20 : lower 6 = 2560989430180474688 := by
  have hR : returnOne 6 = 19 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,P,T,D,Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(4547641256233979816307/705901:ℚ)⌉₊ = 6442321595002671 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem previous29 : mixedBound 9 = 9157569217692329864559248128999 := by
  have hR : returnOne 9 = 187 := by decide
  unfold mixedBound
  rw [hR]
  norm_num [bound,lam,intercept,priceP,priceT,denominator,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(43721496764560787119016509439680832/4004211:ℚ)⌉₊ = 10918879340914049514128128973 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem prior29 : Strip.lower 9 = 9157569217692329875230392779300 := by
  have hR : returnOne 9 = 187 := by decide
  unfold Strip.lower
  rw [hR]
  norm_num [bound,lam,intercept,Strip.P,Strip.T,Strip.D,Strip.Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(6492465967852005163634116657104604542/594609187:ℚ)⌉₊ = 10918879340914060185272779274 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at29 : lower 9 = 9157569217692330005465038007846 := by
  have hR : returnOne 9 = 187 := by decide
  unfold lower
  rw [hR]
  norm_num [bound,lam,intercept,P,T,D,Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(1966762147664148526196402946033642498/180124909:ℚ)⌉₊ = 10918879340914190419918007820 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

def kappa : ℚ := 140905789878847 * 28^13 / (28).factorial

theorem bracket : 3004 < kappa ∧ kappa < 3005 := by
  norm_num [kappa,Nat.factorial]

end Cross
#print axioms Cross.bracket

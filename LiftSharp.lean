import GeneralBound
/-! The exact minimum coefficient is attained at 65 symbols. -/
namespace Lift
open _root_.ChainReturns SuperpermutationLowerBound.ChainReturns
open SuperpermutationBounds.ChainReturns MixedStrips.TwoSided
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

theorem previous65 : mixedBound 21 = 8376521132421237090891081694297775626024993855327412115619573424039598558258019531400522919 := by
  have hR : returnOne 21 = 975 := by decide
  unfold mixedBound
  rw [hR]
  norm_num [bound,lam,intercept,priceP,priceT,denominator,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(3532261034680933894180896521937886385467300246691273147738915899757697531951395635199999941665252/1780725205:ℚ)⌉₊ = 1983608152882260064477998177117893035869787807429430498648395275428079051619531400522857 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

theorem at65 : Strip.lower 21 = 8376521132421237090891123117762457140600101019831862874530776499585931681965902911194451692 := by
  have hR : returnOne 21 = 975 := by decide
  unfold Strip.lower
  rw [hR]
  norm_num [bound,lam,intercept,Strip.P,Strip.T,Strip.D,Strip.Q,onePeriod,oneMean,Nat.factorial]
  have h : ⌈(426520066618296667127931474995287207513891151450556509504956815651124084731698321817599992956085941/215022339971:ℚ)⌉₊ = 1983608152882260064519421641799407610976952311880189409851470821761202759502911194451630 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  rw [h]

def kappa : ℚ := 41423464681514575107164504450758911203075546333123707883379793928773 * 64^14 / (64).factorial

theorem bracket : 6314 < kappa ∧ kappa < 6315 := by
  norm_num [kappa,Nat.factorial]

def scale (s : ℕ) : ℚ := (s.factorial:ℚ)/(s:ℚ)^14

theorem equal65 :
    (GeneralThree.secondBound 65:ℚ) + kappa * scale 64 = (Superviber.lower 65:ℚ) := by
  have he : Superviber.lower 65 = max (mixedBound 21) (Strip.lower 21) := rfl
  have ho : GeneralThree.secondBound 65 = mixedBound 21 := rfl
  rw [he,ho,previous65,at65]
  norm_num [scale,kappa,Nat.factorial]

end Lift
#print axioms Lift.equal65

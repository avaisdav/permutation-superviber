import StripLedger
/-!
The improved denominator. The final-chain estimate follows TwoSidedPrice
and TwoSidedTransfer, with a larger endpoint allowance and a smaller slope.
-/
namespace Strip
open _root_.ChainReturns MixedStrips MixedStrips.Packing MixedStrips.TwoSided
open SuperpermutationLowerBound.Refinement
open SuperpermutationBounds.ChainReturns
set_option maxHeartbeats 1400000

theorem nine (m : ℕ) (hm : 3 ≤ m) : 9 ≤ returnOne m := by
  have le_lcm {a b : ℕ} (ha : 0<a) (hb : 9≤b) : 9 ≤ Nat.lcm a b :=
    le_trans hb (Nat.le_of_dvd (Nat.lcm_pos ha (by omega)) (Nat.dvd_lcm_right a b))
  by_cases h : m < 8
  · interval_cases m <;> decide
  unfold returnOne
  split <;> first | omega | (apply le_lcm <;> omega)

def Q (m : ℕ) : ℕ := onePeriod m + 3*m
def D (m R : ℕ) : ℚ := ((R:ℚ)-1)-1/(Q m:ℚ)
def P (m R : ℕ) : ℚ := (onePeriod m:ℚ)+9/(2*D m R)
def T (m R : ℕ) : ℚ := 2*oneMean m-1/D m R

theorem Dge (m R : ℕ) (hm : 3 ≤ m) (hR : 9 ≤ R) : 7 ≤ D m R := by
  have hr : (9:ℚ) ≤ R := by exact_mod_cast hR
  have hq : (1:ℚ) ≤ Q m := by exact_mod_cast (show 1 ≤ Q m by unfold Q; omega)
  have h := (div_le_one (show (0:ℚ)<Q m by linarith)).2 hq
  unfold D
  linarith

theorem admissible (m R : ℕ) (hm : 3 ≤ m) (hR : 9 ≤ R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1) (P m R) (T m R) := by
  have hmQ : (3:ℚ) ≤ m := by exact_mod_cast hm
  have hd := Dge m R hm hR
  have hpD : 0<D m R := by linarith
  have hdi : 1 / D m R ≤ 1/7 := (div_le_iff₀ hpD).2 (by linarith)
  have hpin : 9/(2*D m R) ≤ 9/14 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hp0 : 0 ≤ 9/(2*D m R) := by positivity
  have hmi : (0:ℚ) ≤ (m:ℚ)*((m:ℚ)-3) := mul_nonneg (by linarith) (by linarith)
  have hpP : 0 ≤ P m R := by unfold P; positivity
  have hpPT : P m R ≤ T m R := by
    simp only [P,T,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hpT : 0<T m R := by unfold T oneMean; nlinarith
  refine ⟨by omega,hpP,hpPT,hpT,?_⟩
  have hs : (6:ℚ) ≤ ((3*m+1:ℕ):ℚ)-4 := by push_cast; linarith
  have ht := mul_le_mul_of_nonneg_left hs (le_of_lt hpT)
  have hcmp : 4*P m R+6 ≤ 6*T m R := by
    simp only [P,T,onePeriod,oneMean,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  linarith

theorem pay (m R L q : ℕ) (s : ℚ) (hm : 3 ≤ m) (hR : 9 ≤ R)
    (hc : (q:ℚ) ≤ 2*D m R*((L:ℚ)+1)+10)
    (hl : s ≤ oneMean m*q - (L:ℚ) + (m:ℚ)^2) :
    2*s ≤ 2*P m R+T m R*((q:ℚ)-1) := by
  have hD : 0 < D m R := by linarith [Dge m R hm hR]
  have hbase : (onePeriod m:ℚ) = oneMean m+(m:ℚ)^2+1 := by
    simp [onePeriod,oneMean]
    ring
  apply le_of_mul_le_mul_left _ hD
  have hlin : D m R*(2*P m R+T m R*((q:ℚ)-1)) =
      (2*oneMean m*D m R-1)*(q:ℚ)+2*D m R*(m:ℚ)^2+2*D m R+10 := by
    unfold P T
    field_simp [ne_of_gt hD]
    rw [hbase]
    ring
  rw [hlin]
  have hh := mul_le_mul_of_nonneg_left hl hD.le
  linarith only [hh,hc]


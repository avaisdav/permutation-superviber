import SwingArithmetic

/-! Integer form of the passage from the weighted bound to the price
and slope. This is conditional on the greedy decomposition and the literal
factor exclusions. It does not assume any estimate on word length. -/
namespace Cross.Swing
set_option maxHeartbeats 1200000

def slopeNum (W μ : Nat) := 2*μ*W-2
def priceNum (W μ b C : Nat) := slopeNum W μ + 2*b*W + 2*C

/-- W times the slope is 2μW-2. Twice W times the price is the
slope numerator plus 2bW+2C. Here b is the last-tile allowance. -/
theorem clearDenominator {W μ q z b L C : Nat}
    (hq : 1 ≤ q) (hW : 1 ≤ W) (hμ : 1 ≤ μ)
    (count : q ≤ W*L + C) (loss : z+L ≤ μ*q+b) :
    2*W*z ≤ priceNum W μ b C + slopeNum W μ*(q-1) := by
  have hpos : 2 ≤ 2*μ*W := by
    have hh := Nat.mul_le_mul_left (2*μ) hW
    omega
  have h := Nat.mul_le_mul_left W loss
  rw [Nat.mul_add,Nat.mul_add] at h
  unfold priceNum slopeNum
  rw [Nat.mul_sub _ q 1,Nat.mul_one,Nat.sub_mul,
    show 2*μ*W*q=2*(W*(μ*q)) by ac_rfl,
    show 2*b*W=2*(W*b) by ac_rfl,show 2*W*z=2*(W*z) by ac_rfl]
  have hq' := Nat.mul_le_mul_right q hpos
  rw [show 2*μ*W*q=2*(W*(μ*q)) by ac_rfl] at hq'
  have hq'' := Nat.mul_le_mul_left (2*μ*W-2) hq
  rw [Nat.mul_one,Nat.sub_mul,show 2*μ*W*q=2*(W*(μ*q)) by ac_rfl] at hq''
  omega

theorem chainPrice {α : Type} (h : Nat) (hh : 1 ≤ h)
    {e a b : α} {w : α → Nat} {xs : List α}
    (H : Rules e a b w (period h - 1) (exponent h - 3) xs)
    (q z : Nat) (hp : 1 ≤ q) (hq : q ≤ 2*(xs.length+1))
    (loss : z+(xs.map w).sum ≤ ((6*h+1)^2+(6*h+1)-1)*q+(6*h+1)^2) :
    let W := width h
    let m := 6*h+1
    let μ := m^2+m-1
    2*W*z ≤ priceNum W μ (m^2) (2*period h+2) + slopeNum W μ*(q-1) := by
  dsimp only
  apply clearDenominator (L:=(xs.map w).sum) hp
  · unfold width period exponent
    omega
  · omega
  · have := chunkBound h hh H
    omega
  · exact loss

end Cross.Swing
#print axioms Cross.Swing.chainPrice

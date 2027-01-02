import Std

/-! Coefficient certificate for the strict comparison with bound 80.
Work over Int to allow free polynomial expansion. -/
namespace Cross.Swing.Margin
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

def gap (h : Int) : Int :=
  let m := 6*h+1
  let s := 18*h+4
  let R := (4*h+1)*(14*h+3)
  let e := 28*h^2+27*h+4
  let C := 2*m*(8*h+3)+1
  let W := R+e-3
  let D := C*(W+2)-1
  let T := 2*(m^2+m-1)
  let J := (s^2-2*s-2)*T-2*s
  8*(2*C-1)*s^12-4445*W*D*J^2

def cert (z : Int) : Int :=
  25694118809373645920 + z * (
      2832342430192389845680 + z * (
      16974071966567223126480 + z * (
      47744533437255604955920 + z * (
      82235881072278901218960 + z * (
      96500928938573020466880 + z * (
      81405829003182024277440 + z * (
      50777021525300218805760 + z * (
      23710821369883843726080 + z * (
      8289180299851065308160 + z * (
      2142881581579172398080 + z * (
      398206349957671096320 + z * (
      50374870808755617792 + z * (
      3888680274311970816 + z * (
      138354752821395456))))))))))))))

theorem expansion (z : Int) : gap (2+z) = cert z := by
  unfold gap cert
  try dsimp only
  grind

theorem positive (z : Int) (hz : 0 ≤ z) : 0 < cert z := by
  unfold cert
  have step (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a + z*b := by
    have := Int.mul_nonneg hz (show 0 ≤ b by omega)
    omega
  repeat (first | apply step | decide)

theorem tail (h : Int) (hh : 2 ≤ h) : 0 < gap h := by
  have hx := expansion (h-2)
  rw [show (2:Int)+(h-2)=h by omega] at hx
  rw [hx]
  exact positive _ (by omega)

end Cross.Swing.Margin
#print axioms Cross.Swing.Margin.tail

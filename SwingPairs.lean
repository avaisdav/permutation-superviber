import SwingPower

/-! Core of Note IX. Collapse a word containing two shortened pairs at
any displacement j from the half power. No assumptions on h other than
positivity. The result is pointwise on coordinates 0 through s. -/
namespace Cross.Swing.Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- false represents A and true represents B. -/
def left (s : Nat) (x : Bool) (i : Nat) :=
  if x then swap (G s i) else G s i

def right (s : Nat) (x : Bool) (i : Nat) :=
  g s (if x then swap i else i)

variable {s t i j : Nat}

theorem right_bound (hs : 22 ≤ s) (x : Bool) (hi : i ≤ s) :
    right s x i ≤ s := by
  cases x <;> simp only [right,if_true,Bool.false_eq_true,if_false] <;>
    grind (splits := 80) [g,swap]

theorem cancel_left (hs : 22 ≤ s) (x : Bool) (hi : i ≤ s) :
    left s x (right s x i) = i := by
  cases x <;> simp only [left,right,if_true,Bool.false_eq_true,if_false] <;>
    grind (splits := 110) [g,G,swap]

theorem cancel_right (hs : 22 ≤ s) (x : Bool) (hi : i ≤ s) :
    right s x (left s x i) = i := by
  cases x <;> simp only [left,right,if_true,Bool.false_eq_true,if_false] <;>
    grind (splits := 110) [g,G,swap]

theorem oneGap (ht : 1 ≤ t) (hs : s=18*t+4) (x : Bool) (hi : i ≤ s) :
    walk s (exp t) (right s x (walk s (exp t) i)) = left s x i := by
  have hz : 22 ≤ s := by omega
  have hm : s%9=4 := by omega
  rw [halfPower t s ht hs i hi,halfPower t s ht hs _
    (right_bound hz x (bounded hz hm hi))]
  cases x
  · exact first hz hm hi
  · exact second hz hm hi

/-- Forward normalization of x E^(e-1-j) y E^(e-1+j).
Each shortened letter contributes one F step after its correction. -/
def two (s t j : Nat) (x y : Bool) (i : Nat) :=
  walk s (exp t+j) (right s y (walk s (exp t-j) (right s x i)))

/-- In forward coordinates, applying the two-gap word to Lx F^j i
gives F^j Ly i. This avoids all negative powers. -/
theorem twoGaps (ht : 1 ≤ t) (hs : s=18*t+4) (x y : Bool)
    (hj : j < exp t) (hi : i ≤ s) :
    two s t j x y (left s x (walk s j i)) = walk s j (left s y i) := by
  have hz : 22 ≤ s := by omega
  unfold two
  rw [cancel_right hz x (boundedWalk hz j i hi),← joinWalk,Nat.add_sub_of_le (Nat.le_of_lt hj),
      joinWalk s (exp t) j,oneGap ht hs y hi]

theorem central (ht : 1 ≤ t) (hs : s=18*t+4) (x y : Bool) (hi : i ≤ s) :
    two s t 0 x y i = if x=y then i else swap i := by
  have hz : 22 ≤ s := by omega
  have h := twoGaps ht hs x y (show 0 < exp t by unfold exp; omega)
    (right_bound hz x hi)
  simp only [walk,cancel_left hz x hi] at h
  rw [h]
  have hgg : G s (g s i) = i := cancel_left hz false hi
  have hi' : swap i ≤ s := by grind (splits := 30) [swap]
  have hgg' : G s (g s (swap i)) = swap i := cancel_left hz false hi'
  have hsw : swap (swap i) = i := by grind (splits := 60) [swap]
  cases x <;> cases y <;> simp [left,right,hgg,hgg',hsw]

/-- For the displaced case, u is any inverse image of i under F.
On the actual chart, take u = E s i by SwingSlots.inverseF. -/
theorem displaced (ht : 1 ≤ t) (hs : s=18*t+4) (x y : Bool)
    (u : Nat) (hu : u ≤ s) (he : F s u = i) :
    two s t 1 x y (left s x (F s (right s y u))) = i := by
  have hz : 22 ≤ s := by omega
  have h := twoGaps ht hs x y (show 1 < exp t by unfold exp; omega)
    (right_bound hz y hu)
  rw [cancel_left hz y hu] at h
  exact h.trans he

end Cross.Swing.Chart
#print axioms Cross.Swing.Chart.oneGap
#print axioms Cross.Swing.Chart.twoGaps
#print axioms Cross.Swing.Chart.central
#print axioms Cross.Swing.Chart.displaced

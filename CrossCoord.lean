import CrossBase
/-! Affine coordinate certificates for the two endpoints of the B collision. -/
namespace Cross
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open Strip
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def checkB (m i : ℕ) : Prop :=
  four m (cellUValue (3*m+1) i) =
    efficientOneValue m (efficientOneValue m (jump (3*m+1) (cellUValue (3*m+1) (dest (3*m+1) i))))

private theorem evalB (m i a b c d e f g h j k l : ℕ)
    (ha : cellUValue (3*m+1) i = a)
    (hb : bMap m a = b) (hc : bMap m b = c) (hd : bMap m c = d) (he : bMap m d = e)
    (hf : dest (3*m+1) i = f) (hg : cellUValue (3*m+1) f = g)
    (hh : liftG (3*m+1) g = h)
    (hj : cellGValue (3*m+1) h = j) (hk : cellGValue (3*m+1) j = k)
    (hl : efficientOneValue m k = l) (he' : efficientOneValue m l = e) : checkB m i := by
  unfold checkB four jump
  rw [ha,hb,hc,hd,he,hf,hg,hh,hj,hk,hl,he']

local macro "cell_step" : tactic => `(tactic|
  (simp (disch := omega) only [cellUValue,bMap,aMap,dest,liftG,cellGValue,efficientOneValue,
    ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega))

private theorem point0 (m : ℕ) (hm : 6 ≤ m) : checkB m (0) := by
  apply evalB _ _ (1) (2) (3*m-1) (3*m-2) (3*m-4) (3*m-6) (3*m-4) (3*m-1) (2) (4) (3*m+1) <;> cell_step

private theorem point1 (m : ℕ) (hm : 6 ≤ m) : checkB m (1) := by
  apply evalB _ _ (3) (3*m) (3*m-3) (3*m-6) (3*m-9) (3*m-5) (3*m-3) (3*m-3) (3*m) (3) (3*m-3) <;> cell_step

private theorem point2 (m : ℕ) (hm : 6 ≤ m) : checkB m (2) := by
  apply evalB _ _ (4) (3) (3*m) (3*m-3) (3*m-6) (3*m-4) (3*m-2) (3*m+1) (1) (5) (3*m) <;> cell_step

private theorem point3 (m : ℕ) (hm : 6 ≤ m) : checkB m (3) := by
  apply evalB _ _ (5) (4) (3) (3*m) (3*m-3) (3*m-3) (3*m-1) (2) (4) (7) (3) <;> cell_step

private theorem point4 (m : ℕ) (hm : 6 ≤ m) : checkB m (4) := by
  apply evalB _ _ (6) (1) (2) (3*m-1) (3*m-2) (3*m-2) (3*m) (3*m) (3) (6) (2) <;> cell_step

private theorem point5 (m : ℕ) (hm : 6 ≤ m) : checkB m (5) := by
  apply evalB _ _ (7) (5) (4) (3) (3*m) (3*m-1) (2) (4) (7) (10) (5) <;> cell_step

private theorem point6 (m : ℕ) (hm : 6 ≤ m) : checkB m (6) := by
  apply evalB _ _ (8) (7) (5) (4) (3) (0) (1) (5) (8) (11) (7) <;> cell_step

private theorem point7 (m : ℕ) (hm : 6 ≤ m) : checkB m (7) := by
  apply evalB _ _ (9) (6) (1) (2) (3*m-1) (1) (3) (3) (6) (9) (1) <;> cell_step

private theorem point8 (m : ℕ) (hm : 6 ≤ m) : checkB m (8) := by
  apply evalB _ _ (10) (8) (7) (5) (4) (2) (4) (7) (10) (13) (8) <;> cell_step

private theorem point9 (m : ℕ) (hm : 6 ≤ m) : checkB m (9) := by
  apply evalB _ _ (11) (10) (8) (7) (5) (3) (5) (8) (11) (14) (10) <;> cell_step

private theorem point10 (m : ℕ) (hm : 6 ≤ m) : checkB m (10) := by
  apply evalB _ _ (12) (9) (6) (1) (2) (4) (6) (6) (9) (12) (6) <;> cell_step

private theorem point11 (m : ℕ) (hm : 6 ≤ m) : checkB m (11) := by
  apply evalB _ _ (13) (11) (10) (8) (7) (5) (7) (10) (13) (16) (11) <;> cell_step

private theorem point12 (m : ℕ) (hm : 6 ≤ m) : checkB m (12) := by
  apply evalB _ _ (14) (13) (11) (10) (8) (6) (8) (11) (14) (17) (13) <;> cell_step

private theorem point13 (m : ℕ) (hm : 6 ≤ m) : checkB m (13) := by
  apply evalB _ _ (15) (12) (9) (6) (1) (7) (9) (9) (12) (15) (9) <;> cell_step

private theorem point14 (m : ℕ) (hm : 6 ≤ m) : checkB m (3*m+1) := by
  apply evalB _ _ (0) (0) (0) (0) (0) (3*m+1) (0) (0) (0) (0) (0) <;> cell_step

private theorem point15 (m : ℕ) (hm : 6 ≤ m) : checkB m (3*m) := by
  apply evalB _ _ (3*m+1) (3*m+1) (3*m+1) (3*m+1) (3*m+1) (3*m) (3*m+1) (1) (5) (8) (4) <;> cell_step

private theorem point16 (m : ℕ) (hm : 6 ≤ m) : checkB m (3*m-1) := by
  apply evalB _ _ (2) (3*m-1) (3*m-2) (3*m-4) (3*m-5) (3*m-7) (3*m-5) (3*m-2) (3*m+1) (1) (3*m-1) <;> cell_step

private theorem point17 (m : ℕ) (hm : 6 ≤ m) : checkB m (3*m-2) := by
  apply evalB _ _ (3*m) (3*m-3) (3*m-6) (3*m-9) (3*m-12) (3*m-8) (3*m-6) (3*m-6) (3*m-3) (3*m) (3*m-6) <;> cell_step

private theorem point18 (m : ℕ) (hm : 6 ≤ m) : checkB m (3*m-3) := by
  apply evalB _ _ (3*m-1) (3*m-2) (3*m-4) (3*m-5) (3*m-7) (3*m-9) (3*m-7) (3*m-4) (3*m-1) (2) (3*m-2) <;> cell_step

private theorem point19 (m i : ℕ) (hm : 6 ≤ m) (hi : 14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=0) : checkB m (i) := by
  apply evalB _ _ (i+2) (i+1) (i-1) (i-2) (i-4) (i-6) (i-4) (i-1) (i+2) (i+5) (i+1) <;> cell_step

private theorem point20 (m i : ℕ) (hm : 6 ≤ m) (hi : 14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=1) : checkB m (i) := by
  apply evalB _ _ (i+2) (i-1) (i-4) (i-7) (i-10) (i-6) (i-4) (i-4) (i-1) (i+2) (i-4) <;> cell_step

private theorem point21 (m i : ℕ) (hm : 6 ≤ m) (hi : 14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=2) : checkB m (i) := by
  apply evalB _ _ (i+2) (i) (i-1) (i-3) (i-4) (i-6) (i-4) (i-1) (i+2) (i+5) (i) <;> cell_step

theorem coordinateB (m i : ℕ) (hm : 5 ≤ m) (hi : i ≤ 3*m+1) :
    four m (cellUValue (3*m+1) i) =
      efficientOneValue m (efficientOneValue m (jump (3*m+1) (cellUValue (3*m+1) (dest (3*m+1) i)))) := by
  by_cases he : m=5
  · subst m; interval_cases i <;> decide +kernel
  have h6 : 6 ≤ m := by omega
  change checkB m i
  have cases : i = 0 ∨
      i = 1 ∨
      i = 2 ∨
      i = 3 ∨
      i = 4 ∨
      i = 5 ∨
      i = 6 ∨
      i = 7 ∨
      i = 8 ∨
      i = 9 ∨
      i = 10 ∨
      i = 11 ∨
      i = 12 ∨
      i = 13 ∨
      i = 3*m+1 ∨
      i = 3*m ∨
      i = 3*m-1 ∨
      i = 3*m-2 ∨
      i = 3*m-3 ∨
      14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=0 ∨
      14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=1 ∨
      14 ≤ i ∧ i+4 ≤ 3*m ∧ i%3=2 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact point0 m h6
  · rw [h]; exact point1 m h6
  · rw [h]; exact point2 m h6
  · rw [h]; exact point3 m h6
  · rw [h]; exact point4 m h6
  · rw [h]; exact point5 m h6
  · rw [h]; exact point6 m h6
  · rw [h]; exact point7 m h6
  · rw [h]; exact point8 m h6
  · rw [h]; exact point9 m h6
  · rw [h]; exact point10 m h6
  · rw [h]; exact point11 m h6
  · rw [h]; exact point12 m h6
  · rw [h]; exact point13 m h6
  · rw [h]; exact point14 m h6
  · rw [h]; exact point15 m h6
  · rw [h]; exact point16 m h6
  · rw [h]; exact point17 m h6
  · rw [h]; exact point18 m h6
  · exact point19 m i h6 h
  · exact point20 m i h6 h
  · exact point21 m i h6 h

end Cross
#print axioms Cross.coordinateB

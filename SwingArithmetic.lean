import SwingLedger

/-! The two-hole lemma specialized to h.  The numeral checks below evaluate
the integer formulas only.  A link from a word to the hypotheses on its
chunks is needed to turn those evaluations into bounds on word lengths. -/
namespace Cross.Swing
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def period (h : Nat) := 56*(h*h)+26*h+3
def exponent (h : Nat) := 28*(h*h)+27*h+4
def width (h : Nat) := period h + exponent h - 3
def alphabet (h : Nat) := 18*h+5

theorem ranges (h : Nat) (hh : 1 ≤ h) :
    exponent h - 3 + 9 ≤ period h - 1 ∧
    period h - 1 + 12 ≤ 3*(exponent h - 3) ∧
    period h - 1 ≤ 2*(exponent h - 3) := by
  have hg := Nat.mul_le_mul_left h hh
  unfold exponent period
  omega

theorem chunkBound {α : Type} (h : Nat) (hh : 1 ≤ h)
    {e a b : α} {w : α → Nat} {xs : List α}
    (H : Rules e a b w (period h - 1) (exponent h - 3) xs) :
    2*(xs.length+1) ≤ width h * (xs.map w).sum + 2*period h + 2 := by
  have hu : period h - 1 + (exponent h - 3) + 1 = width h := by
    unfold width period exponent
    omega
  have hv : 1 ≤ period h := by unfold period; omega
  have hc := cap H
  rw [hu] at hc
  omega

def fact : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fact i

/-- tNum = den*t and pNum = 2*den*p. All terms are positive at the sizes evaluated. -/
def evaluate (n den tNum pNum : Nat) : Nat :=
  let s := n-1
  let f := fact (s-1)
  let top := 2*tNum*(f+1-s)-2*pNum
  let bot := (s*s-2*s-2)*tNum-2*s*den
  n*n*f+n-3+(top+bot-1)/bot

def proposed (h : Nat) :=
  let m := 6*h+1
  let W := width h
  let t := 2*(m*m+m-1)*W-2
  evaluate (alphabet h) W t (t+2*m*m*W+2*(2*period h+2))

def special (h : Nat) :=
  let m := 6*h+1
  let C := 2*m*(8*h+3)+1
  let b := C*(width h+2)-1
  let t := 2*(m*m+m-1)*b-2*C
  evaluate (alphabet h) b t (t+2*m*m*b+2*(2*period h+8)*C)

def ordinary (h u : Nat) :=
  let n := alphabet h
  let m := 6*h+1
  let b := u*(period h-1)-1
  let t := 2*(m*m+m-1)*b-u
  evaluate n b t ((4*n-7)*t)

def benchmark (h : Nat) :=
  let m := 6*h+1
  if h=1 then max (special h) (ordinary h 5)
  else max (special h) (max (ordinary h (2*m+1))
    (max (ordinary h (m*(2*m+1)+3*m+1)) (ordinary h (2*m))))

theorem at23 : benchmark 1 = 27027341914081599813846 ∧
    proposed 1 = 27027341914081983626367 ∧
    proposed 1 - benchmark 1 = 383812521 := by decide +kernel

theorem sharp23 :
    4389 * fact 22 < (proposed 1 - benchmark 1) * 22^12 ∧
    (proposed 1 - benchmark 1) * 22^12 < 4390 * fact 22 := by decide +kernel

theorem at41 : proposed 2 - benchmark 2 = 216217950975225497370517875145926 :=
  by decide +kernel

end Cross.Swing
#print axioms Cross.Swing.chunkBound
#print axioms Cross.Swing.at23
#print axioms Cross.Swing.sharp23
#print axioms Cross.Swing.at41

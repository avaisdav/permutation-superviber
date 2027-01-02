import Std

/-! A short certificate for the half power. The map P is determined by
six values and commutation with F. The only exponent arithmetic needed is
on the anchor cycles. Coordinates are numbered 0 through s. -/
namespace Cross.Swing.Chart
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def F (s x : Nat) :=
  if x=0 then 0 else if x=1 then s-2 else if x=2 then s-3
  else if x=3 then s-4 else if x=4 then s else if x=5 then s-1
  else if x=6 then 2 else if x=7 then 3 else if x=8 then 4 else if x=9 then 1
  else if x%3=0 then x-6 else if x%3=1 then x-5 else x-4

def P (s x : Nat) :=
  if x=0 then 0 else if x=1 then 6 else if x=2 then 1
  else if x=3 then 5 else if x=4 then 8 else if x=5 then 7
  else if s ≤ x+2 then x+4-s
  else if x%9=1 then x+1 else if x%9=4 then x+4
  else if x%9=5 then x+2 else if x%9=8 then x+5 else x+3

def G (s x : Nat) :=
  if x=0 then 0 else if x=1 then 5 else if x=2 then 4
  else if x=s then 1 else if x+1=s then 3 else if x+2=s then 2 else x+3

def g (s x : Nat) :=
  if x=0 then 0 else if x=1 then s else if x=2 then s-2
  else if x=3 then s-1 else if x=4 then 2 else if x=5 then 1 else x-3

def swap (x : Nat) :=
  if x=5 then 6 else if x=6 then 5 else if x=7 then 8 else if x=8 then 7 else x

variable {s x : Nat}

theorem commutes (hs : 22 ≤ s) (hm : s%9=4) (hx : x ≤ s) :
    P s (F s x) = F s (P s x) := by
  grind (splits := 300) [P,F]

theorem bounded (hs : 22 ≤ s) (hm : s%9=4) (hx : x ≤ s) : P s x ≤ s := by
  grind (splits := 40) [P]

theorem first (hs : 22 ≤ s) (hm : s%9=4) (hx : x ≤ s) :
    P s (g s (P s x)) = G s x := by
  grind (splits := 300) [P,G,g]

theorem second (hs : 22 ≤ s) (hm : s%9=4) (hx : x ≤ s) :
    P s (g s (swap (P s x))) = swap (G s x) := by
  grind (splits := 400) [P,G,g,swap]

theorem identify (hs : 22 ≤ s) (hm : s%9=4) (u : Nat → Nat)
    (hinj : ∀ x y, x ≤ s → y ≤ s → F s x = F s y → x = y)
    (hb : ∀ x, x ≤ s → u x ≤ s)
    (hc : ∀ x, u (F s x) = F s (u x))
    (ha : ∀ x, x ≤ 5 → u x = P s x)
    (x : Nat) (hx : x ≤ s) : u x = P s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x ≤ 5
    · exact ha x h
    have hlt : F s x < x := by
      clear ih hc ha hinj hb
      grind (splits := 40) [F]
    apply hinj _ _ (hb x hx) (bounded hs hm hx)
    rw [← hc,← commutes hs hm hx]
    exact ih _ hlt (by omega)

end Cross.Swing.Chart
#print axioms Cross.Swing.Chart.first
#print axioms Cross.Swing.Chart.second
#print axioms Cross.Swing.Chart.identify

import SwingIdentity

/-! Nine-residue certificate, continued. g = G inverse, h = rho inverse,
gm = g^m, big = G^m, and E = F inverse. The maps are written explicitly.
The names of the final equalities refer to the two shortened pairs. -/
namespace Cross.Swing.Chart
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

def E (s x : Nat) :=
  if x=0 then 0 else if x=1 then 9 else if x=2 then 6 else if x=3 then 7
  else if x=4 then 8 else if x=5 then 10 else if x=s then 4
  else if x+1=s then 5 else if x+2=s then 1 else if x+3=s then 2
  else if x+4=s then 3 else if x%3=0 then x+6 else if x%3=1 then x+4 else x+5

def rho (s x : Nat) := if x≤1 then x else if x=s then 2 else x+1
def h (s x : Nat) := if x=2 then s else if x≤1 then x else x-1
def gm (s x : Nat) :=
  if x=1 then 4 else if x=2 then 1 else if x=s then 2 else x + x%3
def big (s x : Nat) :=
  if x=1 then 2 else if x=2 then s else if x=4 then 1
  else if 7≤x ∧ x%3=1 then x-2 else if 5≤x ∧ x%3=2 then x-1 else x

def rot (p j i : Nat) := if i≥p then i else if i+j<p then i+j else i+j-p

def slot (s r j i : Nat) :=
  let a := rot s j i
  let b := rot (s-1) (r-1) a
  if i=s then 0
  else if r=0 then (if a+1=s then 1 else if a+2=s then 2 else a+3)
  else if b=0 then 1 else if b+2=s then 2 else if b+1=s then s else b+2

variable {s i : Nat}

def AA (s i : Nat) := G s (F s (g s (E s i)))
def AB (s i : Nat) := G s (F s (g s (swap (E s i))))
def BA (s i : Nat) := swap (AA s i)
def BB (s i : Nat) := swap (AB s i)

theorem inverseF (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    F s (E s (i)) =
    i := by
  grind (splits := 260) [F,E]

theorem inverseHalf (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    big s (gm s (i)) =
    i := by
  grind (splits := 260) [big,gm]

theorem shortB (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    F s (swap (G s (i))) =
    rho s (G s (h s (F s (i)))) := by
  grind (splits := 260) [F,swap,G,rho,h]

def tabAA (s i : Nat) := if i=1 then 4 else if i+1=s then 2 else if i=2 then s-1 else if i=3 then 1 else if i=4 then 3 else if i=5 then 6 else if i=6 then 5 else i

theorem tableAA (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    AA s i =
    tabAA s i := by
  grind (splits := 450) [AA,tabAA,F,E,G,g,swap]

def tabAB (s i : Nat) := if i=1 then 4 else if i=4 then 1 else if i=5 then 6 else if i=6 then 5 else i

theorem tableAB (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    AB s i =
    tabAB s i := by
  grind (splits := 450) [AB,tabAB,F,E,G,g,swap]

def relmix (s i : Nat) := if i=0 then 0 else if i=1 then s else if i=2 then s-3 else if i=3 then s-2 else if i=4 then 2 else if i=5 then 1 else if i=s then s-1 else i-3

def twice (s i : Nat) := if i%3=0 then i else G s i

def layer (s i : Nat) :=
  if i=0 then 0 else if i=1 then 10 else if i=2 then 8
  else if i=3 then 7 else if i=4 then 11
  else if i=s then 9 else if i+1=s then 5 else if i+2=s then 6
  else if i+3=s then 4 else if i+4=s then 3 else if i+5=s then 1
  else if i+6=s then 2 else i+6+i%3

def mid (s i : Nat) :=
  if i=0 then 0 else if i=1 then 2 else if i=2 then s-2
  else if i=3 then s else if i=4 then 1 else if i=s then s-1 else i+i%3-3

theorem twice_eq (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    gm s (gm s i) = twice s i := by
  grind (splits := 100) [gm,twice,G]

theorem layer_eq (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    E s (twice s i) = layer s i := by
  grind (splits := 180) [E,twice,G,layer]

theorem mid_eq (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    g s (g s (g s (swap (layer s i)))) = mid s i := by
  grind (splits := 200) [g,swap,layer,mid]

theorem map_mix (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    big s (g s (g s (g s (swap (E s (gm s (gm s (i)))))))) =
    relmix s i := by
  rw [twice_eq hs hm hi,layer_eq hs hm hi,mid_eq hs hm hi]
  grind (splits := 90) [big,mid,relmix]

def relaa (s i : Nat) := if i=0 then 0 else if i=1 then 3 else if i=2 then 1 else if i+1=s then 2 else if i=s then s else i+1

theorem map_aa (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    gm s (g s (g s (g s (g s (E s (tabAA s (rho s (G s (G s (i)))))))))) =
    relaa s i := by
  grind (splits := 520) [G,g,gm,E,tabAA,rho,relaa]

def relab (s i : Nat) := if i=0 then 0 else if i=1 then 4 else if i=2 then 3 else if i+1=s then 2 else if i=s then 1 else i+2

theorem map_ab (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    g s (h s (tabAB s (G s (G s (i))))) =
    relab s i := by
  grind (splits := 520) [G,g,h,tabAB,relab]

def relbb (s i : Nat) := if i=0 then 0 else if i=1 then s-1 else if i=2 then s-2 else if i=3 then 2 else if i=4 then 1 else if i=s then s-4 else if i+1=s then s else if i+2=s then s-3 else i-2

theorem map_ba (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    gm s (g s (g s (g s (g s (g s (E s (swap (tabAA s (rho s (G s (G s (i)))))))))))) =
    relbb s i := by
  grind (splits := 520) [G,g,gm,E,tabAA,rho,swap,relbb]

theorem map_bb (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    g s (g s (g s (swap (tabAB s (rho s (G s (G s (i)))))))) =
    relbb s i := by
  grind (splits := 520) [G,g,swap,tabAB,rho,relbb]

theorem slot_mix (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    relmix s (slot s 3 (s-2) i) =
    slot s (s-3) 0 i := by
  grind (splits := 130) [relmix,slot,rot]

theorem slot_aa (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    relaa s (slot s 1 0 i) =
    slot s 2 0 i := by
  grind (splits := 130) [relaa,slot,rot]

theorem slot_ab (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    relab s (slot s 0 0 i) =
    slot s 0 2 i := by
  grind (splits := 130) [relab,slot,rot]

theorem slot_bb (hs : 22 ≤ s) (hm : s%3=1) (hi : i ≤ s) :
    relbb s (slot s (s-3) 2 i) =
    slot s (s-3) 0 i := by
  grind (splits := 130) [relbb,slot,rot]

end Cross.Swing.Chart
#print axioms Cross.Swing.Chart.inverseF
#print axioms Cross.Swing.Chart.inverseHalf
#print axioms Cross.Swing.Chart.shortB
#print axioms Cross.Swing.Chart.tableAA
#print axioms Cross.Swing.Chart.tableAB
#print axioms Cross.Swing.Chart.map_mix
#print axioms Cross.Swing.Chart.map_aa
#print axioms Cross.Swing.Chart.map_ab
#print axioms Cross.Swing.Chart.map_ba
#print axioms Cross.Swing.Chart.map_bb
#print axioms Cross.Swing.Chart.slot_mix
#print axioms Cross.Swing.Chart.slot_aa
#print axioms Cross.Swing.Chart.slot_ab
#print axioms Cross.Swing.Chart.slot_bb

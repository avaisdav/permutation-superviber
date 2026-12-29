import LiftStride
/-!
A finite table of affine functions computes the exact return order.
The trace stops at the first visit to the starting label. A missing
visit is an error in the finite certificate and cannot give a proof.
-/
namespace Lift
open Function
set_option maxHeartbeats 1200000
abbrev Line := ℕ × ℕ
def value (t : ℕ) (l : Line) : ℕ := l.1 + l.2*t

def trace (m a : ℕ) : ℕ → ℕ → Option Line
  | 0, _ => none
  | k+1, x =>
    if next m x = a then some (1,rate m x)
    else (trace m a k (next m x)).map (fun l => (1+l.1,rate m x+l.2))

def row (m a : ℕ) : Line := (trace m a 100 a).getD (0,0)
def entries (m : ℕ) : List Line := ((List.range 12).map (fun i => row m (i+1))).dedup

theorem mem_entries {m : ℕ} {l : Line} :
    l ∈ entries m ↔ ∃ a, 1 ≤ a ∧ a ≤ 12 ∧ row m a = l := by
  simp only [entries,List.mem_dedup,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,by omega,by omega,h⟩
  · rintro ⟨a,ha,hb,h⟩
    exact ⟨a-1,by omega,by rw [Nat.sub_add_cancel ha,h]⟩

theorem sound (m t a k x : ℕ) (hm : 5 ≤ m) (ha : a ≤ 12)
    (l : Line) (h : trace m a k x = some l) :
    Passage (m+28*t) a x (value t l) a := by
  induction k generalizing x l with
  | zero => simp [trace] at h
  | succ k ih =>
    have p := Passage.edge m t a x hm ha
    rw [trace] at h
    split at h
    next he =>
      have hh := Option.some.inj h
      rw [←hh]; rw [he] at p
      exact p
    next he =>
      cases ht : trace m a k (next m x) with
      | none => simp [ht] at h
      | some v =>
        rw [ht,Option.map_some] at h
        rw [←Option.some.inj h]
        have z := p.join (ih _ v ht) he
        simpa only [value,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using z

/-- The hypotheses below are checked only on 5 ≤ m ≤ 32. -/
def Good (m : ℕ) : Prop :=
  (entries m).length ≤ 4 ∧
  ∀ l ∈ entries m, 0 < l.1 ∧ l.1 ≤ 3*m+2 ∧ l.2 ≤ 84

instance (m : ℕ) : Decidable (Good m) := by unfold Good; infer_instance

theorem exact_line (m t a : ℕ) (hm : 5 ≤ m) (h : Good m) (ha : 1 ≤ a) (hb : a ≤ 12) :
    minimalPeriod (next (m+28*t)) a = value t (row m a) := by
  have hpos := (h.2 _ (mem_entries.mpr ⟨a,ha,hb,rfl⟩)).1
  cases e : trace m a 100 a with
  | none => simp [row,e] at hpos
  | some l =>
    rw [show row m a = l by simp [row,e]]
    exact (sound m t a 100 a hm hb l e).minimal

def combine (t : ℕ) : List Line → ℕ
  | [] => 1
  | l :: ls => Nat.lcm (value t l) (combine t ls)

theorem combine_dvd (t k : ℕ) (ls : List Line) :
    combine t ls ∣ k ↔ ∀ l ∈ ls, value t l ∣ k := by
  induction ls with
  | nil => simp [combine]
  | cons a ls ih => simp [combine,Nat.lcm_dvd_iff,ih]

theorem combine_bound (m t : ℕ) (ls : List Line)
    (hl : ∀ l ∈ ls, 0 < l.1 ∧ l.1 ≤ 3*m+2 ∧ l.2 ≤ 84) :
    0 < combine t ls ∧ combine t ls ≤ (3*(m+28*t)+2)^ls.length := by
  induction ls with
  | nil => simp [combine]
  | cons a ls ih =>
    obtain ⟨hp,hb⟩ := ih (fun l h => hl l (by simp [h]))
    obtain ⟨h1,h2,h3⟩ := hl a (by simp)
    have h4 := Nat.mul_le_mul_right t h3
    have hv : 0 < value t a := by unfold value; omega
    have hv' : value t a ≤ 3*(m+28*t)+2 := by unfold value; omega
    rw [combine,List.length_cons,pow_succ']
    exact ⟨Nat.lcm_pos hv hp,(Nat.lcm_le_mul hv hp).trans (Nat.mul_le_mul hv' hb)⟩

end Lift

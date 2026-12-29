import LiftAway
/-! Eventual sharpness of both coefficients and of the exponent 14. -/
namespace Lift
set_option maxHeartbeats 1600000

theorem witness (N : ℕ) (x : ℚ) :
    ∃ n : ℕ, N ≤ n ∧ 68 ≤ n ∧ n%36=29 ∧ x < (↑(n-1:ℕ):ℚ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  let n := 36*(k+N+2)+29
  refine ⟨n,by unfold n; omega,by unfold n; omega,by unfold n; omega,?_⟩
  exact hk.trans_le (by exact_mod_cast (show k ≤ n-1 by unfold n; omega))

theorem below (n : ℕ) (hn : 68 ≤ n) (hc : n%36=29) : ratio n < C := by
  have hs : (67:ℚ) ≤ (↑(n-1:ℕ):ℚ) := by exact_mod_cast (show 67 ≤ n-1 by omega)
  exact ((estimate n hn).2 hc).trans_lt (top_range hs).2

theorem threshold (c : ℚ) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ ratio n) ↔ c < C := by
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨n,hN,hn,hc,_⟩ := witness N 0
    exact lt_of_le_of_lt (h n hN) (below n hn hc)
  · intro hc
    obtain ⟨k,hk⟩ := exists_nat_gt (H/(C-c))
    refine ⟨k+68, fun n hn => ?_⟩
    let s : ℚ := (n-1:ℕ)
    have hs : 0 < s := by unfold s; exact_mod_cast (show 0 < n-1 by omega)
    have hb : H/(C-c) < s := hk.trans_le (by unfold s; exact_mod_cast (show k ≤ n-1 by omega))
    have hd := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by linarith : 0 < C-c)).mp hb) hs
    apply le_trans _ (estimate n (by omega)).1
    change c ≤ curve s 290000/s^2
    apply (le_div_iff₀ (by positivity)).mpr
    unfold curve
    linarith only [hd]

theorem second_threshold (h : ℚ) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → C - h/(↑(n-1:ℕ):ℚ) ≤ ratio n) ↔ H ≤ h := by
  constructor
  · rintro ⟨N,ha⟩
    by_contra! he
    obtain ⟨n,hN,hn,hc,hb⟩ := witness N (500000/(H-h))
    let s : ℚ := (n-1:ℕ)
    have hs : 0 < s := by unfold s; exact_mod_cast (show 0 < n-1 by omega)
    have hx : (500000:ℚ) < s*(H-h) := (div_lt_iff₀ (by linarith : 0 < H-h)).mp hb
    have hu : C-h/s ≤ curve s 500000/s^2 := (ha n hN).trans ((estimate n hn).2 hc)
    have hv := (le_div_iff₀ (by positivity : 0 < s^2)).mp hu
    have hd : h/s*s^2 = h*s := by field_simp
    unfold curve at hv
    linarith only [hv,hx,hd]
  · intro hh
    refine ⟨68,fun n hn => le_trans ?_ (estimate n hn).1⟩
    let s : ℚ := (n-1:ℕ)
    have hs : 0 < s := by unfold s; exact_mod_cast (show 0 < n-1 by omega)
    change C-h/s ≤ curve s 290000/s^2
    apply (le_div_iff₀ (by positivity)).mpr
    have hd : h/s*s^2 = h*s := by field_simp
    have hx := mul_le_mul_of_nonneg_left hh hs.le
    unfold curve
    linarith only [hd,hx]

/-- No positive multiple of s! / s^13 is eventually guaranteed by this comparison. -/
theorem exponent (c : ℚ) (hc : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 68 ≤ n ∧ n%36=29 ∧
      gap n < c * ((n-1).factorial:ℚ)/(↑(n-1:ℕ):ℚ)^13 := by
  obtain ⟨n,hN,hn,hm,hx⟩ := witness N (C/c)
  refine ⟨n,hN,hn,hm,?_⟩
  let s := n-1
  have hs : (0:ℚ) < s := by exact_mod_cast (show 0 < s by unfold s; omega)
  have h : ratio n < (s:ℚ)*c := (below n hn hm).trans ((div_lt_iff₀ hc).mp hx)
  have ht : gap n < (s:ℚ)*c * scale s := (div_lt_iff₀ (scale_pos n (by omega))).mp h
  refine ht.trans_eq ?_
  change (s:ℚ)*c * scale s = c * (s.factorial:ℚ)/(s:ℚ)^13
  unfold scale
  field_simp

end Lift
#print axioms Lift.threshold
#print axioms Lift.second_threshold
#print axioms Lift.exponent

module

public import Level.Local.RowBase

/-!
# Clock control at counted scales

The scale 2^127 covers the early generations. By generation 710 the
block recurrence has doubled the length at least 71 times. From that
point the linear factor in the radius grows more slowly than the length.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime.Row7

theorem s_geom (j : ℕ) : (13/12 : ℝ)^j * 2^58 ≤ s j := by
  induction j with
  | zero => simp [s_zero]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (s_lower j)

theorem s_710 : (2 : ℝ)^129 ≤ s 710 := by
  have h : (2 : ℝ)^71 ≤ ((13/12 : ℝ)^10)^71 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul] at h
  calc
    (2 : ℝ)^129 = 2^71 * 2^58 := by norm_num
    _ ≤ (13/12 : ℝ)^710 * 2^58 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ s 710 := s_geom 710

theorem t_tail (j : ℕ) (hj : 710 ≤ j) : t j ≤ 8 * s j / 2^129 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h : t 710 ≤ 8 := by norm_num [t]
    linarith only [h, s_710]
  | succ j _ ih =>
    linarith only [t_succ j, t_ge j, s_lower j, ih]

/-- A bound in terms of any common upper bound for both lower estimates
of the source height. -/
theorem clock_scale (j : ℕ) {a : ℝ} (hc : 2 ^ 127 ≤ a) (hs : 0.2 * s j ≤ a) :
    128 * U j ≤ 2 ^ (-52 : ℤ) * a := by
  have ha : 0 ≤ a := by linarith only [hc]
  have ht : t j ≤ 8 * a / 2^126 := by
    rcases lt_or_ge j 710 with hj | hj
    · have hj' : (j : ℝ) ≤ 710 := by exact_mod_cast hj.le
      unfold t
      linarith only [hj', hc]
    · linarith only [t_tail j hj, hs, ha]
  have hs' : s j ≤ 5 * a := by linarith only [hs]
  have hp := mul_le_mul hs' ht (t_pos j).le (by positivity)
  rw [show (2 : ℝ)^(-52 : ℤ) = 1 / 2^52 by norm_num]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, U_sq]
  linarith only [hp, sq_nonneg a]

theorem clock (j : ℕ) :
    (row7.dmaxF j : ℝ) - row7.S j / 2 + mu * row7.zeta j / L3 ≤
      2 ^ (-52 : ℤ) * max ((2 : ℝ)^127) (row7.S j - row7.dmaxF j * L3) := by
  rw [s_eq]
  have hd : 0.2 * s j ≤ s j - row7.dmaxF j * L3 := by
    have h := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) (row7.dmaxF j))
    linarith only [h, dmax_small j, s_pos j]
  have hz : mu * row7.zeta j / L3 ≤ 64 * U j := by
    rw [div_le_iff₀ (by linarith only [L3_gt] : 0 < L3)]
    change mu * (64 * U j) ≤ _
    rw [mul_comm mu]
    exact mul_le_mul_of_nonneg_left (by linarith only [mu_lt, L3_gt] : mu ≤ L3)
        (mul_nonneg (by norm_num) (U_nonneg j))
  refine le_trans ?_ (clock_scale j (le_max_left _ _) (hd.trans (le_max_right _ _)))
  linarith only [dmax_le j, hz, U_nonneg j]

end CollatzPosDens.Level.FixedTime.Row7

end

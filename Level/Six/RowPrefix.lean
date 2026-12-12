module

public import Level.Six.RowBudget

/-!
# Prefix widths and the common upper conductor

The cumulative radius bound on the scale of the full binary length
is useful at the first few generations. It complements the square-root
estimate used to handle the terminal error.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime.Row6

theorem log_x (j : ℕ) : Real.log (x j) ≤ 0.121 * (j : ℝ) := by
  induction j with
  | zero => simp [x_zero]
  | succ j ih =>
    have hu : x (j + 1) / x j ≤ 1.120001 := (div_le_iff₀ (x_pos j)).mpr (x_upper j)
    have hl := Real.log_le_sub_one_of_pos (div_pos (x_pos (j + 1)) (x_pos j))
    rw [Real.log_div (x_pos _).ne' (x_pos _).ne'] at hl
    push_cast
    linarith only [ih, hu, hl]

theorem clip_exponent (j : ℕ) :
    -2 * (row6.r (j + 1) : ℝ)^2 / row6.B (j + 1) ≤ -37 * t j := by
  have hb : (0 : ℝ) < row6.B (j + 1) := by
    exact_mod_cast (show 0 < row6.B (j + 1) from B_pos _)
  have hu := U_nonneg j
  have hr := pow_le_pow_left₀ (by positivity) (r_lower j) 2
  rw [div_pow, mul_pow, U_sq] at hr
  rw [div_le_iff₀ hb]
  have h := mul_le_mul_of_nonneg_left (B_bounds j).2 (t_pos j).le
  linarith only [hr, h, mul_nonneg (s_pos j).le (t_pos j).le]

theorem clip (j : ℕ) :
    2 * Real.exp (-2 * (row6.r (j + 1) : ℝ)^2 / row6.B (j + 1)) ≤ (1 / 2^51) / x j ^ 2 := by
  have hx := x_pos j
  have h : -37 * t j ≤ -(52 * Real.log 2 + 2 * Real.log (x j)) := by
    unfold t
    linarith only [Real.log_two_lt_d9, log_x j, Nat.cast_nonneg (α := ℝ) j]
  have he := Real.exp_le_exp.mpr ((clip_exponent j).trans h)
  have h1 : 52 * Real.log 2 = Real.log (2^52) := by rw [Real.log_pow]; norm_num
  have h2 : 2 * Real.log (x j) = Real.log (x j ^ 2) := by rw [Real.log_pow]; norm_num
  rw [Real.exp_neg, Real.exp_add, h1, h2, Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at he
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem block_loss (j : ℕ) :
    1 - bmass (row6.blk (j + 1)) ≤ (1 / 2^51) / x j ^ 2 := by
  exact (one_sub_bmass_window_le (B_pos (j + 1)) (rad (j + 1))).trans (clip j)

theorem U_le_x (j : ℕ) : U j ≤ 30000 * x j := by
  unfold x
  linarith only [U_le j]

theorem R_le_x (j : ℕ) : (radSum row6.r j : ℝ) ≤ 13 * (30000 * x j) := by
  induction j with
  | zero =>
    have h : radSum row6.r 0 = 90000 := by simp [radSum, row6, radius]
    rw [h, x_zero]
    norm_num
  | succ j ih =>
    have h : radSum row6.r (j+1) = radSum row6.r j + row6.r (j+1) := by
      simp only [radSum, sum_range_succ]
    rw [h, Nat.cast_add]
    linarith only [ih, r_upper j, U_le_x j, x_lower j, x_pos j]

theorem dmax_gap (j : ℕ) {d : ℕ} (hd : row6.dminF j ≤ d) :
    ((row6.dmaxF j - d : ℕ) : ℝ) ≤ 26 * (30000 * x j) := by
  have hw : row6.dmaxF j ≤ row6.dminF j + 2 * radSum row6.r j :=
    dmaxOf_le_dminOf_add _ _ _
  have h : row6.dmaxF j - d ≤ 2 * radSum row6.r j := by omega
  have h' : ((row6.dmaxF j - d : ℕ) : ℝ) ≤ 2 * (radSum row6.r j : ℝ) := by
    exact_mod_cast h
  linarith only [h', R_le_x j]

theorem W_le_tight (j : ℕ) : (row6.W j : ℝ) ≤ 26 * (30000 * x j) + 1 := by
  rw [Sched.W, Nat.cast_add, Nat.cast_one]
  exact add_le_add (dmax_gap j le_rfl) le_rfl

theorem histogram_cost_tight (j : ℕ) :
    (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W j ≤ 600000 * x j := by
  have h := mul_le_mul (by norm_num : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) ≤ 0.751)
    (W_le_tight j) (Nat.cast_nonneg _) (by norm_num)
  linarith only [h, x_ge j]

theorem W_zero : row6.W 0 = 180001 := by
  norm_num [Sched.W, Sched.dmaxF, Sched.dminF, Sched.dmaxB, Sched.dminB, winHi, winLo,
    row6, block, radius]

theorem histogram_cost_zero :
    (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W 0 ≤ 140000 := by
  rw [W_zero]
  norm_num

theorem dmax_lower (j : ℕ) : 54000000 * x j ≤ (row6.dmaxB (j+1) : ℝ) := by
  have h : row6.B (j+1) ≤ 2 * row6.dmaxB (j+1) := by
    have := r_pos (j+1)
    unfold Sched.dmaxB winHi
    omega
  have h' : (row6.B (j+1) : ℝ) ≤ 2 * (row6.dmaxB (j+1) : ℝ) := by exact_mod_cast h
  unfold x
  linarith only [h', (B_bounds j).1]

theorem two_upper_x (j : ℕ) :
    (row6.dmaxB (j+1) : ℝ) + row6.dmaxB (j+2) ≤ 115000000 * x j := by
  unfold x
  linarith only [two_upper j, s_pos j]

theorem dmaxF_succ (j : ℕ) :
    row6.dmaxF (j+1) = row6.dmaxF j + row6.dmaxB (j+1) := by
  simp only [Sched.dmaxF, sum_range_succ]

theorem cumulative_pack (j : ℕ) : 3^row6.dmaxF (j+2) * 2^40 ≤ 2^row6.S j := by
  have h : row6.dmaxF (j+2) = row6.dmaxB (j+1) + row6.dmaxB (j+2) + row6.dmaxF j := by
    rw [dmaxF_succ (j+1), dmaxF_succ j, Nat.add_assoc, Nat.add_comm (row6.dmaxF j)]
  rw [h]
  exact two_pack j

theorem k_le_remaining (j : ℕ) {d : ℕ} (hd : d ≤ row6.dmaxF j) :
    row6.k j ≤ row6.dmaxF (j+1) - d := by
  rw [dmaxF_succ, k_eq]
  have := dminB_le_dmaxB (j+1)
  omega

theorem mix_cost_late (j : ℕ) (hj : 216 ≤ j) :
    (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W j * mix7 (row6.k j) < 0.000032 := by
  have h := Tm_bound j hj
  unfold Sched.Tm7 at h
  have h₀ : (0 : ℝ) ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * 2 ^ (-98 : ℤ) := by positivity
  linarith only [h, h₀]

end CollatzPosDens.Level.FixedTime.Row6

end

module

public import Level.Five.LateScheduleBlocks

/-!
# Fair probability removed by a late block

The log of the relative length grows at most 0.120001 per step.
The radius square grows fast enough to pay twice this amount in
the exponent of Hoeffding's inequality.
-/

@[expose] public section
namespace CollatzLocal.Five.LateSchedule

open CollatzPosDens.Level.FixedTime

noncomputable def x (j : ℕ) : ℝ := (lateLength j : ℝ) / lateLength 0
noncomputable def p (j : ℕ) : ℝ := 2 * Real.exp (-37) / (x j)^2

theorem x_pos (j : ℕ) : 0 < x j := div_pos (length_pos j) (length_pos 0)

theorem x_zero : x 0 = 1 := div_self (length_pos 0).ne'

theorem x_growth (j : ℕ) : 1.12 * x j ≤ x (j+1) := by
  rw [x, x, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (growth j) (length_pos 0).le

theorem x_mono : Monotone x := by
  apply monotone_nat_of_le_succ
  intro j
  linarith only [x_growth j, x_pos j]

theorem p_pos (j : ℕ) : 0 < p j :=
  div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sq_pos_of_pos (x_pos j))

theorem p_anti : Antitone p := by
  intro i j hij
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (x_pos i))
    (pow_le_pow_left₀ (x_pos i).le (x_mono hij) 2)

theorem log_x_le (j : ℕ) : Real.log (x j) ≤ 0.120001 * j := by
  induction j with
  | zero => simp [x_zero]
  | succ j ih =>
    have hl := length_pos j
    have hu := length_pos (j+1)
    have h := Real.log_le_sub_one_of_pos (div_pos hu hl)
    rw [Real.log_div hu.ne' hl.ne'] at h
    have hr := (div_le_iff₀ hl).mpr (late_bounds j).2.2
    rw [x, Real.log_div hl.ne' (length_pos 0).ne'] at ih
    rw [x, Real.log_div hu.ne' (length_pos 0).ne', Nat.cast_succ]
    linarith only [h, hr, ih]

theorem exponent_le (j : ℕ) :
    -2 * (r j : ℝ)^2 / B j ≤ -37 - 2 * Real.log (x j) := by
  have hb : 0 < (B j : ℝ) := by exact_mod_cast (show 0 < B j from block_pos j)
  have hjs := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (length_pos j).le
  have hlog := mul_le_mul_of_nonneg_right (log_x_le j) hb.le
  have hb' := mul_le_mul_of_nonneg_left (block_bounds j).2 (Nat.cast_nonneg (α := ℝ) j)
  rw [div_le_iff₀ hb]
  linarith only [(radius_sq j).2, hjs, (length_pos j), hlog, hb', (block_bounds j).2]

theorem hoeffding (j : ℕ) :
    1 - bmass (row5.blk (95 + j + 1)) ≤ p j := by
  have h : 1 - bmass (row5.blk (95 + j + 1)) ≤
      2 * Real.exp (-2 * (r j : ℝ)^2 / B j) :=
    one_sub_bmass_window_le (block_pos j) (twice_radius j)
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le j))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  have he : 2 * Real.log (x j) = Real.log ((x j)^2) := by rw [Real.log_pow, Nat.cast_ofNat]
  rw [he, Real.exp_sub, Real.exp_log (sq_pos_of_pos (x_pos j)), ← mul_div_assoc, p]

/-- For a second consecutive block the same error bound applies. -/
theorem hoeffding_next (j : ℕ) :
    1 - bmass (row5.blk (95 + j + 2)) ≤ p j := by
  rw [show 95+j+2 = 95+(j+1)+1 by omega]
  exact (hoeffding (j+1)).trans (p_anti (Nat.le_succ j))

end CollatzLocal.Five.LateSchedule
end

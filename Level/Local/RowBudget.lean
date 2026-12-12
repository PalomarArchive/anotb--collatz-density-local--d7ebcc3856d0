module

public import Level.Local.RowPack

/-!
# A uniform error budget for the reduced gate

After multiplying by the window width, both mixing errors and the
clipping error are bounded by constants times `1 / x j`. The normalized
length grows by at least 13/12, so a finite sum costs at most thirteen
times the first bound. The same estimates cover the terminal term.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime.Row7

theorem log_x (j : ℕ) : Real.log (x j) ≤ (j : ℝ) / 10 := by
  induction j with
  | zero => simp [x_zero]
  | succ j ih =>
    have hu : x (j+1) / x j ≤ 1.084 := (div_le_iff₀ (x_pos j)).mpr (x_upper j)
    have hl := Real.log_le_sub_one_of_pos (div_pos (x_pos (j+1)) (x_pos j))
    rw [Real.log_div (x_pos _).ne' (x_pos _).ne'] at hl
    push_cast
    linarith only [ih, hu, hl]

theorem clip_exponent (j : ℕ) :
    -2 * (row7.r (j+1) : ℝ)^2 / row7.B (j+1) ≤ -37 * t j := by
  have hb : (0 : ℝ) < row7.B (j+1) := by
    exact_mod_cast (show 0 < row7.B (j+1) from B_pos _)
  have hu := U_nonneg j
  have hr := pow_le_pow_left₀ (by positivity) (r_lower j) 2
  rw [div_pow, mul_pow, U_sq] at hr
  rw [div_le_iff₀ hb]
  have h := mul_le_mul_of_nonneg_left (B_bounds j).2 (t_pos j).le
  linarith only [hr, h, mul_nonneg (s_pos j).le (t_pos j).le]

theorem clip (j : ℕ) :
    2 * Real.exp (-2 * (row7.r (j+1) : ℝ)^2 / row7.B (j+1)) ≤ (1 / 2^51) / x j ^ 2 := by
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

theorem mix_bound (j k : ℕ) (hk : 2 ^ 54 * x j ≤ (k : ℝ)) :
    mix7 k ≤ (1 / 2^40) / x j ^ 2 := by
  have hx := x_pos j
  have hp : 0 < 2^54 * x j := by positivity
  unfold mix7
  calc
    _ ≤ (2 : ℝ)^68 / (2^54 * x j)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hp.le hk 2)
    _ = _ := by
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring

theorem window_cost (j : ℕ) {b y : ℝ} (hy : 0 ≤ y) (h : y ≤ b / x j ^ 2) :
    (row7.W j : ℝ) * y ≤ (65 * 2^29 * b) / x j := by
  have hx := x_pos j
  calc
    _ ≤ 65 * 2^29 * x j * (b / x j ^ 2) := mul_le_mul (W_le_x j) h hy (by positivity)
    _ = _ := by field_simp

theorem mix_cost (j k : ℕ) (hk : row7.k j ≤ k) :
    (row7.W j : ℝ) * mix7 k ≤ (65 * 2^29 * (1 / 2^40)) / x j := by
  have hk' : (row7.k j : ℝ) ≤ k := by exact_mod_cast hk
  exact window_cost j (by unfold mix7; positivity) (mix_bound j k ((k_lower j).trans hk'))

theorem E_bound (j : ℕ) : row7.E7 j ≤ 0.0477 / x j := by
  have h1 := mix_cost j _ le_rfl
  have h2 := mix_cost j _ (k_mono j)
  have h3 := window_cost j (by positivity) (clip j)
  unfold Sched.E7
  norm_num at h1 h2 h3 ⊢
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1, h2, h3, inv_pos.mpr (x_pos j)]

theorem Tm_bound (j : ℕ) : row7.Tm7 j ≤ 0.0477 := by
  have h := (mix_cost j _ le_rfl).trans (div_le_self (by positivity) (x_ge j))
  unfold Sched.Tm7
  norm_num at h ⊢
  linarith only [h]

theorem sum_bound (J : ℕ) : ∑ j ∈ range J, row7.E7 j + 13 * 0.0477 / x J ≤ 13 * 0.0477 := by
  induction J with
  | zero => simp [x_zero]
  | succ j ih =>
    rw [sum_range_succ]
    have h : 13 * 0.0477 / x (j+1) ≤ 12 * 0.0477 / x j := by
      rw [div_le_div_iff₀ (x_pos _) (x_pos _)]
      linarith only [x_lower j]
    have he := E_bound j
    simp only [div_eq_mul_inv] at h he ih ⊢
    linarith only [ih, h, he]

theorem budget_lt (J : ℕ) :
    ∑ j ∈ range J, row7.E7 j + row7.Tm7 J + 2 ^ (-10 : ℤ) < 0.669 := by
  have hx := x_pos J
  have h : 0 ≤ 13 * 0.0477 / x J := by positivity
  rw [show (2 : ℝ)^(-10 : ℤ) = 1 / 1024 by norm_num]
  linarith only [sum_bound J, Tm_bound J, h]

theorem budget (J : ℕ) :
    ∑ j ∈ range J, row7.E7 j + row7.Tm7 J + 2 ^ (-10 : ℤ) ≤ 8763 / 10000 :=
  (budget_lt J).le.trans (by norm_num)

end CollatzPosDens.Level.FixedTime.Row7

end

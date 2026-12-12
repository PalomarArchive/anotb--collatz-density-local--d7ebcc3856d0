module

public import Level.Local.Data

/-!
# A fixed-time schedule at conductor 9 · 2^54 + 3 · 2^29

The cumulative length grows by a twelfth, rounded up, at every step.
The squared scale for the next radius is the current length times
`1 + j/150`. This linear factor pays for the summable clipping errors.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

namespace Row7

def height : ℕ → ℕ
  | 0 => 2^58
  | j + 1 => height j + (height j + 11) / 12

def block : ℕ → ℕ
  | 0 => 2^58
  | j + 1 => (height j + 11) / 12

noncomputable def s (j : ℕ) : ℝ := height j
noncomputable def x (j : ℕ) : ℝ := s j / 2^58
noncomputable def t (j : ℕ) : ℝ := 1 + (j : ℝ) / 150
noncomputable def U (j : ℕ) : ℝ := √(s j * t j)

noncomputable def radius : ℕ → ℕ
  | 0 => 3 * 2^29
  | j + 1 => ⌈5 * U j / 4⌉₊

end Row7

/-- Fixed binary lengths and integer windows at the reduced mixing gate. -/
noncomputable def row7 : Sched where
  B := Row7.block
  r := Row7.radius
  k := fun j => (Row7.height j + 15) / 16
  lmax := fun j => Row7.s j / 50
  zeta := fun j => 64 * Row7.U j
  mT := fun j => 150 + j
  dT := fun j => (Row7.height j + 19) / 20

theorem row7_q : row7.q = 9 * 2^54 + 3 * 2^29 := by
  norm_num [Sched.q, Sched.dmaxB, winHi, row7, Row7.block, Row7.radius, Row7.height]

namespace Row7

theorem height_eq (j : ℕ) : row7.S j = height j := by
  induction j with
  | zero => simp [Sched.S, sumUpTo, row7, block, height]
  | succ j ih =>
    have hs : row7.S (j+1) = row7.S j + row7.B (j+1) := by
      simp only [Sched.S, sumUpTo, sum_range_succ]
    rw [hs, ih]
    rfl

theorem s_eq (j : ℕ) : (row7.S j : ℝ) = s j := by rw [height_eq, s]

theorem height_ge (j : ℕ) : 2^58 ≤ height j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [height]; exact ih.trans (Nat.le_add_right _ _)

theorem s_ge (j : ℕ) : (2 : ℝ)^58 ≤ s j := by
  unfold s
  exact_mod_cast height_ge j

theorem s_pos (j : ℕ) : 0 < s j := lt_of_lt_of_le (by norm_num) (s_ge j)

theorem s_zero : s 0 = 2^58 := by norm_num [s, height]

theorem s_succ (j : ℕ) : s (j+1) = s j + row7.B (j+1) := by
  unfold s
  rw [height, Nat.cast_add]
  rfl

theorem B_pos (j : ℕ) : 1 ≤ row7.B j := by
  cases j with
  | zero => exact Nat.one_le_two_pow
  | succ j =>
    change 1 ≤ (height j + 11) / 12
    have := height_ge j
    omega

theorem B_bounds (j : ℕ) :
    s j / 12 ≤ row7.B (j+1) ∧ (row7.B (j+1) : ℝ) ≤ 0.084 * s j := by
  have h1 : height j ≤ 12 * row7.B (j+1) := by
    change height j ≤ 12 * ((height j + 11) / 12)
    omega
  have h2 : 12 * row7.B (j+1) ≤ height j + 11 := by
    change 12 * ((height j + 11) / 12) ≤ _
    omega
  have h3 : s j ≤ 12 * (row7.B (j+1) : ℝ) := by unfold s; exact_mod_cast h1
  have h4 : 12 * (row7.B (j+1) : ℝ) ≤ s j + 11 := by unfold s; exact_mod_cast h2
  constructor <;> linarith only [h3, h4, s_ge j]

theorem s_lower (j : ℕ) : 13/12 * s j ≤ s (j+1) := by
  linarith only [s_succ j, (B_bounds j).1]

theorem s_upper (j : ℕ) : s (j+1) ≤ 1.084 * s j := by
  linarith only [s_succ j, (B_bounds j).2]

theorem x_ge (j : ℕ) : 1 ≤ x j := by
  unfold x
  linarith only [s_ge j]

theorem x_pos (j : ℕ) : 0 < x j := one_pos.trans_le (x_ge j)

theorem x_zero : x 0 = 1 := by norm_num [x, s_zero]

theorem x_lower (j : ℕ) : 13/12 * x j ≤ x (j+1) := by
  unfold x
  linarith only [s_lower j]

theorem x_upper (j : ℕ) : x (j+1) ≤ 1.084 * x j := by
  unfold x
  linarith only [s_upper j]

theorem t_ge (j : ℕ) : 1 ≤ t j := by
  unfold t
  exact le_add_of_nonneg_right (by positivity)

theorem t_pos (j : ℕ) : 0 < t j := one_pos.trans_le (t_ge j)

theorem t_succ (j : ℕ) : t (j+1) = t j + 1/150 := by
  unfold t
  push_cast
  ring

theorem t_le_x (j : ℕ) : t j ≤ x j := by
  induction j with
  | zero => norm_num [t, x_zero]
  | succ j ih => linarith only [ih, t_succ j, x_lower j, x_ge j]

theorem U_nonneg (j : ℕ) : 0 ≤ U j := Real.sqrt_nonneg _

theorem U_sq (j : ℕ) : U j ^ 2 = s j * t j :=
  Real.sq_sqrt (mul_nonneg (s_pos j).le (t_pos j).le)

theorem t_le_U (j : ℕ) : 2^29 * t j ≤ U j := by
  refine le_of_sq_le_sq ?_ (U_nonneg j)
  rw [U_sq]
  have h := t_le_x j
  unfold x at h
  linarith only [mul_le_mul_of_nonneg_right h (t_pos j).le]

theorem U_ge (j : ℕ) : 2^29 ≤ U j := by
  linarith only [t_le_U j, t_ge j]

theorem U_le (j : ℕ) : U j ≤ s j / 2^29 := by
  refine le_of_sq_le_sq ?_ (div_nonneg (s_pos j).le (by norm_num))
  rw [U_sq]
  have h := t_le_x j
  unfold x at h
  linarith only [mul_le_mul_of_nonneg_left h (s_pos j).le]

theorem U_succ (j : ℕ) : 1.04 * U j ≤ U (j+1) := by
  refine le_of_sq_le_sq ?_ (U_nonneg _)
  rw [mul_pow, U_sq, U_sq]
  have ht : t j ≤ t (j+1) := by linarith only [t_succ j]
  have hs : (1.04 : ℝ)^2 * s j ≤ s (j+1) := by linarith only [s_lower j, s_pos j]
  rw [← mul_assoc]
  exact mul_le_mul hs ht (t_pos j).le (s_pos _).le

theorem r_lower (j : ℕ) : 5 * U j / 4 ≤ (row7.r (j+1) : ℝ) := Nat.le_ceil _

theorem r_upper (j : ℕ) : (row7.r (j+1) : ℝ) ≤ 1.26 * U j := by
  have h : (row7.r (j+1) : ℝ) < 5 * U j / 4 + 1 :=
    Nat.ceil_lt_add_one (by have := U_nonneg j; positivity)
  linarith only [h, U_ge j]

theorem R_le (j : ℕ) : (radSum row7.r j : ℝ) ≤ 32 * U j := by
  induction j with
  | zero =>
    have h : radSum row7.r 0 = 3 * 2^29 := by
      simp [radSum, row7, radius]
    rw [h]
    push_cast
    linarith only [U_ge 0]
  | succ j ih =>
    have h : radSum row7.r (j+1) = radSum row7.r j + row7.r (j+1) := by
      simp only [radSum, sum_range_succ]
    rw [h, Nat.cast_add]
    linarith only [ih, r_upper j, U_succ j, U_nonneg j]

theorem W_le (j : ℕ) : (row7.W j : ℝ) ≤ 65 * U j := by
  have hw : row7.dmaxF j ≤ row7.dminF j + 2 * radSum row7.r j :=
    dmaxOf_le_dminOf_add _ _ _
  have h : row7.W j ≤ 2 * radSum row7.r j + 1 := by unfold Sched.W; omega
  have h' : (row7.W j : ℝ) ≤ 2 * radSum row7.r j + 1 := by exact_mod_cast h
  linarith only [h', R_le j, U_ge j]

theorem W_le_x (j : ℕ) : (row7.W j : ℝ) ≤ 65 * 2^29 * x j := by
  unfold x
  linarith only [W_le j, U_le j]

theorem dmax_le (j : ℕ) : (row7.dmaxF j : ℝ) ≤ s j / 2 + 32 * U j := by
  have hd : 2 * row7.dmaxF j ≤ row7.S j + 2 * radSum row7.r j :=
    two_mul_dmaxOf_le _ _ _
  have h : 2 * (row7.dmaxF j : ℝ) ≤ (row7.S j : ℝ) + 2 * radSum row7.r j := by
    exact_mod_cast hd
  rw [s_eq] at h
  linarith only [h, R_le j]

theorem dmax_small (j : ℕ) : (row7.dmaxF j : ℝ) ≤ 0.500001 * s j := by
  linarith only [dmax_le j, U_le j, s_pos j]

end Row7

theorem row7_start : row7.aR 1 ≤ (2 : ℝ)^127 + 1 := by
  have h : (0 : ℝ) ≤ row7.dminF 1 * L3 :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [L3_gt])
  rw [Sched.aR, Row7.s_eq]
  linarith only [Row7.s_upper 0, Row7.s_zero, h]

end CollatzPosDens.Level.FixedTime

end

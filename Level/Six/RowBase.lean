module

public import Level.Six.TerminalData

/-!
# The binary schedule at K = 6

Each block after the first has length 12% of the previous cumulative
length, rounded up. The radius is determined by the previous generation.
The initial precision is the largest number of ones permitted in
the first two blocks together.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

namespace Row6

def height : ℕ → ℕ
  | 0 => 900000000
  | j + 1 => height j + (3 * height j + 24) / 25

def block : ℕ → ℕ
  | 0 => 900000000
  | j + 1 => (3 * height j + 24) / 25

noncomputable def s (j : ℕ) : ℝ := height j
noncomputable def x (j : ℕ) : ℝ := s j / 900000000
noncomputable def t (j : ℕ) : ℝ := 1 + (j : ℝ) / 150
noncomputable def U (j : ℕ) : ℝ := √(s j * t j)

noncomputable def radius : ℕ → ℕ
  | 0 => 90000
  | j + 1 => ⌈3 * U j / 2⌉₊

end Row6

/-- Fixed binary lengths and integer windows at the reduced mixing gate. -/
noncomputable def row6 : Sched where
  B := Row6.block
  r := Row6.radius
  k := fun j => winLo (Row6.block (j+1)) (Row6.radius (j+1))
  lmax := fun j => 0.026 * Row6.s j
  zeta := fun j => 40 * Row6.U j
  mT := fun j => 150 + j
  dT := fun j => (8 * Row6.height j + 124) / 125

/-- Upper precision for the initial selection. -/
def Sched.qInitial (σ : Sched) : ℕ := σ.dmaxF 1

namespace Row6

theorem height_eq (j : ℕ) : row6.S j = height j := by
  induction j with
  | zero => simp [Sched.S, sumUpTo, row6, block, height]
  | succ j ih =>
    have hs : row6.S (j+1) = row6.S j + row6.B (j+1) := by
      simp only [Sched.S, sumUpTo, sum_range_succ]
    rw [hs, ih]
    rfl

theorem s_eq (j : ℕ) : (row6.S j : ℝ) = s j := by rw [height_eq, s]

theorem height_ge (j : ℕ) : 900000000 ≤ height j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [height]; exact ih.trans (Nat.le_add_right _ _)

theorem s_ge (j : ℕ) : 900000000 ≤ s j := by
  unfold s
  exact_mod_cast height_ge j

theorem s_pos (j : ℕ) : 0 < s j := lt_of_lt_of_le (by norm_num) (s_ge j)

theorem s_zero : s 0 = 900000000 := by norm_num [s, height]

theorem s_succ (j : ℕ) : s (j+1) = s j + row6.B (j+1) := by
  unfold s
  rw [height, Nat.cast_add]
  rfl

theorem B_pos (j : ℕ) : 1 ≤ row6.B j := by
  cases j with
  | zero => norm_num [row6, block]
  | succ j =>
    change 1 ≤ (3 * height j + 24) / 25
    have := height_ge j
    omega

theorem B_bounds (j : ℕ) :
    0.12 * s j ≤ row6.B (j+1) ∧ (row6.B (j+1) : ℝ) ≤ 0.120001 * s j := by
  have h1 : 3 * height j ≤ 25 * row6.B (j+1) := by
    change 3 * height j ≤ 25 * ((3 * height j + 24) / 25)
    omega
  have h2 : 25 * row6.B (j+1) ≤ 3 * height j + 24 := by
    change 25 * ((3 * height j + 24) / 25) ≤ _
    omega
  have h3 : 3 * s j ≤ 25 * (row6.B (j+1) : ℝ) := by unfold s; exact_mod_cast h1
  have h4 : 25 * (row6.B (j+1) : ℝ) ≤ 3 * s j + 24 := by unfold s; exact_mod_cast h2
  constructor <;> linarith only [h3, h4, s_ge j]

theorem s_lower (j : ℕ) : 1.12 * s j ≤ s (j+1) := by
  linarith only [s_succ j, (B_bounds j).1]

theorem s_upper (j : ℕ) : s (j+1) ≤ 1.120001 * s j := by
  linarith only [s_succ j, (B_bounds j).2]

theorem x_ge (j : ℕ) : 1 ≤ x j := by
  unfold x
  linarith only [s_ge j]

theorem x_pos (j : ℕ) : 0 < x j := one_pos.trans_le (x_ge j)

theorem x_zero : x 0 = 1 := by norm_num [x, s_zero]

theorem x_lower (j : ℕ) : 1.12 * x j ≤ x (j+1) := by
  unfold x
  linarith only [s_lower j]

theorem x_upper (j : ℕ) : x (j+1) ≤ 1.120001 * x j := by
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

theorem t_le_U (j : ℕ) : 30000 * t j ≤ U j := by
  refine le_of_sq_le_sq ?_ (U_nonneg j)
  rw [U_sq]
  have h := t_le_x j
  unfold x at h
  linarith only [mul_le_mul_of_nonneg_right h (t_pos j).le]

theorem U_ge (j : ℕ) : 30000 ≤ U j := by
  linarith only [t_le_U j, t_ge j]

theorem U_le (j : ℕ) : U j ≤ s j / 30000 := by
  refine le_of_sq_le_sq ?_ (div_nonneg (s_pos j).le (by norm_num))
  rw [U_sq]
  have h := t_le_x j
  unfold x at h
  linarith only [mul_le_mul_of_nonneg_left h (s_pos j).le]

theorem U_succ (j : ℕ) : 1.058 * U j ≤ U (j+1) := by
  refine le_of_sq_le_sq ?_ (U_nonneg _)
  rw [mul_pow, U_sq, U_sq]
  have ht : t j ≤ t (j+1) := by linarith only [t_succ j]
  have hs : (1.058 : ℝ)^2 * s j ≤ s (j+1) := by linarith only [s_lower j, s_pos j]
  rw [← mul_assoc]
  exact mul_le_mul hs ht (t_pos j).le (s_pos _).le

theorem r_lower (j : ℕ) : 3 * U j / 2 ≤ (row6.r (j+1) : ℝ) := Nat.le_ceil _

theorem r_upper (j : ℕ) : (row6.r (j+1) : ℝ) ≤ 1.501 * U j := by
  have h : (row6.r (j+1) : ℝ) < 3 * U j / 2 + 1 :=
    Nat.ceil_lt_add_one (by have := U_nonneg j; positivity)
  linarith only [h, U_ge j]

theorem R_le (j : ℕ) : (radSum row6.r j : ℝ) ≤ 27 * U j := by
  induction j with
  | zero =>
    have h : radSum row6.r 0 = 90000 := by
      simp [radSum, row6, radius]
    rw [h]
    push_cast
    linarith only [U_ge 0]
  | succ j ih =>
    have h : radSum row6.r (j+1) = radSum row6.r j + row6.r (j+1) := by
      simp only [radSum, sum_range_succ]
    rw [h, Nat.cast_add]
    linarith only [ih, r_upper j, U_succ j, U_nonneg j]

theorem W_le (j : ℕ) : (row6.W j : ℝ) ≤ 55 * U j := by
  have hw : row6.dmaxF j ≤ row6.dminF j + 2 * radSum row6.r j :=
    dmaxOf_le_dminOf_add _ _ _
  have h : row6.W j ≤ 2 * radSum row6.r j + 1 := by unfold Sched.W; omega
  have h' : (row6.W j : ℝ) ≤ 2 * radSum row6.r j + 1 := by exact_mod_cast h
  linarith only [h', R_le j, U_ge j]

theorem W_le_x (j : ℕ) : (row6.W j : ℝ) ≤ 55 * 30000 * x j := by
  unfold x
  linarith only [W_le j, U_le j]

theorem dmax_le (j : ℕ) : (row6.dmaxF j : ℝ) ≤ s j / 2 + 27 * U j := by
  have hd : 2 * row6.dmaxF j ≤ row6.S j + 2 * radSum row6.r j :=
    two_mul_dmaxOf_le _ _ _
  have h : 2 * (row6.dmaxF j : ℝ) ≤ (row6.S j : ℝ) + 2 * radSum row6.r j := by
    exact_mod_cast hd
  rw [s_eq] at h
  linarith only [h, R_le j]

theorem dmax_small (j : ℕ) : (row6.dmaxF j : ℝ) ≤ 0.5009 * s j := by
  linarith only [dmax_le j, U_le j, s_pos j]

theorem rad (j : ℕ) : 2 * row6.r j ≤ row6.B j := by
  cases j with
  | zero => norm_num [row6, radius, block]
  | succ j =>
    have h : 2 * (row6.r (j+1) : ℝ) ≤ row6.B (j+1) := by
      linarith only [r_upper j, U_le j, (B_bounds j).1, s_pos j]
    exact_mod_cast h

theorem r0_sq : 8 * row6.B 0 ≤ row6.r 0 ^ 2 := by norm_num [row6, block, radius]

theorem dmin0 : 8 ≤ row6.dminB 0 := by
  norm_num [Sched.dminB, winLo, row6, block, radius]

theorem r_pos (j : ℕ) : 1 ≤ row6.r j := by
  cases j with
  | zero => norm_num [row6, radius]
  | succ j =>
    have h : (1 : ℝ) ≤ row6.r (j+1) := by linarith only [r_lower j, U_ge j]
    exact_mod_cast h

theorem dminB_le_dmaxB (j : ℕ) : row6.dminB j ≤ row6.dmaxB j := by
  have := r_pos j
  unfold Sched.dminB Sched.dmaxB winLo winHi
  omega

theorem dminB_add_dmaxB (j : ℕ) : row6.dminB j + row6.dmaxB j = row6.B j := by
  have := rad j
  unfold Sched.dminB Sched.dmaxB winLo winHi
  omega

theorem dminF_add_dmaxF (j : ℕ) : row6.dminF j + row6.dmaxF j = row6.S j := by
  unfold Sched.dminF Sched.dmaxF Sched.S sumUpTo
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => dminB_add_dmaxB i

theorem dmin_lower (j : ℕ) : 0.4991 * s j ≤ (row6.dminF j : ℝ) := by
  have h : (row6.dminF j : ℝ) + row6.dmaxF j = row6.S j := by
    exact_mod_cast dminF_add_dmaxF j
  rw [s_eq] at h
  linarith only [h, dmax_small j]

theorem k_eq (j : ℕ) : row6.k j = row6.dminB (j+1) := rfl

theorem U_zero : U 0 = 30000 := by
  have h := U_sq 0
  rw [s_zero, show t 0 = 1 by norm_num [t]] at h
  exact le_antisymm (le_of_sq_le_sq (by linarith only [h]) (by norm_num))
    (le_of_sq_le_sq (by linarith only [h]) (U_nonneg 0))

theorem r_one : row6.r 1 = 45000 := by
  change ⌈3 * U 0 / 2⌉₊ = 45000
  rw [Nat.ceil_eq_iff (by norm_num), U_zero]
  norm_num

theorem dmaxB_zero : row6.dmaxB 0 = 450090000 := by
  norm_num [Sched.dmaxB, row6, block, radius, winHi]

theorem dmaxB_one : row6.dmaxB 1 = 54045000 := by
  rw [Sched.dmaxB, r_one]
  norm_num [row6, block, height, winHi]

theorem k_zero : row6.k 0 = 53955000 := by
  rw [k_eq, Sched.dminB, r_one]
  norm_num [row6, block, height, winLo]

end Row6

/-- The upper endpoint of the two-block count window. -/
theorem row6_qInitial : row6.qInitial = 504135000 := by
  rw [Sched.qInitial, Sched.dmaxF, sum_range_succ, sum_range_one,
    Row6.dmaxB_zero, Row6.dmaxB_one]

/-- The original potential uses the lower endpoint for the second block. -/
theorem row6_q : row6.q = 504045000 := by
  rw [Sched.q, Row6.dmaxB_zero, Row6.k_zero]

end CollatzPosDens.Level.FixedTime

end

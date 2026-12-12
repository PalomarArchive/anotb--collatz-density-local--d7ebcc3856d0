module

public import Level.Six.RowBase

/-!
# The first terminal generation and the excess of the odd count

Twelve increments of the binary length multiply it by a factor
between 3.89 and 3.90. After eighteen such groups the terminal
estimates apply, and every larger generation remains in range.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime.Row6

theorem s_geom (j : ℕ) :
    1.12^j * 900000000 ≤ s j ∧ s j ≤ 1.120001^j * 900000000 := by
  induction j with
  | zero => simp [s_zero]
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans (s_lower j),
      (s_upper j).trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem s_216 : 2^65 ≤ s 216 ∧ s 216 ≤ 4 * 10^19 := by
  have h₁ : (3.89 : ℝ)^18 ≤ ((1.12 : ℝ)^12)^18 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : ((1.120001 : ℝ)^12)^18 ≤ (3.90 : ℝ)^18 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul] at h₁ h₂
  constructor
  · calc
      (2 : ℝ)^65 ≤ 3.89^18 * 900000000 := by norm_num
      _ ≤ 1.12^216 * 900000000 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
      _ ≤ s 216 := (s_geom 216).1
  · calc
      s 216 ≤ 1.120001^216 * 900000000 := (s_geom 216).2
      _ ≤ 3.90^18 * 900000000 := mul_le_mul_of_nonneg_right h₂ (by norm_num)
      _ ≤ 4 * 10^19 := by norm_num

theorem s_late (j : ℕ) (hj : 216 ≤ j) : 2^65 ≤ s j := by
  induction j, hj using Nat.le_induction with
  | base => exact s_216.1
  | succ j _ ih => linarith only [ih, s_lower j]

theorem t_late (j : ℕ) (hj : 216 ≤ j) : t j ≤ 2.44 * s j / 2^65 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have ht : t 216 = 2.44 := by norm_num [t]
    linarith only [ht, s_216.1]
  | succ j _ ih => linarith only [ih, t_succ j, t_ge j, s_lower j]

theorem U_late (j : ℕ) (hj : 216 ≤ j) : U j ≤ s j / 3000000000 := by
  refine le_of_sq_le_sq ?_ (div_nonneg (s_pos j).le (by norm_num))
  rw [U_sq]
  have h := mul_le_mul_of_nonneg_left (t_late j hj) (s_pos j).le
  linarith only [h, sq_nonneg (s j)]

theorem start : row6.aR 216 ≤ (2 : ℝ)^63 + 1 := by
  rw [Sched.aR, s_eq]
  have h := mul_le_mul_of_nonneg_left L3_gt.le (Nat.cast_nonneg (α := ℝ) (row6.dminF 216))
  linarith only [h, dmin_lower 216, s_216.2]

theorem excess (j : ℕ) :
    (row6.dmaxF j : ℝ) - row6.S j / 2 + mu * row6.zeta j / L3 ≤ 33 * U j := by
  have h : mu * row6.zeta j / L3 ≤ 6 * U j := by
    rw [div_le_iff₀ (by linarith only [L3_gt] : 0 < L3)]
    change mu * (40 * U j) ≤ _
    have hu := U_nonneg j
    linarith only [mul_le_mul_of_nonneg_left L3_gt.le hu,
      mul_le_mul_of_nonneg_right mu_lt.le hu, hu]
  rw [s_eq]
  linarith only [h, dmax_le j]

theorem clock (j : ℕ) (hj : 216 ≤ j) :
    (row6.dmaxF j : ℝ) - row6.S j / 2 + mu * row6.zeta j / L3 ≤
      2 ^ (-24 : ℤ) * (row6.S j - row6.dmaxF j * L3) := by
  refine (excess j).trans ?_
  rw [s_eq, show (2 : ℝ)^(-24 : ℤ) = 1 / 2^24 by norm_num]
  have h := mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (α := ℝ) (row6.dmaxF j))
  linarith only [h, dmax_small j, s_pos j, U_late j hj]

end CollatzPosDens.Level.FixedTime.Row6

end

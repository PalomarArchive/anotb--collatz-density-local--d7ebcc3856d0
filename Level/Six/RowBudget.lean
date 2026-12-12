module

public import Level.Six.RowPack

/-!
# Terminal error at the large generations

The window-width factor costs at most 42 times the radius scale.
At generation 216 the square of the level already makes the terminal
charge less than 63 millionths. The same argument holds thereafter.
-/

@[expose] public section

namespace CollatzPosDens.Level.FixedTime.Row6

theorem width_cost (j : ℕ) :
    (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W j ≤ 42 * U j := by
  have h := mul_le_mul (by norm_num : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) ≤ 0.751)
    (W_le j) (Nat.cast_nonneg _) (by norm_num)
  linarith only [h, U_nonneg j]

theorem mix_bound (j : ℕ) : mix7 (row6.k j) ≤ (2 : ℝ)^68 / (0.0599 * s j)^2 := by
  have hs := s_pos j
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (k_lower j) 2)

theorem Tm_bound (j : ℕ) (hj : 216 ≤ j) : row6.Tm7 j < 0.000063 := by
  have hs := s_pos j
  have hw : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W j ≤ 42 * (s j / 3000000000) := by
    linarith only [width_cost j, U_late j hj]
  have h98 : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * 2 ^ (-98 : ℤ) ≤ 2 ^ (-98 : ℤ) := by
    norm_num
  have hm : 0 ≤ mix7 (row6.k j) := by unfold mix7; positivity
  calc
    row6.Tm7 j = 2 * ((3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * row6.W j) * mix7 (row6.k j) +
        (3 / 4 + 2 ^ (-39 : ℤ)) * 2 ^ (-98 : ℤ) := by unfold Sched.Tm7; ring
    _ ≤ 2 * (42 * (s j / 3000000000)) * (2^68 / (0.0599 * s j)^2) + 2 ^ (-98 : ℤ) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) (mix_bound j) hm
        (by positivity)) h98
    _ = 84 * 2^68 / (3000000000 * 0.0599^2 * s j) + 2 ^ (-98 : ℤ) := by
      congr 1
      field_simp
      norm_num
    _ ≤ 84 * 2^68 / (3000000000 * 0.0599^2 * 2^65) + 2 ^ (-98 : ℤ) := by
      gcongr
      exact s_late j hj
    _ < 0.000063 := by norm_num

theorem reserve (j : ℕ) (hj : 216 ≤ j) :
    row6.Tm7 j + 2 ^ (-10 : ℤ) ≤ 0.09 := by
  rw [show (2 : ℝ)^(-10 : ℤ) = 1 / 1024 by norm_num]
  linarith only [Tm_bound j hj]

end CollatzPosDens.Level.FixedTime.Row6

end

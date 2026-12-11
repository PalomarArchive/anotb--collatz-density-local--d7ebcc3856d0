module

public import Level.Route.Defs

/-! # Threshold comparisons for deterministic additive routing

The two comparisons use only the period formula and powers of two.
The large lower bound on the final precision enters through a
comparison of real exponents.
-/

@[expose] public section

namespace Route

set_option exponentiation.threshold 300

private theorem log_period_le (n : ℕ) : Real.log (P n : ℝ) ≤ (9 / 8) * (n : ℝ) := by
  unfold P
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h3 : Real.log 3 ≤ 9 / 8 := by linarith [Real.log_three_lt_d9]
  calc
    _ ≤ (((n - 1 : ℕ) : ℝ)) * (9 / 8) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (9 / 8) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by norm_num)
    _ = _ := mul_comm _ _

private theorem log_two_lb : (2 / 3 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem cast_pow_lower {n a : ℕ} (h : 2 ^ a ≤ n) :
    (2 : ℝ) ^ a ≤ (n : ℝ) := by
  exact_mod_cast h

private theorem rpow_upper {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (h : x ≤ 2 ^ a)
    (hy : 0 ≤ y) (hab : (a : ℝ) * y ≤ (b : ℝ)) :
    x ^ y ≤ (2 : ℝ) ^ b := by
  calc
    _ ≤ ((2 : ℝ) ^ a) ^ y := Real.rpow_le_rpow hx h hy
    _ = (2 : ℝ) ^ ((a : ℝ) * y) := (Real.rpow_natCast_mul (by norm_num) a y).symm
    _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
    _ = _ := Real.rpow_natCast _ _

private theorem rpow_lower {x y : ℝ} {a b : ℕ} (h : (2 : ℝ) ^ a ≤ x)
    (hy : 0 ≤ y) (hab : (b : ℝ) ≤ (a : ℝ) * y) :
    (2 : ℝ) ^ b ≤ x ^ y := by
  calc
    _ = (2 : ℝ) ^ (b : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((a : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
    _ = ((2 : ℝ) ^ a) ^ y := Real.rpow_natCast_mul (by norm_num) a y
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h hy

/-- The initial period cost fits below the intermediate threshold. -/
theorem good_threshold {q r : ℕ} (hq : 2 ^ 120 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hr : 2 ^ 224 ≤ r) :
    Real.log (P q : ℝ) * ((q : ℝ) ^ (487 / 400 : ℝ)) <
      Real.log 2 * ((r : ℝ) ^ (487 / 400 : ℝ)) := by
  have hq₀ : 0 ≤ (q : ℝ) := le_trans (by positivity) (cast_pow_lower hq)
  have hq₁ : (q : ℝ) ≤ 2 ^ 122 := by exact_mod_cast hq'
  have hq₂ : (q : ℝ) ^ (487 / 400 : ℝ) ≤ 2 ^ 149 :=
    rpow_upper hq₀ hq₁ (by norm_num) (by norm_num)
  have hr₁ : (2 : ℝ) ^ 272 ≤ (r : ℝ) ^ (487 / 400 : ℝ) :=
    rpow_lower (cast_pow_lower hr) (by norm_num) (by norm_num)
  calc
    _ ≤ (9 / 8 * 2 ^ 122 : ℝ) * 2 ^ 149 :=
      mul_le_mul ((log_period_le q).trans (mul_le_mul_of_nonneg_left hq₁ (by norm_num)))
        hq₂ (Real.rpow_nonneg hq₀ _) (by positivity)
    _ < (2 / 3 : ℝ) * 2 ^ 272 := by norm_num
    _ ≤ _ := mul_le_mul log_two_lb hr₁ (by positivity) (Real.log_nonneg (by norm_num))

/-- At the final precision the extra exponent pays for the intermediate cost. -/
theorem bad_threshold {r n : ℕ} (hr : 2 ^ 224 ≤ r) (hr' : r ≤ 2 ^ 225)
    (hn : 2 ^ 1273 ≤ n) :
    Real.log (P n : ℝ) * ((r : ℝ) ^ (487 / 400 : ℝ)) <
      Real.log 2 * ((n : ℝ) ^ (487 / 400 : ℝ)) := by
  have hr₀ : 0 ≤ (r : ℝ) := le_trans (by positivity) (cast_pow_lower hr)
  have hr₁ : (r : ℝ) ≤ 2 ^ 225 := by exact_mod_cast hr'
  have hr₂ : (r : ℝ) ^ (487 / 400 : ℝ) ≤ 2 ^ 274 :=
    rpow_upper hr₀ hr₁ (by norm_num) (by norm_num)
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) (cast_pow_lower hn)
  have hn₁ : (2 : ℝ) ^ 276 ≤ (n : ℝ) ^ (87 / 400 : ℝ) :=
    rpow_lower (cast_pow_lower hn) (by norm_num) (by norm_num)
  have gap : (9 / 8 * 2 ^ 274 : ℝ) < 2 / 3 * 2 ^ 276 := by
    norm_num
  calc
    _ ≤ 9 / 8 * (n : ℝ) * 2 ^ 274 :=
      mul_le_mul (log_period_le n) hr₂ (Real.rpow_nonneg hr₀ _) (by positivity)
    _ = (9 / 8 * 2 ^ 274 : ℝ) * n := mul_right_comm _ _ _
    _ < ((2 / 3 : ℝ) * 2 ^ 276) * n := mul_lt_mul_of_pos_right gap hn₀
    _ ≤ (Real.log 2 * ((n : ℝ) ^ (87 / 400 : ℝ))) * n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul log_two_lb hn₁ (by positivity) (Real.log_nonneg (by norm_num))) hn₀.le
    _ = _ := by
      rw [show (487 / 400 : ℝ) = 1 + 87 / 400 by norm_num, Real.rpow_add hn₀,
        Real.rpow_one, mul_right_comm, mul_assoc]

end Route

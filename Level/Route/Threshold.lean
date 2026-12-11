module

public import Level.Route.Defs

/-! # Threshold comparisons for deterministic additive routing

The two comparisons use only the period formula and powers of two.
The large lower bound on the final precision enters through a
comparison of real exponents.
-/

@[expose] public section

namespace Route

private theorem log_period_le (n : ℕ) : Real.log (P n : ℝ) ≤ 2 * (n : ℝ) := by
  unfold P
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h3 : Real.log 3 ≤ 2 := by
    calc
      _ ≤ (3 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 2 := by norm_num
  calc
    _ ≤ (((n - 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by norm_num)
    _ = _ := mul_comm _ _

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  calc
    _ = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)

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
    (hr : 2 ^ 250 ≤ r) :
    Real.log (P q : ℝ) * ((q : ℝ) ^ (201 / 200 : ℝ)) <
      Real.log 2 * ((r : ℝ) ^ (201 / 200 : ℝ)) := by
  have hq₀ : 0 ≤ (q : ℝ) := le_trans (by positivity) (cast_pow_lower hq)
  have hq₁ : (q : ℝ) ≤ 2 ^ 122 := by exact_mod_cast hq'
  have hq₂ : (q : ℝ) ^ (201 / 200 : ℝ) ≤ 2 ^ 124 :=
    rpow_upper hq₀ hq₁ (by norm_num) (by norm_num)
  have hr₁ : (2 : ℝ) ^ 250 ≤ (r : ℝ) ^ (201 / 200 : ℝ) :=
    rpow_lower (cast_pow_lower hr) (by norm_num) (by norm_num)
  calc
    _ ≤ (2 * 2 ^ 122 : ℝ) * 2 ^ 124 :=
      mul_le_mul ((log_period_le q).trans (mul_le_mul_of_nonneg_left hq₁ (by norm_num)))
        hq₂ (Real.rpow_nonneg hq₀ _) (by positivity)
    _ < (1 / 2 : ℝ) * 2 ^ 250 := by norm_num
    _ ≤ _ := mul_le_mul half_le_log_two hr₁ (by positivity) (Real.log_nonneg (by norm_num))

/-- At the final precision the extra exponent pays for the intermediate cost. -/
theorem bad_threshold {r n : ℕ} (hr : 2 ^ 250 ≤ r) (hr' : r ≤ 2 ^ 251)
    (hn : 2 ^ 65536 ≤ n) :
    Real.log (P n : ℝ) * ((r : ℝ) ^ (201 / 200 : ℝ)) <
      Real.log 2 * ((n : ℝ) ^ (201 / 200 : ℝ)) := by
  have hr₀ : 0 ≤ (r : ℝ) := le_trans (by positivity) (cast_pow_lower hr)
  have hr₁ : (r : ℝ) ≤ 2 ^ 251 := by exact_mod_cast hr'
  have hr₂ : (r : ℝ) ^ (201 / 200 : ℝ) ≤ 2 ^ 254 :=
    rpow_upper hr₀ hr₁ (by norm_num) (by norm_num)
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) (cast_pow_lower hn)
  have hn₁ : (2 : ℝ) ^ 320 ≤ (n : ℝ) ^ (1 / 200 : ℝ) :=
    rpow_lower (cast_pow_lower hn) (by norm_num) (by norm_num)
  have gap : (2 * 2 ^ 254 : ℝ) < 1 / 2 * 2 ^ 320 := by
    rw [show (320 : ℕ) = 66 + 254 from rfl, pow_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  calc
    _ ≤ 2 * (n : ℝ) * 2 ^ 254 :=
      mul_le_mul (log_period_le n) hr₂ (Real.rpow_nonneg hr₀ _) (by positivity)
    _ = (2 * 2 ^ 254 : ℝ) * n := mul_right_comm _ _ _
    _ < ((1 / 2 : ℝ) * 2 ^ 320) * n := mul_lt_mul_of_pos_right gap hn₀
    _ ≤ (Real.log 2 * ((n : ℝ) ^ (1 / 200 : ℝ))) * n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul half_le_log_two hn₁ (by positivity) (Real.log_nonneg (by norm_num))) hn₀.le
    _ = _ := by
      rw [show (201 / 200 : ℝ) = 1 + 1 / 200 by norm_num, Real.rpow_add hn₀,
        Real.rpow_one, mul_right_comm, mul_assoc]

end Route

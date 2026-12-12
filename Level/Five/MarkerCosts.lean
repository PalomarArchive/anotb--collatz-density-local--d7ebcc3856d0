module

public import Level.Five.LateMomentDefs

/-!
# Numerical costs of the two complete-block markers

A fixed prefix contributes at most one thirty-second to the
normalized mean. The remaining square-root term uses the full
one-block or two-block length.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open LateSchedule LatePrices

variable {t j : ℕ}

private theorem marker_high_cost (hM : Comparison (masses t)) (hj : Middle j) :
    Real.sqrt (K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j)) ≤
      0.0015 * masses t 1 := by
  have p := table_M hM.base hj.1
  linarith only [p.pair_first hM.base (hM.mass_le j), p.pair_second hM.base, hM.base]

private theorem marker_low_error (hM : Comparison (masses t)) (hj : Middle j) :
    K j * (7 / 2 ^ 80) ≤ 0.000003 * masses t 1 := by
  unfold K
  linarith only [scale_linear j, hj.2, hM.base]

private theorem marker_cost {V : ℕ} {c price : ℝ} (hM : Comparison (masses t))
    (hj : Middle j) (hc : 0 ≤ c) (hV : (V : ℝ) ≤ c ^ 2 * lateLength j)
    (hp : (1 / 32 + c / 4) * 1.001211 + 0.000003 + 0.0015 ≤ price) :
    (1 / 32 + Real.sqrt V / (4 * Real.sqrt (lateLength j))) *
        (masses t (j + 1) + D j (masses t j) (kM j)) +
      K j * (7 / 2 ^ 80) +
      (Real.sqrt (K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j))) ≤
        price * masses t 1 := by
  have hs := length_pos j
  have hb := b_pos hM.base
  have hr : Real.sqrt V ≤ c * Real.sqrt (lateLength j) := by
    apply le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg V), Real.sq_sqrt hs.le]
    exact hV
  have hq : Real.sqrt V / (4 * Real.sqrt (lateLength j)) ≤ c / 4 := by
    rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos_of_pos hs))]
    linarith only [hr]
  have hm : masses t (j + 1) + D j (masses t j) (kM j) ≤ 1.001211 * masses t 1 := by
    linarith only [(hM.stable_next j).2, D_M hM.base (hM.mass_le j) hj.1]
  have hlow : (1 / 32 + Real.sqrt V / (4 * Real.sqrt (lateLength j))) *
      (masses t (j + 1) + D j (masses t j) (kM j)) ≤
        (1 / 32 + c / 4) * (1.001211 * masses t 1) := by
    have hl : 0 ≤ 1 / 32 + Real.sqrt V / (4 * Real.sqrt (lateLength j)) :=
      add_nonneg (by norm_num)
        (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    refine (mul_le_mul_of_nonneg_left hm hl).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hq]) (mul_nonneg (by norm_num) hb.le)
  linarith only [hlow, marker_low_error hM hj, marker_high_cost hM hj,
    mul_le_mul_of_nonneg_right hp hb.le]

theorem marker_cost_one (hM : Comparison (masses t)) (hj : Middle j) :
    (1 / 32 + Real.sqrt (B j) / (4 * Real.sqrt (lateLength j))) *
        (masses t (j + 1) + D j (masses t j) (kM j)) +
      K j * (7 / 2 ^ 80) +
      (Real.sqrt (K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j))) ≤
        0.122 * masses t 1 := by
  refine marker_cost (c := 0.35) hM hj (by norm_num) ?_ (by norm_num)
  linarith only [(block_bounds j).2, length_pos j]

theorem marker_cost_two (hM : Comparison (masses t)) (hj : Middle j) :
    (1 / 32 + Real.sqrt (jointLength j) / (4 * Real.sqrt (lateLength j))) *
        (masses t (j + 1) + D j (masses t j) (kM j)) +
      K j * (7 / 2 ^ 80) +
      (Real.sqrt (K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j))) ≤
        0.162 * masses t 1 := by
  refine marker_cost (c := 0.51) hM hj (by norm_num) ?_ (by norm_num)
  rw [jointLength, Nat.cast_add]
  linarith only [joint_length j, length_pos j]

end CollatzLocal.Five.LateMoment
end

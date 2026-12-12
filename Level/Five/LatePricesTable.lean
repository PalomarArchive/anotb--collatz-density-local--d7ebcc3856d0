module

public import Level.Five.LatePricesBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The four numerical rows for the late comparison

The common lower scales are 2^31 and 2^40. The normalized columns
have an extra factor equal to the reciprocal of the length ratio.
The fourth row retains a more precise second-column bound.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePrices

open LateSchedule

variable {j k : ℕ} {b G H c : ℝ}

theorem b_pos (hb : 0.14 ≤ b) : 0 < b := lt_of_lt_of_le (by norm_num) hb

theorem one_le_x (j : ℕ) : 1 ≤ x j := x_zero.symm.trans_le (x_mono (Nat.zero_le _))

private theorem column_scale {N R : ℝ} (hb : 0.14 ≤ b)
    (hN : 0 < N) (he : N ≤ 2 ^ 65) (hs : N ≤ lateLength j) (hr : Real.sqrt N ≤ R) :
    K j / b ≤ 600 * R * ((lateLength j : ℝ) / N) := by
  let y := (lateLength j : ℝ) / N
  have hs' : (lateLength j : ℝ) = N * y := (mul_div_cancel₀ _ hN.ne').symm
  have hy : 1 ≤ y := (one_le_div hN).mpr hs
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hr' : 0 ≤ R := (Real.sqrt_nonneg _).trans hr
  have hz : Z j ≤ Real.sqrt y := by
    refine max_le (Real.one_le_sqrt.mpr hy) (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_left (length_pos j).le hN he
  have hk : K j ≤ 84 * R * y := by
    unfold K scale
    rw [hs', Real.sqrt_mul hN.le]
    calc
      _ ≤ 84 * (R * Real.sqrt y * Real.sqrt y) := by
        gcongr
        exact (Z_pos j).le
      _ = 84 * R * y := by rw [mul_assoc R, Real.mul_self_sqrt hy']; ring
  rw [div_le_iff₀ (b_pos hb)]
  change K j ≤ 600 * R * y * b
  linarith only [hk, mul_le_mul_of_nonneg_left hb (mul_nonneg hr' hy')]

private theorem table31 (hb : 0.14 ≤ b) (hc : 0 < c) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hk : c * ((lateLength j : ℝ) / 2 ^ 31) ≤ k)
    (ht : 27804600 ^ 2 * (384000 ^ 4 * 21.49 ^ 3) ≤ G ^ 4 * c ^ 9)
    (hu : 27804600 * 90 ≤ H * c ^ 2) :
    Columns j k b (G / x j) (H / x j) := by
  have hN := length_min j
  have hK := column_scale hb (by positivity) (by norm_num) hN
    (show Real.sqrt (2 ^ 31) ≤ 46341 from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hA : K j / b ≤ 27804600 * ((lateLength j : ℝ) / 2 ^ 31) := by
    linarith only [hK]
  have hl : Real.log ((2 : ℝ) ^ 31) ≤ 21.49 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have hL := late_log_bound (by positivity) hN (by norm_num) hl
  have hy : 0 < (lateLength j : ℝ) / 2 ^ 31 :=
    div_pos (length_pos j) (by positivity)
  have hx : x j ≤ (lateLength j : ℝ) / 2 ^ 31 :=
    div_le_div_of_nonneg_left (length_pos j).le (by positivity) (length_min 0)
  exact (columns_scaled (b_pos hb) hy hc hg hh hA hL hk ht hu).mono
    (div_le_div_of_nonneg_left hg (x_pos j) hx) (div_le_div_of_nonneg_left hh (x_pos j) hx)

private theorem table40 (hb : 0.14 ≤ b) (hN : (2 : ℝ) ^ 40 ≤ lateLength j)
    (hc : 0 < c) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hk : c * ((lateLength j : ℝ) / 2 ^ 40) ≤ k)
    (ht : 629145600 ^ 2 * (384000 ^ 4 * 27.73 ^ 3) ≤ G ^ 4 * c ^ 9)
    (hu : 629145600 * 90 ≤ H * c ^ 2) :
    Columns j k b (G / ((lateLength j : ℝ) / 2 ^ 40)) (H / ((lateLength j : ℝ) / 2 ^ 40)) := by
  have hK := column_scale hb (by positivity) (by norm_num) hN
    (show Real.sqrt (2 ^ 40) ≤ 1048576 from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hA : K j / b ≤ 629145600 * ((lateLength j : ℝ) / 2 ^ 40) := by
    linarith only [hK]
  have hl : Real.log ((2 : ℝ) ^ 40) ≤ 27.73 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have hL := late_log_bound (by positivity) hN (by norm_num) hl
  exact columns_scaled (b_pos hb) (div_pos (length_pos j) (by positivity)) hc hg hh hA hL hk ht hu

theorem table_A (j : ℕ) (hb : 0.14 ≤ b) :
    Columns j (kA j) b (0.000000012 / x j) (0.000000156 / x j) := by
  apply table31 (c := 126700000) hb (by norm_num) (by norm_num) (by norm_num)
  · refine le_trans ?_ (Nat.le_ceil _)
    linarith only [length_pos j]
  · norm_num
  · norm_num

theorem table_T_scaled (j : ℕ) (hb : 0.14 ≤ b) :
    Columns j (kT j) b (0.000575 / x j) (0.00228 / x j) := by
  apply table31 (c := 1048576) hb (by norm_num) (by norm_num) (by norm_num)
  · refine le_trans ?_ (lateK_bounds (length_min j)).1
    linarith
  · norm_num
  · norm_num

theorem table_T (j : ℕ) (hb : 0.14 ≤ b) :
    Columns j (kT j) b 0.000575 0.00228 :=
  (table_T_scaled j hb).unscale (one_le_x j) (by norm_num) (by norm_num)

theorem table_T_large (hb : 0.14 ≤ b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    Columns j (kT j) b 0.000000003 0.0000002 := by
  refine Columns.unscale ?_ ((one_le_div (by positivity)).mpr hs) (by norm_num) (by norm_num)
  apply table40 (c := 536870912) hb hs (by norm_num) (by norm_num) (by norm_num)
  · refine le_trans ?_ (lateK_bounds (length_min j)).1
    linarith
  · norm_num
  · norm_num

theorem table_M (hb : 0.14 ≤ b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    Columns j (kM j) b 0.0000065 0.0002012 := by
  refine Columns.unscale ?_ ((one_le_div (by positivity)).mpr hs) (by norm_num) (by norm_num)
  apply table40 (c := 16777216) hb hs (by norm_num) (by norm_num) (by norm_num)
  · refine le_trans ?_ (Nat.le_ceil _)
    linarith
  · norm_num
  · norm_num

end CollatzLocal.Five.LatePrices
end

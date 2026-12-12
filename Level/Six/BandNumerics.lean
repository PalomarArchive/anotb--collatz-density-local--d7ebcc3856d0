module

public import Level.Local.Data

/-! # Numerical estimate for the cost of one band of conductors -/

@[expose] public section
namespace CollatzPosDens.Band6

open Real

private theorem cube_log {t z : ℝ} (ht : 1 ≤ t) (hz : 1 ≤ z)
    (hu : z ≤ 57240000 * t) : log z ^ 3 ≤ 18 ^ 3 * t := by
  have ht' : 0 < t := by linarith
  have hz' : 0 < z := by linarith
  have hl : log z ≤ 18 + log t := by
    have hw : z ≤ (3 ^ 15 * 2 ^ 2) * t := hu.trans
      (mul_le_mul_of_nonneg_right (by norm_num) ht'.le)
    apply (log_le_log hz' hw).trans
    rw [log_mul (by positivity) ht'.ne', log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    push_cast
    linarith only [log_three_lt_d9, log_two_lt_d9]
  rcases le_or_gt (log z) 18 with h|h
  · exact (pow_le_pow_left₀ (log_nonneg hz) h 3).trans
      (le_mul_of_one_le_right (by norm_num) ht)
  have hd : 0 < log z / 18 := by linarith
  have hr : (log z / 18) ^ 3 ≤ t := by
    apply (log_le_log_iff (by positivity) ht').mp
    rw [log_pow]
    push_cast
    linarith only [hl, h, log_le_sub_one_of_pos hd]
  rw [div_pow, div_le_iff₀ (by norm_num)] at hr
  exact hr.trans_eq (mul_comm _ _)

private theorem sublinear {z t : ℝ} (ht : 1 ≤ t) (hz : 1 ≤ z)
    (hu : z ≤ 57240000 * t) :
    sqrt (z * log z) * log z ≤ 580000 * t := by
  have ht' : 0 < t := by linarith
  have hz' : 0 < z := by linarith
  have hl := log_nonneg hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  calc
    _ = z * log z ^ 3 := by ring
    _ ≤ (57240000 * t) * (18 ^ 3 * t) :=
      mul_le_mul hu (cube_log ht hz hu) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg t]

theorem numeric {a b : ℕ} (ha : 54000000 ≤ a) (hab : a ≤ b) (hr : 100 * b ≤ 106 * a) :
    (3 * sqrt ((b : ℝ) * log b)) * (((2048 : ℝ) ^ 5 /
      (8500000 * ((a : ℝ) / 54000000)) ^ 5) * (42 * log b)) ≤
        (0.000008 / ((a : ℝ) / 54000000) ^ 2) ^ 2 := by
  let t := (a : ℝ) / 54000000
  have ht : 1 ≤ t := by
    unfold t
    rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast ha
  have ht' : 0 < t := by linarith
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hu : (b : ℝ) ≤ 57240000 * t := by
    have h : 100 * (b : ℝ) ≤ 106 * (a : ℝ) := by exact_mod_cast hr
    unfold t
    linarith
  have key := sublinear ht hb hu
  calc
    _ = (126 * 2048 ^ 5 * (sqrt ((b : ℝ) * log b) * log b)) / (8500000 * t) ^ 5 := by
      unfold t
      ring
    _ ≤ (126 * 2048 ^ 5 * (580000 * t)) / (8500000 * t) ^ 5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left key (by positivity)) (by positivity)
    _ ≤ (0.000008 / t ^ 2) ^ 2 := by
      field_simp
      norm_num

end CollatzPosDens.Band6

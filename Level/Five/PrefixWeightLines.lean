module

public import Level.Five.PrefixWeightDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Supporting lines for the logarithm of the comparison weight

At each breakpoint we take the slope from the branch on the right.
The two initial lines dominate the entire curve on the logarithmic
scale. Every tangent to the last branch does so as well.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Swap Real

theorem log_first {x : ℝ} (hx : x ≤ 205) :
    log (curve x) = log mid + (x - 205) * log t := by
  rw [curve_first hx, mid, log_mul (by norm_num) (rpow_pos_of_pos t_pos _).ne',
    log_rpow t_pos, log_mul (by norm_num) (pow_pos t_pos _).ne', log_pow, Nat.cast_ofNat]
  ring

theorem log_middle {x : ℝ} (h₁ : 205 ≤ x) (h₂ : x ≤ 1158) :
    log (curve x) = log mid + (x - 205) * log b := by
  rw [curve_middle h₁ h₂, log_mul mid_pos.ne' (rpow_pos_of_pos b_pos _).ne', log_rpow b_pos]

theorem log_last {x : ℝ} (hx : 1158 ≤ x) :
    log (curve x) = log top + 5 / 2 * (log x - log 1158) := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hq : 0 < x / 1158 := by positivity
  rw [curve_last hx, log_mul top_pos.ne' (rpow_pos_of_pos hq _).ne', log_rpow hq,
    log_div hp.ne' (by norm_num)]

theorem log_c_le_b : log c ≤ log b := log_le_log c_pos c_lt_b.le

theorem log_b_le_t : log b ≤ log t := log_le_log b_pos b_lt_t.le

theorem last_le_c {z : ℝ} (hz : 1158 ≤ z) : 5 / 2 / z ≤ log c := by
  calc
    _ ≤ 5 / 2 / (1158 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz
    _ ≤ 1 - c⁻¹ := by norm_num [c]
    _ ≤ _ := one_sub_inv_le_log_of_pos c_pos

private theorem last_line {z x : ℝ} (hz : 1158 ≤ z) (hx : 1158 ≤ x) :
    log (curve x) ≤ log (curve z) + (x - z) * (5 / 2 / z) := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hq : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne', show x / z - 1 = (x - z) / z by field_simp] at h
  rw [log_last hx, log_last hz]
  linear_combination (5 / 2) * h

theorem middle_upper (x : ℝ) : log (curve x) ≤ log mid + (x - 205) * log b := by
  rcases le_total x 205 with h | h
  · rw [log_first h]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left log_b_le_t (sub_nonpos.mpr h))
  rcases le_total x 1158 with hx | hx
  · exact (log_middle h hx).le
  refine (last_line le_rfl hx).trans ?_
  rw [log_middle (by norm_num) le_rfl]
  have ht := mul_le_mul_of_nonneg_left
    ((last_le_c le_rfl).trans log_c_le_b) (sub_nonneg.mpr hx)
  linarith only [ht]

theorem first_upper (x : ℝ) : log (curve x) ≤ log mid + (x - 205) * log t := by
  rcases le_total x 205 with h | h
  · exact (log_first h).le
  exact (middle_upper x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left log_b_le_t (sub_nonneg.mpr h)))

theorem late_upper {z : ℝ} (hz : 1158 ≤ z) (x : ℝ) :
    log (curve x) ≤ log (curve z) + (x - z) * (5 / 2 / z) := by
  rcases le_total 1158 x with hx | hx
  · exact last_line hz hx
  have ht := mul_le_mul_of_nonpos_left
    ((last_le_c hz).trans log_c_le_b) (sub_nonpos.mpr hx)
  have h := last_line hz (le_refl 1158)
  rw [log_middle (by norm_num) le_rfl] at h
  linarith only [middle_upper x, h, ht]

noncomputable def rate (z : ℝ) : ℝ :=
  if z < 205 then log t else if z < 1158 then log b else 5 / 2 / z

theorem support (z x : ℝ) :
    log (curve x) ≤ log (curve z) + (x - z) * rate z := by
  rw [rate]
  split_ifs with h h'
  · rw [log_first h.le]
    linarith only [first_upper x]
  · rw [log_middle (le_of_not_gt h) h'.le]
    linarith only [middle_upper x]
  · exact late_upper (le_of_not_gt h') x

theorem rate_pos (z : ℝ) : 0 < rate z := by
  rw [rate]
  split_ifs with h h'
  · exact log_pos t_gt_one
  · exact log_pos b_gt_one
  · have hz : 0 < z := lt_of_lt_of_le (by norm_num) (le_of_not_gt h')
    positivity

theorem rate_antitone : Antitone rate := by
  intro x y h
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h')
  linarith only [support x y, support y x]

end CollatzLocal.Five.Weight
end

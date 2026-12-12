module

public import Level.Five.PrefixWeightTop
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential majorant for the omitted counts

At the threshold `0.545 u`, the tilted price has logarithmic slope below
`-0.0037`. Starting at `u = 6000`, this decay absorbs even cubic growth
of the comparison weight.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

open Finset Weight

theorem tilt_slope :
    1.0035 * Real.log (11 / 10) + 0.545 * Real.log (5 / 6) < -0.0037 := by
  have h₁ : Real.log (11 / 10) ≤ 0.09532 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have he := (abs_le.mp (Real.exp_bound (x := 0.09532) (n := 4)
      (by norm_num) (by decide))).1
    norm_num [sum_range_succ, Nat.factorial] at he
    linarith only [he]
  have h₂ : Real.log (5 / 6) ≤ -0.18231 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have he := (abs_le.mp (Real.exp_bound (x := -0.18231) (n := 5)
      (by norm_num) (by decide))).1
    norm_num [sum_range_succ, Nat.factorial] at he
    linarith only [he]
  linarith only [h₁, h₂]

theorem tilt_le {u : ℝ} (hu : 0 ≤ u) :
    (11 / 10 : ℝ) ^ (1.0035 * u) * (5 / 6 : ℝ) ^ (0.545 * u) ≤
      Real.exp (-(0.0037 * u)) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right tilt_slope.le hu]

private theorem curve_tail {u : ℝ} (hu : 6000 ≤ u) :
    curve (4 + 0.545 * u) ≤ 2133000 * (u / 6000) ^ 3 := by
  have hq : 1 ≤ u / 6000 := by linarith only [hu]
  have hx : 1158 ≤ 4 + 0.545 * u := by linarith only [hu]
  have hu' : 0 < u := by linarith only [hu]
  have hbase : (4 + 0.545 * u) / 1158 ≤ 3274 / 1158 * (u / 6000) := by
    linarith only [hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [curve_sq_last hx]
  refine (mul_le_mul (pow_le_pow_left₀ top_pos.le top_le 2)
    (pow_le_pow_left₀ (by positivity) hbase 5) (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, ← pow_mul]
  linarith only [pow_le_pow_right₀ hq (by decide : 5 ≤ 3 * 2),
    show 0 ≤ (u / 6000) ^ 5 by positivity]

private theorem exp_endpoint : 4290000000 ≤ Real.exp 22.2 := by
  calc
    (4290000000 : ℝ) ≤ 2.718 ^ 22 * 1.2 := by norm_num
    _ ≤ Real.exp 1 ^ 22 * Real.exp 0.2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _)
        (by linarith only [Real.add_one_le_exp 0.2]) (by norm_num) (by positivity)
    _ = Real.exp 22.2 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num

private theorem exp_tail {u : ℝ} (hu : 6000 ≤ u) :
    4290000000 * (u / 6000) ^ 3 ≤ Real.exp (0.0037 * u) := by
  have hu' : 0 < u := by linarith only [hu]
  have hq : u / 6000 ≤ Real.exp (u / 6000 - 1) := by
    linarith only [Real.add_one_le_exp (u / 6000 - 1)]
  refine (mul_le_mul exp_endpoint (pow_le_pow_left₀ (by positivity) hq 3)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hu]

/-- The omitted price after the `6 / 5` tilt and the bound on binary length. -/
theorem tail_price {u : ℝ} (hu : 6000 ≤ u) :
    curve (4 + 0.545 * u) * ((11 / 10 : ℝ) ^ (1.0035 * u) *
      (5 / 6 : ℝ) ^ (0.545 * u)) < 0.0005 := by
  have hu' : 0 < u := by linarith only [hu]
  refine lt_of_le_of_lt (mul_le_mul (curve_tail hu) (tilt_le hu'.le)
    (by positivity) (by positivity)) ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [exp_tail hu, show 0 < (u / 6000) ^ 3 by positivity]

end CollatzLocal.Five.LongSkip
end

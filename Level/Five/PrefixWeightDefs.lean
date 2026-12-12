module

public import Level.Five.SwapPriceDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weight for the marked Fourier comparison

The two exponential pieces meet at depth 205. The last piece begins
at 1158 and grows as the five-halves power. The continuous extension
allows nonintegral lower bounds on the available depth.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Swap

noncomputable def b : ℝ := 158 / 157
noncomputable def c : ℝ := 463 / 462

noncomputable def mid : ℝ := 13 / 5 * t ^ (201 : ℕ)
noncomputable def top : ℝ := mid * b ^ (953 : ℕ)

noncomputable def curve (x : ℝ) : ℝ :=
  if x ≤ 205 then 13 / 5 * t ^ (x - 4)
  else if x ≤ 1158 then mid * b ^ (x - 205)
  else top * (x / 1158) ^ (5 / 2 : ℝ)

noncomputable def P (s : ℕ) : ℝ := curve s

noncomputable def a (y : ℝ) : ℝ := (b / t) ^ max (y - 205) 0

noncomputable def aT (y : ℝ) : ℝ := curve y / (13 / 5 * t ^ (y - 4))
noncomputable def aB (y : ℝ) : ℝ := curve y / (P 205 * b ^ (y - 205))

noncomputable def envelope (y : ℝ) (i : ℕ) : ℝ :=
  max (aT y * t ^ i) (max (aB y * b ^ i) (c ^ i))

theorem t_gt_one : 1 < t := by norm_num [t]
theorem b_gt_one : 1 < b := by norm_num [b]
theorem c_gt_one : 1 < c := by norm_num [c]
theorem b_lt_t : b < t := by norm_num [b, t]
theorem c_lt_b : c < b := by norm_num [c, b]

theorem t_pos : 0 < t := zero_lt_one.trans t_gt_one
theorem b_pos : 0 < b := zero_lt_one.trans b_gt_one
theorem c_pos : 0 < c := zero_lt_one.trans c_gt_one

theorem mid_pos : 0 < mid := mul_pos (by norm_num) (pow_pos t_pos _)
theorem top_pos : 0 < top := mul_pos mid_pos (pow_pos b_pos _)

theorem curve_pos (x : ℝ) : 0 < curve x := by
  unfold curve
  split_ifs with h₁ h₂
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos t_pos _)
  · exact mul_pos mid_pos (Real.rpow_pos_of_pos b_pos _)
  · have hx : 0 < x := lt_trans (by norm_num) (lt_of_not_ge h₂)
    exact mul_pos top_pos (Real.rpow_pos_of_pos (by positivity) _)

theorem P_pos (s : ℕ) : 0 < P s := curve_pos _

theorem curve_first {x : ℝ} (hx : x ≤ 205) :
    curve x = 13 / 5 * t ^ (x - 4) := ite_eq_left hx

theorem curve_205 : curve 205 = mid := by
  rw [curve_first le_rfl, mid, show (205 : ℝ) - 4 = ((201 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

theorem curve_middle {x : ℝ} (h₁ : 205 ≤ x) (h₂ : x ≤ 1158) :
    curve x = mid * b ^ (x - 205) := by
  rcases h₁.eq_or_lt with rfl | h
  · rw [curve_205, sub_self, Real.rpow_zero, mul_one]
  · rw [curve, ite_eq_right h.not_ge, ite_eq_left h₂]

theorem curve_1158 : curve 1158 = top := by
  rw [curve_middle (by norm_num) le_rfl, top,
    show (1158 : ℝ) - 205 = ((953 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem curve_last {x : ℝ} (hx : 1158 ≤ x) :
    curve x = top * (x / 1158) ^ (5 / 2 : ℝ) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [curve_1158, div_self (by norm_num : (1158 : ℝ) ≠ 0), Real.one_rpow, mul_one]
  · rw [curve, ite_eq_right (not_le_of_gt (lt_trans (by norm_num) h)), ite_eq_right h.not_ge]

theorem P_four : P 4 = 13 / 5 := by
  rw [P, Nat.cast_ofNat, curve_first (by norm_num), sub_self, Real.rpow_zero, mul_one]

theorem P_205 : P 205 = mid := by rw [P, Nat.cast_ofNat, curve_205]
theorem P_1158 : P 1158 = top := by rw [P, Nat.cast_ofNat, curve_1158]

end CollatzLocal.Five.Weight
end

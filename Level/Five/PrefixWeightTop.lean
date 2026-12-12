module

public import Level.Five.PrefixWeightDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The last breakpoint and the Fourier target

The rational weight at 1158 is bounded by integer cross products. Its
lower bound suffices to compare the squares of both target functions,
so the factor with exponent five halves need not be rounded.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Swap

private def num : ℕ := 13 * 41 ^ 201 * 158 ^ 953
private def den : ℕ := 5 * 40 ^ 201 * 157 ^ 953

private theorem top_eq : top = (num : ℝ) / den := by
  rw [top, mid, t, b, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, num, den]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem den_pos : (0 : ℝ) < den := Nat.cast_pos.mpr (by decide +kernel)

theorem top_le : top ≤ 158000 := by
  rw [top_eq, div_le_iff₀ den_pos]
  exact_mod_cast (show num ≤ 158000 * den by decide +kernel)

theorem top_ge : 157872 ≤ top := by
  rw [top_eq, le_div_iff₀ den_pos]
  exact_mod_cast (show 157872 * den ≤ num by decide +kernel)

theorem curve_sq_last {x : ℝ} (hx : 1158 ≤ x) :
    curve x ^ 2 = top ^ 2 * (x / 1158) ^ (5 : ℕ) := by
  have hpos : 0 ≤ x / 1158 := div_nonneg ((by norm_num : (0 : ℝ) ≤ 1158).trans hx) (by norm_num)
  rw [curve_last hx, mul_pow, ← Real.rpow_mul_natCast hpos,
    show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem P_sq_last {s : ℕ} (hs : 1158 ≤ s) :
    P s ^ 2 = top ^ 2 * ((s : ℝ) / 1158) ^ (5 : ℕ) :=
  curve_sq_last (by exact_mod_cast hs)

theorem P_sqrt_last {s : ℕ} (hs : 1158 ≤ s) :
    P s = top * Real.sqrt (((s : ℝ) / 1158) ^ (5 : ℕ)) := by
  have hp := top_pos
  apply (sq_eq_sq₀ (P_pos s).le (by positivity)).mp
  rw [P_sq_last hs, mul_pow, Real.sq_sqrt (by positivity)]

private theorem endpoint :
    (1158 : ℝ) ^ 5 ≤ (0.00001 : ℝ) ^ 2 * 1000 ^ 5 * top ^ 2 := by
  refine le_trans (b := (0.00001 : ℝ) ^ 2 * 1000 ^ 5 * 157872 ^ 2) (by norm_num) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) top_ge 2) (by positivity)

/-- The square of the conductor estimate for any nonnegative Fourier magnitude. -/
theorem target_sq {s : ℕ} (hs : 1158 ≤ s) {F : ℝ} (hF : 0 ≤ F) (h : P s * F ≤ 1) :
    F ^ 2 ≤ (0.00001 : ℝ) ^ 2 * (1000 / (s : ℝ)) ^ (5 : ℕ) := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have he : F ≤ 1 / P s := (le_div_iff₀ (P_pos s)).mpr (by rwa [mul_comm])
  refine (pow_le_pow_left₀ hF he 2).trans ?_
  rw [div_pow, one_pow, div_le_iff₀ (pow_pos (P_pos s) _), P_sq_last hs]
  calc
    _ ≤ (0.00001 : ℝ) ^ 2 * 1000 ^ 5 * top ^ 2 / 1158 ^ 5 :=
      (one_le_div (by positivity : (0 : ℝ) < 1158 ^ 5)).mpr endpoint
    _ = _ := by field_simp

end CollatzLocal.Five.Weight
end

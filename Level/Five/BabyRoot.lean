module

public import CollatzPosDens.Characters.FxCharacter
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A rational approximation to the first character at level four

Replace the angle by a rational within two units of the eighth decimal
place, then use the degree-five Taylor polynomial of the exponential.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

open CollatzPosDens Finset

private noncomputable def angle : ℝ := 7757019 / 100000000

private noncomputable def poly : ℂ :=
  ∑ m ∈ range 6, (Complex.I * angle) ^ m / m.factorial

private theorem angle_error :
    ‖fxChar 4 1 - Complex.exp (Complex.I * angle)‖ ≤ (2 : ℝ) / 100000000 := by
  have h : fxChar 4 1 = Complex.exp (Complex.I * angle) *
      Complex.exp (Complex.I * ((2 * Real.pi / 81 - angle : ℝ) : ℂ)) := by
    have h₁ := fxChar_natCast 4 1
    simp only [Nat.cast_one, mul_one] at h₁
    rw [h₁, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_le, angle]
  constructor
  · linarith only [Real.pi_gt_d6]
  · linarith only [Real.pi_lt_d6]

private theorem tail_error :
    ‖Complex.exp (Complex.I * angle) - poly‖ ≤ (1 : ℝ) / 100000000 := by
  have hn : ‖Complex.I * (angle : ℂ)‖ = angle := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold angle; positivity)]
  refine (Complex.exp_bound (n := 6) (x := Complex.I * angle)
    (by rw [hn]; norm_num [angle]) (by decide)).trans ?_
  rw [hn]
  norm_num [angle, Nat.factorial]

private theorem poly_error :
    ‖poly - ((99699294 : ℂ) + 7749242 * Complex.I) / 100000000‖ ≤
      (1 : ℝ) / 100000000 := by
  have hi : Complex.I ^ 5 = Complex.I := by
    rw [show 5 = 4 + 1 by rfl, pow_succ, Complex.I_pow_four, one_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [poly, sum_range_succ, sum_range_zero, mul_pow, ← Complex.ofReal_pow]
  norm_num [angle, Nat.factorial, Complex.mul_re, Complex.mul_im, Complex.I_sq,
    Complex.I_pow_three, Complex.I_pow_four, hi]

/-- The positive character of order 81 at one, with an absolute error bound. -/
theorem root_close :
    ‖CollatzPosDens.fxChar 4 1 - ((99699294 : ℂ) + 7749242 * Complex.I) / 100000000‖ ≤
      (5 : ℝ) / 100000000 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (Complex.I * angle)) _).trans ?_
  refine (add_le_add angle_error ((norm_sub_le_norm_sub_add_norm_sub _ poly _).trans
    (add_le_add tail_error poly_error))).trans ?_
  norm_num

end CollatzLocal.Five.Baby
end

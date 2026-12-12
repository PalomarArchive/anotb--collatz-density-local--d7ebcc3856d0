module

public import Level.Five.PrefixWeightPeak
public import Level.Five.PrefixWeightTop
public import Level.Five.Baby
import Mathlib.Analysis.Convex.Continuous

/-!
# Comparison for every bounded mark of the total

The verified initial coefficients and short-skip estimates exclude a
failure up to depth 104. Any later failure occurs at a peak with at
least 165 skipped bits. At depths from 1158 onwards the comparison
implies the requested five-halves Fourier estimate.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open CollatzPosDens Marked

variable {s : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ}

theorem curve_continuous : Continuous curve := by
  have hc : Continuous (fun x => Real.log (curve x)) :=
    continuousOn_univ.mp (log_concave.continuousOn isOpen_univ)
  have he : (fun x => Real.exp (Real.log (curve x))) = curve :=
    funext fun x => Real.exp_log (curve_pos x)
  rw [← he]
  exact Real.continuous_exp.comp hc

theorem inverse_1158 : 1 / P 1158 < 0.000006335 := by
  rw [P_1158, div_lt_iff₀ top_pos]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 0.000006335 * 157872)
    (mul_le_mul_of_nonneg_left top_ge (by norm_num))

theorem early (hs : 4 ≤ s) (ht : s ≤ 14) (hx : IsUnit x) (hf : Bounded f) :
    P s * ‖dft s x f‖ ≤ 1 := comparison.early bound_four hs ht hx hf

theorem through_104 (hs : 4 ≤ s) (ht : s ≤ 104) (hx : IsUnit x) (hf : Bounded f) :
    P s * ‖dft s x f‖ ≤ 1 :=
  comparison.through_104 bound_two bound_three bound_four hs ht hx hf

theorem long_of_failure (hs : 4 ≤ s) (hx : IsUnit x) (hf : Bounded f)
    (hbad : 1 < P s * ‖dft s x f‖) :
    ∃ d, d ≤ s ∧ ∃ y : ResidueGroup d, ∃ g : ℕ → ℂ, Peak P d y g ∧
      ∃ u : ℕ, 165 ≤ u ∧ 200 * (u + 1) < 317 * d ∧ ∃ a : ℤ, Odd a ∧
        2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ d ∧ IsUnit (a : ResidueGroup d) ∧
        y = 2 ^ u * (a : ResidueGroup d) :=
  comparison.long_of_failure bound_two bound_three bound_four hs hx hf hbad

theorem target (hs : 1158 ≤ s) {F : ℝ} (hF : 0 ≤ F) (h : P s * F ≤ 1) :
    F ≤ 0.00001 * (1000 / (s : ℝ)) ^ (5 / 2 : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1000 / (s : ℝ)),
    show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact target_sq hs hF h

theorem bound_of_comparison (hs : 1158 ≤ s)
    (h : ∀ y : ResidueGroup s, IsUnit y → ∀ g : ℕ → ℂ, Bounded g → P s * ‖dft s y g‖ ≤ 1) :
    Bound s (0.00001 * (1000 / (s : ℝ)) ^ (5 / 2 : ℝ)) :=
  fun y hy g hg => target hs (norm_nonneg _) (h y hy g hg)

end CollatzLocal.Five.Weight
end

module

public import Level.Five.KrawMoment
public import Level.Five.SwapErrorPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Replacing the phase at a fixed cut

The real rotation is evaluated at the offset of the whole word or at
the offset of its prefix. The difference is at most two and at most
the absolute angle of the suffix rotation. Their geometric mean admits
a product bound in the prefix and suffix.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzPosDens.Level.FixedTime
open Swap (rotation norm_rotation)
open scoped Real

theorem angle_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) : |2 * π * θ| ≤ 22 / 7 := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 2 * π)).trans ?_
  linarith only [Real.pi_lt_d4]

theorem rotation_append (a : ℝ) (u v : BWord) :
    rotation a (u ++ v) = rotation a u * rotation (a * (bwt u : ℝ)) v := by
  rw [rotation, rotation, rotation, boff_append, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem rotation_diff {a : ℝ} (ha : |a| ≤ 22 / 7) (u v : BWord) :
    ‖rotation a (u ++ v) - rotation a u‖ ≤ 22 / 7 * (bwt u : ℝ) * (boff v : ℝ) := by
  have hu : 0 ≤ (bwt u : ℝ) := Rat.cast_nonneg.mpr (bwt_pos u).le
  have hv : 0 ≤ (boff v : ℝ) := Rat.cast_nonneg.mpr (boff_nonneg v)
  rw [rotation_append, ← mul_sub_one, norm_mul, norm_rotation, one_mul, rotation]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hu) hv

theorem rotation_diff_root {a : ℝ} (ha : |a| ≤ 22 / 7) (u v : BWord) :
    ‖rotation a (u ++ v) - rotation a u‖ ≤ slopeRoot u * offsetRoot v := by
  have ht : ‖rotation a (u ++ v) - rotation a u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_rotation, norm_rotation]
    norm_num
  have hu : 0 ≤ (bwt u : ℝ) := Rat.cast_nonneg.mpr (bwt_pos u).le
  rw [slopeRoot, offsetRoot, ← Real.sqrt_mul hu]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact (mul_le_mul ht (rotation_diff ha u v) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Error with the positive exponential majorant, before restricting counts. -/
noncomputable def phaseCharge (k M : ℕ) (a z : ℝ) : ℝ :=
  ((2 : ℝ) ^ (k + M))⁻¹ * ∑ v ∈ allWords (k + M),
    ‖rotation a v - rotation a (v.take k)‖ * z ^ ones v

/-- Equation (10) on the full fair binary space. -/
theorem phaseCharge_le (k M : ℕ) {a z : ℝ} (ha : |a| ≤ 22 / 7)
    (hz : 0 ≤ z) (ht : z ≤ 41 / 40) :
    phaseCharge k M a z ≤ 30 * 0.9692 ^ k * Z z ^ (k + M) := by
  calc
    _ ≤ ((2 : ℝ) ^ (k + M))⁻¹ *
        ((∑ u ∈ allWords k, z ^ ones u * slopeRoot u) *
          ∑ v ∈ allWords M, z ^ ones v * offsetRoot v) := by
      rw [phaseCharge, sum_words_append, sum_mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => sum_le_sum fun v _ => ?_)
        (by positivity)
      rw [List.take_left' (mem_allWords.mp hu), ones_append]
      refine (mul_le_mul_of_nonneg_right (rotation_diff_root ha u v)
        (pow_nonneg hz _)).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ ((2 : ℝ) ^ (k + M))⁻¹ * ((0.9692 * (1 + z)) ^ k * (30 * (1 + z) ^ M)) := by
      have h : 0 ≤ ∑ v ∈ allWords M, z ^ ones v * offsetRoot v :=
        sum_nonneg fun v _ => mul_nonneg (pow_nonneg hz _) (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (slopeRoot_sum_le k hz ht) (offsetRoot_sum_le M hz ht) h (by positivity))
        (by positivity)
    _ = _ := by
      rw [Z, div_pow, mul_pow, pow_add (1 + z)]
      ring

/-- The mark is evaluated at the suffix count. It may vanish off any retained set. -/
noncomputable def suffixError (M : ℕ) (a : ℝ) (w : BWord) (f : ℕ → ℂ) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ * ∑ v ∈ allWords M, ‖rotation a (w ++ v) - rotation a w‖ * ‖f (ones v)‖

/-- Equation (11), including a common coefficient c. -/
theorem suffixError_le {M : ℕ} {a c z : ℝ} (ha : |a| ≤ 22 / 7) (hz : 0 ≤ z)
    (w : BWord) {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → ‖f l‖ ≤ c * z ^ (ones w + l)) :
    suffixError M a w f ≤ c * z ^ ones w * (B M z * 3 ^ ones w / 2 ^ w.length) := by
  have hw : 0 ≤ (bwt w : ℝ) := Rat.cast_nonneg.mpr (bwt_pos w).le
  calc
    _ ≤ ((2 : ℝ) ^ M)⁻¹ * ((22 / 7 * (bwt w : ℝ) * (c * z ^ ones w)) *
          ∑ v ∈ allWords M, z ^ ones v * (boff v : ℝ)) := by
      rw [suffixError]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hv' : 0 ≤ (boff v : ℝ) := Rat.cast_nonneg.mpr (boff_nonneg v)
      refine (mul_le_mul (rotation_diff ha w v) (hf _ (mem_range_succ_iff.mp (ones_mem hv)))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_add]
      ring
    _ = _ := by
      rw [← B_eq M hz, bwt]
      push_cast
      ring

end CollatzLocal.Five.Kraw
end

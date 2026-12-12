module

public import Level.Five.LongSkipRetain
public import Level.Five.LongSkipDecay
public import Level.Five.PrefixWeightTail
public import Level.Five.PrefixCrestMean
import Level.Five.KrawMoment

/-!
# Total price of the long binary cut

Charge each omitted count at depth four plus its count. The `6/5`
tilt bounds all these charges by a single binomial moment on the
whole word.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

open Weight (P P_pos curve curve_pos)
open Marked (avg avg_mono avg_mul avg_words)

noncomputable def off (u j : ℕ) : ℝ :=
  if 0.545 * (u : ℝ) < j then P (4 + j) else 0

theorem off_nonneg (u j : ℕ) : 0 ≤ off u j := by
  rw [off]
  split
  · exact (P_pos _).le
  · exact le_rfl

private theorem off_le (u j : ℕ) :
    off u j ≤ curve (4 + 0.545 * u) * (5 / 6 : ℝ) ^ (0.545 * (u : ℝ)) * (6 / 5 : ℝ) ^ j := by
  rw [off]
  split
  · next h => exact Weight.omitted_tilt h.le
  · exact mul_nonneg (mul_nonneg (curve_pos _).le (by positivity)) (by positivity)

private theorem moment (n : ℕ) :
    avg n (fun j => (6 / 5 : ℝ) ^ j) = (11 / 10 : ℝ) ^ n := by
  rw [avg_words, Kraw.weight_sum, ← div_pow]
  norm_num

theorem length_le {u : ℕ} (hu : 6000 ≤ u) :
    ((k u + M u : ℕ) : ℝ) ≤ 1.0035 * u := by
  have hh : 2000 * (h u : ℝ) ≤ 7 * u := by exact_mod_cast h_small hu
  rw [length, Nat.cast_add]
  linarith only [hh]

/-- Fair binomial average of all omitted prices. -/
theorem omitted {u : ℕ} (hu : 6000 ≤ u) :
    avg (k u + M u) (off u) < 0.0005 := by
  have hm : (11 / 10 : ℝ) ^ (k u + M u) ≤ (11 / 10 : ℝ) ^ (1.0035 * (u : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (length_le hu)
  refine lt_of_le_of_lt (avg_mono (fun j _ => off_le u j)) ?_
  rw [avg_mul, moment, mul_assoc, mul_comm ((5 / 6 : ℝ) ^ (0.545 * (u : ℝ)))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (by positivity)) (curve_pos _).le)
    (tail_price (by exact_mod_cast hu))

/-- The complete normalized price for a skip above the last finite interval. -/
theorem price {u : ℕ} (hu : 6000 ≤ u) :
    c u * (CrestCount.L (M u) (r u + 1) + 30 * 0.9692 ^ k u) +
      avg (k u + M u) (off u) < 1 := by
  linarith only [retained hu, omitted hu]

end CollatzLocal.Five.LongSkip
end

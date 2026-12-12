module

public import Level.Five.ClockLate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Excess of a terminal visit

The statistical restriction is used only from 2^40 up to 2^65.
At larger scales the prefix contributes at most 108 and the visit
at most 7 in units of S / sqrt(2^65) to twice the total excess.
-/

@[expose] public section
namespace CollatzLocal.Five

/-- Parent counts with the statistical restriction in the middle range. -/
structure LateCounts (S : ℝ) (d : ℕ) : Prop where
  window : |(d : ℝ) - S / 2| ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65))
  restricted : 2 ^ 40 ≤ S → S < 2 ^ 65 →
    ∃ I : ℝ, I ≤ 1.120001 * 2 ^ 40 ∧
      (d : ℝ) - S / 2 ≤ 54 * Real.sqrt I + 6 * Real.sqrt S

theorem LateCounts.of_bound {S I : ℝ} {d : ℕ}
    (hw : |(d : ℝ) - S / 2| ≤ 54 * Real.sqrt S * max 1 (Real.sqrt (S / 2 ^ 65)))
    (hI : I ≤ 1.120001 * 2 ^ 40)
    (hr : 2 ^ 40 ≤ S → S < 2 ^ 65 → (d : ℝ) - S / 2 ≤ 54 * Real.sqrt I + 6 * Real.sqrt S) :
    LateCounts S d := ⟨hw, fun hl hu => ⟨I, hI, hr hl hu⟩⟩

private theorem log_two_pow_65 : Real.log ((2 : ℝ) ^ 65) ≤ 46 := by
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

theorem lateWidth_short {S : ℝ} (hs : 0 < S) (hu : S < 2 ^ 65) :
    lateWidth S ≤ 6.8 * Real.sqrt S := by
  have hlog := (Real.log_le_log hs hu.le).trans log_two_pow_65
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hs.le]
  linarith only [mul_le_mul_of_nonneg_left hlog hs.le, hs]

theorem late_log_div_large {S : ℝ} (hs : 2 ^ 65 ≤ S) :
    Real.log S / S ≤ 46 / 2 ^ 65 := by
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) hs
  rw [div_le_iff₀ hs0]
  linarith only [late_log_bound (by positivity) hs (by norm_num) log_two_pow_65]

theorem lateWidth_large {S : ℝ} (hs : 2 ^ 65 ≤ S) :
    lateWidth S ≤ 6.8 * (S / Real.sqrt (2 ^ 65)) := by
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hlog := (div_le_iff₀ hs0).mp (late_log_div_large hs)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hlog hs0.le, sq_nonneg S]

theorem LateCounts.short {S : ℝ} {d : ℕ} (h : LateCounts S d) (hu : S < 2 ^ 65) :
    (d : ℝ) - S / 2 ≤ 54 * 1110000 + 6 * Real.sqrt S := by
  rcases lt_or_ge S (2 ^ 40) with hs | hs
  · have hz := Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hu.le)
    have hw := (abs_le.mp h.window).2
    rw [max_eq_left hz, mul_one] at hw
    have hr : Real.sqrt S ≤ 1110000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hs.le.trans (by norm_num)⟩
    linarith only [hw, hr, Real.sqrt_nonneg S]
  · obtain ⟨I, hI, hi⟩ := h.restricted hs hu
    have hr : Real.sqrt I ≤ 1110000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hI.trans (by norm_num)⟩
    linarith only [hi, hr]

theorem LateCounts.large {S : ℝ} {d : ℕ} (h : LateCounts S d) (hs : 2 ^ 65 ≤ S) :
    (d : ℝ) - S / 2 ≤ 54 * (S / Real.sqrt (2 ^ 65)) := by
  have hs0 : 0 ≤ S := le_trans (by positivity) hs
  have hz := Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr hs)
  have hw := (abs_le.mp h.window).2
  rwa [max_eq_right hz, mul_assoc, Real.sqrt_div hs0, ← mul_div_assoc (Real.sqrt S),
    Real.mul_self_sqrt hs0] at hw

/-- The excess bounds hold for every D up through the horizon. -/
theorem LateTarget.ranges {S ℓ : ℝ} {d D : ℕ} (h : LateTarget S ℓ)
    (hp : LateCounts S d) (hd : D ≤ lateH S ℓ) :
    UniformRanges S (((d : ℝ) - S / 2) + ((D : ℝ) - (lateB ℓ D : ℝ) / 2)) := by
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) h.start
  have hc := h.suffix_excess hd
  refine ⟨h.start, ?_, ?_⟩
  · intro hu
    linarith only [hp.short hu, hc, lateWidth_short hs0 hu, clockGamma_bounds.2]
  · intro hs
    have hr : (3 : ℝ) ≤ Real.sqrt (2 ^ 65) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      norm_num
    have hx : 3 ≤ S / Real.sqrt (2 ^ 65) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans
        ((Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 65)).trans_le hs)
    rw [mul_div_assoc]
    linarith only [hp.large hs, hc, lateWidth_large hs, clockGamma_bounds.2, hx]

end CollatzLocal.Five
end

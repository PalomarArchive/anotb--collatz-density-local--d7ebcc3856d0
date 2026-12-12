module

public import Level.Five.LongSkipScalar
public import Level.Five.PrefixWeightSlope
public import Level.Five.PrefixWeightTop

/-!
# Continuation price for retained counts

Above 515 the weight divided by the five-halves power is increasing
up to the last breakpoint and constant afterwards. Both arguments in
the continuation ratio scale linearly with the skip, so the ratio is
largest at the left endpoint.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

open Real (log)
open Weight (curve curve_pos curve_mono log_middle log_last)

private theorem middle_growth {x y : ℝ} (hx : 515 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1158) :
    log (curve x) - 5 / 2 * log x ≤ log (curve y) - 5 / 2 * log y := by
  have hx' : 0 < x := by linarith only [hx]
  have hy' := hx'.trans_le hxy
  have ha := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne', show y / x - 1 = (y - x) / x by field_simp] at ha
  have hb : 5 / 2 / x ≤ log Weight.b := by
    calc
      _ ≤ 5 / 2 / (515 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
      _ ≤ 1 - Weight.b⁻¹ := by norm_num [Weight.b]
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos Weight.b_pos
  have hc := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)
  rw [← mul_div_assoc, mul_comm (y - x) (5 / 2), mul_div_assoc] at hc
  rw [log_middle (by linarith only [hx]) (hxy.trans hy),
    log_middle (by linarith only [hx, hxy]) hy]
  linarith only [ha, hc]

theorem growth_log {x y : ℝ} (hx : 515 ≤ x) (hxy : x ≤ y) :
    log (curve x) - 5 / 2 * log x ≤ log (curve y) - 5 / 2 * log y := by
  rcases le_total y 1158 with hy | hy
  · exact middle_growth hx hxy hy
  rcases le_total x 1158 with hx' | hx'
  · refine (middle_growth hx hx' le_rfl).trans_eq ?_
    rw [log_last le_rfl, log_last hy]
    ring
  rw [log_last hx', log_last hy]
  linarith

/-- The price at the upper retained count, evaluated at the lower depth. -/
noncomputable def priceRatio (u : ℝ) : ℝ :=
  curve (u / 1.585) / curve (u / 1.585 - 0.545 * u)

noncomputable def c (u : ℕ) : ℝ := priceRatio u

theorem c_pos (u : ℕ) : 0 < c u := div_pos (curve_pos _) (curve_pos _)

theorem scale_eq (x : ℝ) : x / 1.585 = 200 * x / 317 := by ring

theorem ratio_antitone {u v : ℝ} (hu : 6000 ≤ u) (huv : u ≤ v) :
    priceRatio v ≤ priceRatio u := by
  have hu₁ : 1158 ≤ u / 1.585 := by rw [scale_eq]; linarith only [hu]
  have hv₁ : 1158 ≤ v / 1.585 := by rw [scale_eq]; linarith only [hu, huv]
  have hu₂ : 515 ≤ u / 1.585 - 0.545 * u := by rw [scale_eq]; linarith only [hu]
  have hv₂ : u / 1.585 - 0.545 * u ≤ v / 1.585 - 0.545 * v := by
    rw [scale_eq, scale_eq]
    linarith only [huv]
  have he : log (v / 1.585) - log (u / 1.585) =
      log (v / 1.585 - 0.545 * v) - log (u / 1.585 - 0.545 * u) := by
    rw [← Real.log_div (by linarith only [hv₁]) (by linarith only [hu₁]),
      ← Real.log_div (by linarith only [hu₂, hv₂]) (by linarith only [hu₂])]
    congr 1
    rw [div_eq_div_iff (by linarith only [hu₁]) (by linarith only [hu₂])]
    ring
  unfold priceRatio
  rw [← Real.log_le_log_iff (div_pos (curve_pos _) (curve_pos _))
    (div_pos (curve_pos _) (curve_pos _)), Real.log_div (curve_pos _).ne' (curve_pos _).ne',
    Real.log_div (curve_pos _).ne' (curve_pos _).ne', log_last hv₁, log_last hu₁]
  linarith only [growth_log hu₂ hv₂, he]

private theorem top_compare : Weight.top ≤ 60 * curve 515 := by
  have hb : Weight.b ^ (643 : ℕ) ≤ 60 := by
    rw [Weight.b, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show (158 : ℕ) ^ 643 ≤ 60 * 157 ^ 643 by decide +kernel)
  rw [Weight.curve_middle (by norm_num) (by norm_num),
    show (515 : ℝ) - 205 = ((310 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Weight.top, show 953 = 643 + 310 by rfl, pow_add]
  linarith only [mul_le_mul_of_nonneg_right hb
    (mul_pos Weight.mid_pos (pow_pos Weight.b_pos 310)).le]

theorem c_le {u : ℕ} (hu : 6000 ≤ u) : c u ≤ 1200 := by
  refine (ratio_antitone (u := 6000) le_rfl (by exact_mod_cast hu : (6000 : ℝ) ≤ u)).trans ?_
  have htop : curve (6000 / 1.585) ≤ 20 * Weight.top := by
    apply le_of_sq_le_sq _ (mul_pos (by norm_num) Weight.top_pos).le
    rw [Weight.curve_sq_last (by norm_num), mul_pow, mul_comm ((20 : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
  rw [priceRatio, div_le_iff₀ (curve_pos _)]
  linarith only [htop, top_compare,
    curve_mono (by norm_num : (515 : ℝ) ≤ 6000 / 1.585 - 0.545 * 6000)]

/-- The retained price including the count bound and original phase. -/
theorem retained {u : ℕ} (hu : 6000 ≤ u) :
    c u * (CrestCount.L (M u) (r u + 1) + 30 * 0.9692 ^ k u) < 0.80 := by
  have hu' : (6000 : ℝ) ≤ u := by exact_mod_cast hu
  have hr : 680 ≤ Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu' 3)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (scalar hu) (c_pos u).le) ?_
  refine lt_of_le_of_lt (mul_le_mul (c_le hu)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) (by positivity) (by norm_num)) ?_
  norm_num

end CollatzLocal.Five.LongSkip
end

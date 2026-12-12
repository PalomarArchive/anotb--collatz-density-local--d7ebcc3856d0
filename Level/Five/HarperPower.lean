module

public import Level.Five.HarperReplay
public import Level.Five.HarperPoint
import Mathlib.Analysis.MeanInequalities

/-!
# From endpoint checks to power expansion

Weighted AM-GM bounds the concave power by its tangent. The integer
certificate puts the tangent below both ends of each polygon segment.
Since the two lines are affine, this certifies every intermediate size.
-/

@[expose] public section
namespace FourRoute.Harper

private noncomputable def tangent (B z x : ℝ) : ℝ :=
  (113 * x + 12 * z) * B ^ (12 / 125 : ℝ) / (125 * z ^ (12 / 125 : ℝ))

private theorem power_le_tangent {B z x : ℝ} (hB : 0 < B) (hz : 0 < z) (hx : 0 ≤ x) :
    (x / B) ^ (113 / 125 : ℝ) ≤ tangent B z x / B := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 113 / 125) (by norm_num : (0 : ℝ) ≤ 12 / 125)
    hx hz.le (by norm_num)
  unfold tangent
  rw [Real.div_rpow hx hB.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hB _) hB,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc (113 * x + 12 * z),
    ← Real.rpow_add hB, show (12 / 125 : ℝ) + 113 / 125 = 1 by norm_num, Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_right h hB.le]

private theorem power12 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (12 / 125 : ℝ)) ^ 125 = x ^ 12 := by
  rw [← Real.rpow_mul_natCast hx,
    show (12 / 125 : ℝ) * ((125 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private theorem tangent_pass {x y z : ℕ} (hz : 0 < z) (h : Pass x y z) :
    tangent (2 ^ 166) z x ≤ (y : ℝ) := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  unfold tangent
  rw [div_le_iff₀ (by positivity), ← mul_assoc (y : ℝ) 125, mul_comm (y : ℝ) 125]
  apply le_of_pow_le_pow_left₀ (n := 125) (by decide) (by positivity)
  rw [mul_pow, power12 (by positivity), mul_pow, power12 hz'.le]
  unfold Pass at h
  exact_mod_cast h

private theorem tangent_mix (B z x y t : ℝ) :
    tangent B z ((1 - t) * x + t * y) =
      (1 - t) * tangent B z x + t * tangent B z y := by
  unfold tangent
  ring

/-- The bound holds for the entire real segment, including both endpoints. -/
theorem segment_power {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 166)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (point 166 i t / 2 ^ 166) ^ (113 / 125 : ℝ) ≤
      curve 166 3 (point 166 i t) / 2 ^ 166 := by
  obtain ⟨z, hz, h0, h1⟩ := segment_check hi hi'
  have hpos : 0 ≤ point 166 i t := (Nat.cast_nonneg _).trans (point_lo _ _ ht)
  refine (power_le_tangent (by positivity) (Nat.cast_pos.mpr hz) hpos).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [curve_point 166 3 i hi ht ht', point, tangent_mix, point,
    show i + 3 + 1 = i + 1 + 3 by omega]
  exact add_le_add (mul_le_mul_of_nonneg_left (tangent_pass hz h0) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (tangent_pass hz h1) ht)

/-- Every real volume between one and the size of the cube. -/
theorem curve_power_real {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2 ^ 166) :
    (x / 2 ^ 166) ^ (113 / 125 : ℝ) ≤ curve 166 3 x / 2 ^ 166 := by
  obtain ⟨i, hi, hi', t, ht, ht', he⟩ := point_exists_real (by decide : 1 ≤ 166) hx hx'
  rw [he]
  exact segment_power hi hi' ht ht'

/-- The origin is separate, since the first nonzero size is one. -/
theorem curve_power {a : ℕ} (ha : a ≤ 2 ^ 166) :
    ((a : ℝ) / 2 ^ 166) ^ (113 / 125 : ℝ) ≤ curve 166 3 a / 2 ^ 166 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha'
  · simp [Real.zero_rpow (by norm_num : (113 / 125 : ℝ) ≠ 0)]
  exact curve_power_real (by exact_mod_cast show 1 ≤ a from ha') (by exact_mod_cast ha)

end FourRoute.Harper
end

module

public import Level.Five.PrefixWeightRatio
public import Level.Five.PrefixWeightTop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two variable coefficients of the three-weight estimate

Anchor both exponentials at depth 205. From that join onwards the two
coefficients are nonincreasing. At integer depths their squares use only
natural powers of rational numbers, including on the final branch.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Real Swap

theorem aT_mid (y : ℝ) : aT y = curve y / (mid * t ^ (y - 205)) := by
  have he : t ^ (y - 4) = t ^ (201 : ℕ) * t ^ (y - 205) := by
    rw [← rpow_natCast, ← rpow_add t_pos, Nat.cast_ofNat]
    congr 1
    ring
  rw [aT, mid, he, mul_assoc]

theorem aB_mid (y : ℝ) : aB y = curve y / (mid * b ^ (y - 205)) := by
  rw [aB, P_205]

private theorem coeff_nat {y : ℕ} (hy : 205 ≤ y) (r : ℝ) :
    curve y / (mid * r ^ ((y : ℝ) - 205)) = P y / mid * (1 / r) ^ (y - 205) := by
  have he : r ^ ((y : ℝ) - 205) = r ^ (y - 205) := by
    rw [← rpow_natCast, Nat.cast_sub hy, Nat.cast_ofNat]
  rw [P, he, div_mul_eq_div_div, div_pow, one_pow, one_div, div_eq_mul_inv (curve y / mid)]

theorem aT_nat {y : ℕ} (hy : 205 ≤ y) :
    aT y = P y / mid * (1 / t) ^ (y - 205) := by
  rw [aT_mid, coeff_nat hy]

theorem aB_nat {y : ℕ} (hy : 205 ≤ y) :
    aB y = P y / mid * (1 / b) ^ (y - 205) := by
  rw [aB_mid, coeff_nat hy]

theorem aT_sq_nat {y : ℕ} (hy : 205 ≤ y) :
    aT y ^ 2 = (P y / mid) ^ 2 * ((1 / t) ^ (y - 205)) ^ 2 := by
  rw [aT_nat hy, mul_pow]

theorem aB_sq_nat {y : ℕ} (hy : 205 ≤ y) :
    aB y ^ 2 = (P y / mid) ^ 2 * ((1 / b) ^ (y - 205)) ^ 2 := by
  rw [aB_nat hy, mul_pow]

theorem aT_eq_aB {y : ℕ} (hy : 205 ≤ y) :
    aT y = aB y * (b / t) ^ (y - 205) := by
  rw [aT_nat hy, aB_nat hy, mul_assoc, ← mul_pow,
    show 1 / b * (b / t) = 1 / t by field_simp [b_pos.ne', t_pos.ne']]

theorem aB_one {y : ℝ} (hy : 205 ≤ y) (hy' : y ≤ 1158) : aB y = 1 := by
  rw [aB_mid, curve_middle hy hy', div_self (mul_pos mid_pos (rpow_pos_of_pos b_pos _)).ne']

theorem aB_last {y : ℝ} (hy : 1158 ≤ y) :
    aB y = (y / 1158) ^ (5 / 2 : ℝ) / b ^ (y - 1158) := by
  have he : b ^ (y - 205) = b ^ (953 : ℕ) * b ^ (y - 1158) := by
    rw [← rpow_natCast, ← rpow_add b_pos, Nat.cast_ofNat]
    congr 1
    ring
  rw [aB_mid, curve_last hy, he, ← mul_assoc mid, ← top, mul_div_mul_left _ _ top_pos.ne']

theorem aB_sq_last {y : ℕ} (hy : 1158 ≤ y) :
    aB y ^ 2 = ((y : ℝ) / 1158) ^ (5 : ℕ) / b ^ (2 * (y - 1158)) := by
  have he : b ^ ((y : ℝ) - 1158) = b ^ (y - 1158) := by
    rw [← rpow_natCast, Nat.cast_sub hy, Nat.cast_ofNat]
  rw [aB_last (by exact_mod_cast hy), he, div_pow,
    ← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (y : ℝ) / 1158),
    show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast,
    ← pow_mul, Nat.mul_comm]

private theorem coeff_decrease {x y r : ℝ} (hr : 0 < r)
    (h : curve y ≤ r ^ (y - x) * curve x) :
    curve y / (mid * r ^ (y - 205)) ≤ curve x / (mid * r ^ (x - 205)) := by
  have hp (z : ℝ) := mul_pos mid_pos (rpow_pos_of_pos hr z)
  rw [div_le_div_iff₀ (hp _) (hp _)]
  refine (mul_le_mul_of_nonneg_right h (hp _).le).trans_eq ?_
  calc
    _ = curve x * (mid * (r ^ (y - x) * r ^ (x - 205))) := by ring
    _ = _ := by rw [← rpow_add hr, sub_add_sub_cancel]

theorem aT_antitone : Antitone aT := by
  intro x y hxy
  rw [aT_mid, aT_mid]
  exact coeff_decrease t_pos (growth_t hxy)

theorem aB_antitone {x y : ℝ} (hx : 205 ≤ x) (hxy : x ≤ y) : aB y ≤ aB x := by
  rw [aB_mid, aB_mid]
  exact coeff_decrease b_pos (growth_b hx hxy)

end CollatzLocal.Five.Weight
end

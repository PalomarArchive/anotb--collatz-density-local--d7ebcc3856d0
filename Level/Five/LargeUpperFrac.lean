module

public import Level.Five.LargeTableDefs
public import Level.Five.LargePriceDefs
public import Level.Five.PrefixWeightCoeffs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interpreting the rational endpoint tests

Squaring the two variable coefficients removes the fractional power
in the last piece of the weight. Each resulting product is a ratio
of natural numbers, as are the one-bit factors of all three slopes.
-/

@[expose] public section
namespace CollatzLocal.Five.Large
open Weight

noncomputable def Fraction.val (x : Fraction) : ℝ := (x.num : ℝ) / x.den

theorem Fraction.val_mul (x y : Fraction) : (x.mul y).val = x.val * y.val := by
  rw [Fraction.mul, Fraction.val, Fraction.val, Fraction.val, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

theorem Fraction.val_pow (x : Fraction) (n : ℕ) : (x.pow n).val = x.val ^ n := by
  rw [Fraction.pow, Fraction.val, Fraction.val, Nat.cast_pow, Nat.cast_pow, div_pow]

theorem Fits.le {x : Fraction} {a e : ℕ} (h : Fits x a e) :
    x.val ≤ ((a : ℝ) / 10000) ^ e := by
  rw [Fraction.val, div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr h.1) (by positivity)]
  exact_mod_cast h.2

private theorem growthSq_val {y : ℕ} (hy : 205 ≤ y) : (growthSq y).val = (P y / mid) ^ 2 := by
  have hb : (Fraction.mk 158 157).val = b := by norm_num [Fraction.val, b]
  by_cases h : y ≤ 1158
  · rw [growthSq, ite_eq_left h, Fraction.val_pow, Fraction.val_pow, hb, P_middle hy h,
      mul_div_cancel_left₀ _ mid_pos.ne']
  have he : (Fraction.mk y 1158).val = (y : ℝ) / 1158 := by simp [Fraction.val]
  rw [growthSq, ite_eq_right h, Fraction.val_mul, Fraction.val_pow, Fraction.val_pow, hb,
    Fraction.val_pow, he, div_pow (P y) mid 2, P_sq_last (by omega : 1158 ≤ y), top,
    mul_pow, mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 mid_pos.ne')]

theorem coeffSq_t {y : ℕ} (hy : 205 ≤ y) : (coeffSq y 40).val = aT y ^ 2 := by
  rw [coeffSq, Fraction.val_mul, growthSq_val hy, Fraction.val_pow, Fraction.val_pow, aT_sq_nat hy,
    show (Fraction.mk 40 (40 + 1)).val = 1 / Swap.t by norm_num [Fraction.val, Swap.t]]

theorem coeffSq_b {y : ℕ} (hy : 205 ≤ y) : (coeffSq y 157).val = aB y ^ 2 := by
  rw [coeffSq, Fraction.val_mul, growthSq_val hy, Fraction.val_pow, Fraction.val_pow, aB_sq_nat hy,
    show (Fraction.mk 157 (157 + 1)).val = 1 / b by norm_num [Fraction.val, b]]

noncomputable def slope (q : ℕ) : ℝ := ((q : ℝ) + 1) / q

theorem slope40 : slope 40 = Swap.t := by norm_num [slope, Swap.t]
theorem slope157 : slope 157 = b := by norm_num [slope, b]
theorem slope462 : slope 462 = c := by norm_num [slope, c]

private theorem sFrac_val {q : ℕ} (hq : 0 < q) : (sFrac q).val = CrestCount.S (slope q) := by
  rw [sFrac, Fraction.val, CrestCount.S, slope]
  push_cast
  field_simp

private theorem jFrac_val {q : ℕ} (hq : 0 < q) : (jFrac q).val = Tilt.J (slope q) := by
  rw [jFrac, Fraction.val, Tilt.J, slope]
  push_cast
  field_simp
  ring

private theorem zFrac_val {q : ℕ} (hq : 0 < q) : (zFrac q).val = Kraw.Z (slope q) := by
  rw [zFrac, Fraction.val, Kraw.Z, slope]
  push_cast
  field_simp
  ring

theorem countSq_val (k M : ℕ) {q : ℕ} (hq : 0 < q) (L a : Fraction) :
    (countSq k M q L a).val =
      L.val ^ 2 * (a.val * CrestCount.S (slope q) ^ k * Tilt.J (slope q) ^ M) := by
  simp only [countSq, Fraction.val_mul, Fraction.val_pow, sFrac_val hq, jFrac_val hq]

theorem errorSq_val (k n : ℕ) {q : ℕ} (hq : 0 < q) (a : Fraction) :
    (errorSq k n q a).val =
      (30 * 0.9692 ^ k * Kraw.Z (slope q) ^ n) ^ 2 * a.val := by
  simp only [errorSq, Fraction.val_mul, Fraction.val_pow, zFrac_val hq,
    show (Fraction.mk 30 1).val = 30 by norm_num [Fraction.val],
    show (Fraction.mk 9692 10000).val = 0.9692 by norm_num [Fraction.val]]

theorem tail_val (y n : ℕ) :
    (tail y n).val = 9 * (41 / 60 : ℝ) ^ y * (5 / 4) ^ n := by
  simp only [tail, Fraction.val_mul, Fraction.val_pow]
  norm_num [Fraction.val]

end CollatzLocal.Five.Large
end

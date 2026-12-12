module

public import Level.Five.SwapPriceRow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering both real-valued prices from the integer numerator

The inner row has scale L. An extra factor 2ᵏ clears the swap error
in the outer row, whose total denominator is therefore 160ᵏ L.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset

theorem weight_cast {n j : ℕ} (hj : j ≤ n) :
    (weight n j : ℝ) = 80 ^ n * (p n j * t ^ j) := by
  unfold weight p t
  push_cast
  rw [show (80 : ℝ) = 2 * 40 by norm_num, mul_pow, div_pow,
    show (40 : ℝ) ^ n = 40 ^ (n - j) * 40 ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

theorem ratio_cast (d : ℕ) : (ratio d : ℝ) = 20 * R d := by
  unfold ratio R
  split_ifs <;> norm_num

private theorem diff_cast (a b : ℕ) :
    (↑((a - b) + (b - a)) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem charge_cast {m : ℕ} (hm : 0 < m) (d l : ℕ) :
    (charge m d l : ℝ) = 20 * m *
      (if 4 ≤ d - l then |1 - 2 * (l : ℝ) / m| else R (d - l)) := by
  unfold charge
  split_ifs
  · have hp : (0 : ℝ) < m := by exact_mod_cast hm
    have he : (m : ℝ) * |1 - 2 * (l : ℝ) / m| = |(m : ℝ) - 2 * l| := by
      calc
        _ = |(m : ℝ)| * |1 - 2 * (l : ℝ) / m| := by rw [abs_of_pos hp]
        _ = _ := by rw [← abs_mul, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    rw [Nat.cast_mul, diff_cast, mul_assoc, he]
    push_cast
    rfl
  · rw [Nat.cast_mul, ratio_cast]
    ring

theorem L_pos {m : ℕ} (hm : 0 < m) : (0 : ℝ) < L m := by
  unfold L unit20
  positivity

theorem A'_cast {m : ℕ} (hm : 0 < m) (d : ℕ) : (A' m d : ℝ) = (L m : ℝ) * A m d := by
  rw [A', row_eq, Nat.cast_mul, Nat.cast_sum, A, mul_sum, mul_sum]
  apply sum_congr rfl
  intro l hl
  have hl' : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [Nat.cast_mul (weight m l), weight_cast hl', charge_cast hm, L, unit20]
  push_cast
  rw [show (160 : ℝ) = 2 * 80 by norm_num, mul_pow]
  ring

theorem B'_cast {m : ℕ} (hm : 0 < m) : (B' m : ℝ) = (L m : ℝ) * B m := by
  unfold B' B L unit20
  push_cast [Nat.cast_sub hm]
  rw [div_pow]
  field_simp
  ring

private theorem choice_cast {m : ℕ} (hm : 0 < m) (k j d : ℕ) :
    (↑(min (2 ^ k * unit20 m * ratio d)
      (2 ^ k * A' m (min (m + 4) d) + 3 ^ j * B' m)) : ℝ) =
    2 ^ k * (L m : ℝ) * min (R d) (A m d + B m * 3 ^ j / 2 ^ k) := by
  rw [A'_clip, Nat.cast_min, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [Nat.cast_mul, ratio_cast, L]
    push_cast
    ring
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, A'_cast hm, B'_cast hm]
    push_cast
    field_simp

/-- The integer and real comparisons agree before any rounding. -/
theorem numerator_cast {m : ℕ} (hm : 0 < m) (k s : ℕ) :
    (numerator m k s (A' m) : ℝ) = (160 ^ k * (L m : ℝ)) * cost m k s := by
  rw [numerator, row_eq, Nat.cast_sum, cost, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_mul, weight_cast hj', choice_cast hm,
    show (160 : ℝ) = 2 * 80 by norm_num, mul_pow]
  ring

theorem of_integer {m k s b : ℕ} (hm : 0 < m)
    (h : numerator m k s (A' m) * 1000000000 ≤ b * (160 ^ k * L m)) :
    cost m k s ≤ (b : ℝ) / 1000000000 := by
  have he := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at he
  rw [numerator_cast hm, mul_assoc, mul_comm (b : ℝ)] at he
  have hp := L_pos hm
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).mpr
    (le_of_mul_le_mul_left he (by positivity))

end CollatzLocal.Five.Swap
end

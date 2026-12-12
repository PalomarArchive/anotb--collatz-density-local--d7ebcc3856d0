module

public import Level.Five.PrefixWeightSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ratios paid by counts with four or more digits left

The first two branches have exponential denominators. Translating
their numerators to the minimum possible depth gives the two tilted
coefficients. Beyond the last join the slope alone supplies the bound.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Real Swap

theorem aT_pos (y : ℝ) : 0 < aT y :=
  div_pos (curve_pos _) (mul_pos (by norm_num) (rpow_pos_of_pos t_pos _))

theorem aB_pos (y : ℝ) : 0 < aB y :=
  div_pos (curve_pos _) (mul_pos (P_pos _) (rpow_pos_of_pos b_pos _))

theorem a_pos (y : ℝ) : 0 < a y := rpow_pos_of_pos (div_pos b_pos t_pos) _

private theorem exp_ratio {x s y i M r : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hs : curve s ≤ r ^ (s - y) * curve y)
    (hp : curve (s - i) = M * r ^ (s - i - x)) :
    curve s / curve (s - i) ≤ curve y / (M * r ^ (y - x)) * r ^ i := by
  have hn := rpow_pos_of_pos hr (y - x)
  have he : r ^ (s - y) * r ^ (y - x) = r ^ i * r ^ (s - i - x) := by
    rw [← rpow_add hr, ← rpow_add hr]
    congr 1
    ring
  rw [hp, div_le_iff₀ (mul_pos hM (rpow_pos_of_pos hr _))]
  refine hs.trans_eq ?_
  calc
    _ = curve y / (M * r ^ (y - x)) * M * (r ^ (s - y) * r ^ (y - x)) := by
      field_simp
    _ = _ := by rw [he]; ring

theorem aT_le (y : ℝ) : aT y ≤ a y := by
  rcases le_total y 205 with hy | hy
  · have hp : 0 < 13 / 5 * t ^ (y - 4) := mul_pos (by norm_num) (rpow_pos_of_pos t_pos _)
    rw [aT, curve_first hy, div_self hp.ne', a, max_eq_right (sub_nonpos.mpr hy), rpow_zero]
  have hp : 0 < 13 / 5 * t ^ (y - 4) := mul_pos (by norm_num) (rpow_pos_of_pos t_pos _)
  have he : t ^ (y - 4) = t ^ (y - 205) * t ^ (201 : ℕ) := by
    rw [← rpow_natCast, ← rpow_add t_pos, Nat.cast_ofNat]
    congr 1
    ring
  rw [aT, a, max_eq_left (sub_nonneg.mpr hy), div_le_iff₀ hp,
    div_rpow b_pos.le t_pos.le, he]
  refine (growth_b le_rfl hy).trans_eq ?_
  rw [curve_205, mid]
  have ht := rpow_pos_of_pos t_pos (y - 205)
  field_simp

theorem medium {s y i : ℝ} (hys : y ≤ s) (hi : max (y - 205) 0 ≤ i) :
    curve s / curve (s - i) ≤ a y * t ^ i := by
  have h := max_le_iff.mp hi
  have hp := curve_first (show y - i ≤ 205 by linarith only [h.1])
  refine (ratio_shift hys h.2).trans ?_
  exact (exp_ratio t_pos (by norm_num) (growth_t (le_refl y)) hp).trans
    (mul_le_mul_of_nonneg_right (aT_le y) (rpow_pos_of_pos t_pos i).le)

theorem a_nat (y : ℕ) : a y = (b / t) ^ (y - 205) := by
  rw [a]
  rcases Nat.le_total y 205 with hy | hy
  · have he : (y : ℝ) ≤ 205 := by exact_mod_cast hy
    rw [max_eq_right (sub_nonpos.mpr he), Nat.sub_eq_zero_of_le hy, rpow_zero, pow_zero]
  · have he : (205 : ℝ) ≤ y := by exact_mod_cast hy
    rw [max_eq_left (sub_nonneg.mpr he), ← rpow_natCast, Nat.cast_sub hy, Nat.cast_ofNat]

/-- The minimum depth can be rounded up before choosing the lower count cutoff. -/
theorem medium_nat {s y i : ℕ} (hys : y ≤ s) (hi : y - 205 ≤ i) (hd : 4 ≤ s - i) :
    P s / P (s - i) ≤ (b / t) ^ (y - 205) * t ^ i := by
  have hy : (y : ℝ) ≤ i + 205 := by exact_mod_cast (show y ≤ i + 205 by omega)
  rw [P, P, Nat.cast_sub (by omega : i ≤ s), ← a_nat, ← rpow_natCast t]
  exact medium (Nat.cast_le.mpr hys)
    (max_le (by linarith only [hy]) (Nat.cast_nonneg i))

theorem low_nat {s y i : ℕ} (hys : y ≤ s) (hi : i < y - 205) :
    P s / P (s - i) ≤ b ^ (y - 205) := by
  have hd : 205 ≤ s - i := by omega
  have he := growth_b (show (205 : ℝ) ≤ (↑(s - i) : ℝ) by exact_mod_cast hd)
    (Nat.cast_le.mpr (Nat.sub_le s i))
  rw [← Nat.cast_sub (Nat.sub_le s i), Nat.sub_sub_self (by omega : i ≤ s), rpow_natCast] at he
  rw [div_le_iff₀ (P_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b_gt_one.le hi.le)
    (P_pos _).le)

theorem long {s i : ℕ} {y : ℝ} (h₀ : 205 ≤ y) (hy : y ≤ (s : ℝ)) (hd : 4 ≤ s - i) :
    P s / P (s - i) ≤ envelope y i := by
  rw [P, P, Nat.cast_sub (by omega : i ≤ s), envelope]
  rcases le_total ((s : ℝ) - i) 205 with h | h
  · apply le_max_of_le_left
    rw [aT, ← rpow_natCast t]
    exact exp_ratio t_pos (by norm_num) (growth_t hy) (curve_first h)
  apply le_max_of_le_right
  rcases le_total ((s : ℝ) - i) 1158 with hx | hx
  · apply le_max_of_le_left
    rw [aB, P_205, ← rpow_natCast b]
    exact exp_ratio b_pos mid_pos (growth_b h₀ hy) (curve_middle h hx)
  apply le_max_of_le_right
  have he := growth_c hx (sub_le_self _ (Nat.cast_nonneg i))
  rw [sub_sub_cancel, rpow_natCast] at he
  exact (div_le_iff₀ (curve_pos _)).mpr he

end CollatzLocal.Five.Weight
end

module

public import Level.Five.PrefixWeightSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retained and omitted count weights

An exponential tilt steeper than the first branch makes the tilted
weight decrease with depth. For retained counts only the length of
the shift matters, since the largest ratio occurs at the smallest depth.
-/

@[expose] public section

namespace CollatzLocal.Five.Weight

open Real Swap

theorem tilted {r : ℝ} (hr : t ≤ r) (z : ℝ) :
    Antitone fun y => curve y * r ^ (z - y) := by
  intro x y hxy
  have hp := t_pos.trans_le hr
  have h := growth hxy hp ((rate_le_t x).trans (log_le_log t_pos hr))
  refine (mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hp (z - y)).le).trans_eq ?_
  rw [mul_comm _ (curve x), mul_assoc, ← rpow_add hp, show y - x + (z - y) = z - x by ring]

theorem high {s y : ℝ} (hy : y ≤ s) :
    curve s * (3 / 2 : ℝ) ^ (3 - s) ≤ curve y * (3 / 2 : ℝ) ^ (3 - y) :=
  tilted (by norm_num [t] : t ≤ 3 / 2) 3 hy

theorem high_nat {s y : ℕ} (hy : 3 ≤ y) (hys : y ≤ s) :
    P s * (2 / 3 : ℝ) ^ (s - 3) ≤ P y * (2 / 3 : ℝ) ^ (y - 3) := by
  have he := (P_growth hys).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t_pos.le
      (by norm_num [t] : t ≤ (3 / 2 : ℝ)) (s - y)) (P_pos y).le)
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2 / 3 : ℝ) ^ (s - 3))).trans_eq ?_
  rw [show s - 3 = (s - y) + (y - 3) by omega, pow_add]
  calc
    _ = (3 / 2 : ℝ) ^ (s - y) * (2 / 3) ^ (s - y) * (P y * (2 / 3) ^ (y - 3)) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

theorem retained {s i : ℕ} {y w : ℝ} (hy : y ≤ (s : ℝ)) (hi : (i : ℝ) ≤ w)
    (hd : 4 ≤ s - i) :
    P s / P (s - i) ≤ curve y / curve (y - w) := by
  rw [P, P, Nat.cast_sub (by omega : i ≤ s)]
  exact (ratio_shift hy (Nat.cast_nonneg i)).trans (div_le_div_of_nonneg_left
    (curve_pos _).le (curve_pos _) (curve_mono (sub_le_sub_left hi y)))

theorem raw_ratio {s i : ℕ} (hd : 4 ≤ s - i) : P s / P (s - i) ≤ P (4 + i) := by
  have h := retained (y := ((4 + i : ℕ) : ℝ)) (w := i)
    (Nat.cast_le.mpr (show 4 + i ≤ s by omega)) le_rfl hd
  rw [show ((4 + i : ℕ) : ℝ) - i = 4 by
    rw [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]] at h
  refine h.trans (div_le_self (curve_pos _).le ?_)
  have hc : curve 4 = 13 / 5 := by rw [← P_four, P, Nat.cast_ofNat]
  rw [hc]
  norm_num

theorem omitted {w : ℝ} {i : ℕ} (hi : w ≤ (i : ℝ)) :
    P (4 + i) ≤ curve (4 + w) * (6 / 5 : ℝ) ^ ((i : ℝ) - w) := by
  have h : 4 + w ≤ 4 + (i : ℝ) := by linarith only [hi]
  have ht := (rate_le_t (4 + w)).trans (log_le_log t_pos (by norm_num [t] : t ≤ 6 / 5))
  rw [P, Nat.cast_add, Nat.cast_ofNat, mul_comm]
  simpa only [add_sub_add_left_eq_sub] using growth h (by norm_num : (0 : ℝ) < 6 / 5) ht

theorem omitted_tilt {w : ℝ} {i : ℕ} (hi : w ≤ (i : ℝ)) :
    P (4 + i) ≤ curve (4 + w) * (5 / 6 : ℝ) ^ w * (6 / 5 : ℝ) ^ i := by
  refine (omitted hi).trans_eq ?_
  rw [rpow_sub (by norm_num : (0 : ℝ) < 6 / 5), rpow_natCast,
    show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num,
    inv_rpow (by norm_num : (0 : ℝ) ≤ 6 / 5)]
  ring

end CollatzLocal.Five.Weight
end

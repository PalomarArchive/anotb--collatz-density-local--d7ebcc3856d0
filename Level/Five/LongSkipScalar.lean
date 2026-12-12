module

public import Level.Five.LongSkipCuts
public import Level.Five.CrestCountRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unit-weight estimate for long skips

Two squarings compare the fourth roots in the leading count bound.
For the phase error even the linear factor `u` can replace `u^(3/4)`.
The resulting geometric sequence times its index decreases from 600.
-/

@[expose] public section

namespace CollatzLocal.Five.LongSkip

open CrestCount

theorem ratio_le {u : ℕ} (hu : 6000 ≤ u) : ratio (M u) (r u) ≤ 0.077 := by
  have hu' : (6000 : ℝ) ≤ u := by exact_mod_cast hu
  have hm : 9 * (u : ℝ) ≤ 10 * M u := by exact_mod_cast M_lower u
  have hr : 2000 * (r u : ℝ) ≤ 7 * u := by
    have := h_small hu
    unfold h at this
    exact_mod_cast (show 2000 * r u ≤ 7 * u by omega)
  rw [ratio, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith only [hu', hm])]
  linarith only [hu', hm, hr]

private theorem root_lower (u : ℕ) :
    0.924 * Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) ≤
      Real.sqrt (Real.sqrt ((M u : ℝ) ^ 3)) := by
  have hm : 9 * (u : ℝ) ≤ 10 * M u := by exact_mod_cast M_lower u
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hm 3,
    show 0 ≤ (u : ℝ) ^ 3 by positivity]

theorem leading {u : ℕ} (hu : 6000 ≤ u) :
    L (M u) (r u + 1) ≤ 0.447 / Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) := by
  have h₀ : 0 < u := by omega
  have hm : 0 < M u := by have := M_min hu; omega
  have hr : 0.923 ≤ 1 - ratio (M u) (r u) := by linarith only [ratio_le hu]
  have hp : 0 < 1 - ratio (M u) (r u) := by linarith only [hr]
  rw [L, Nat.add_sub_cancel, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul (root_lower u) hr (by norm_num) (by positivity),
    Real.sqrt_nonneg (Real.sqrt ((u : ℝ) ^ 3))]

private theorem decay {j : ℕ} (hj : 600 ≤ j) :
    30 * (0.9692 : ℝ) ^ j * (10 * j) ≤ 0.003 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hp : (0.9692 : ℝ) ^ 100 ≤ 0.044 := by norm_num
    rw [show 600 = 100 * 6 by rfl, pow_mul]
    have hq := pow_le_pow_left₀ (by positivity) hp 6
    push_cast
    linarith only [hq]
  | succ j hj ih =>
    have hj' : (600 : ℝ) ≤ j := by exact_mod_cast hj
    have h : 0.9692 * ((j : ℝ) + 1) ≤ j := by linarith only [hj']
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (0.9692 : ℝ) ^ j)]

theorem phase {u : ℕ} (hu : 6000 ≤ u) :
    30 * (0.9692 : ℝ) ^ k u ≤ 0.003 / Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) := by
  have h₁ : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have h₀ : 0 < u := by omega
  have hk := (k_bounds u).1
  have hr : Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) ≤ 10 * k u := by
    refine le_trans (b := (u : ℝ)) ?_ (by exact_mod_cast hk)
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ h₁ (by decide)
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (decay (by omega))

/-- Combined count and phase estimate before charging continuation costs. -/
theorem scalar {u : ℕ} (hu : 6000 ≤ u) :
    L (M u) (r u + 1) + 30 * 0.9692 ^ k u ≤
      0.45 / Real.sqrt (Real.sqrt ((u : ℝ) ^ 3)) := by
  refine (add_le_add (leading hu) (phase hu)).trans_eq ?_
  rw [← add_div]
  norm_num

theorem scalar_rpow {u : ℕ} (hu : 6000 ≤ u) :
    L (M u) (r u + 1) + 30 * 0.9692 ^ k u ≤ 0.45 * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
  refine (scalar hu).trans_eq ?_
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num

end CollatzLocal.Five.LongSkip
end

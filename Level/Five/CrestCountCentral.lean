module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity

/-!
# Central binomial bound for the first signed count

The induction over integer coefficients leaves a slack of exactly `4 * n`
in the recurrence for the prefactors. Squaring twice then gives the fourth
root bound used at lengths at least 63.
-/

@[expose] public section
namespace CollatzLocal.Five.CrestCount

/-- Fair central probability in row `2 * n`. -/
noncomputable def u (n : ℕ) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹ * ((2 * n).choose n : ℝ)

theorem central_sq (n : ℕ) :
    (3 * n + 1) * n.centralBinom ^ 2 ≤ (4 ^ n) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    calc
      _ = (3 * (n + 1) + 1) * (2 * (2 * n + 1)) ^ 2 * n.centralBinom ^ 2 := by
        rw [mul_assoc, ← mul_pow, ← Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((3 * (n + 1) + 1) * (2 * (2 * n + 1)) ^ 2 + 4 * n) * n.centralBinom ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = (n + 1) ^ 2 * 16 * ((3 * n + 1) * n.centralBinom ^ 2) := by ring
      _ ≤ (n + 1) ^ 2 * 16 * (4 ^ n) ^ 2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4 n]; ring

theorem u_sq (n : ℕ) : (3 * (n : ℝ) + 1) * u n ^ 2 ≤ 1 := by
  have hc : (3 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
    exact_mod_cast central_sq n
  rw [u, inv_mul_eq_div, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact hc

theorem u_le (n : ℕ) : u n ≤ 1 / Real.sqrt (3 * n + 1) := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]
  exact u_sq n

/-- Upper bound on the first term of the count sum. -/
theorem first_le {M : ℕ} (hM : 63 ≤ M) :
    Real.sqrt (u (M - 1) / (4 * M)) ≤ 0.381 / Real.sqrt (Real.sqrt ((M : ℝ) ^ 3)) := by
  have h : (63 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : 0 < (M : ℝ) := by linarith only [h]
  have hp : (M : ℝ) ≤ 16 * 0.381 ^ 4 * (3 * ((M - 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    linarith only [h]
  have hsq : u (M - 1) ^ 2 * M ≤ 16 * (0.381 : ℝ) ^ 4 := by
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (u (M - 1))),
      mul_le_mul_of_nonneg_left (u_sq (M - 1)) (by norm_num : (0 : ℝ) ≤ 16 * 0.381 ^ 4)]
  have hu : 0 ≤ u (M - 1) := by unfold u; positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (M : ℝ))]

end CollatzLocal.Five.CrestCount
end

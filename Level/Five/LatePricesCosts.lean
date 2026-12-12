module

public import Level.Five.LatePricesTable
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The one-block and two-block comparison costs

The input mass may be any value up to twice the reference mass.
All estimates are uniform in the generation.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePrices

open LateSchedule

variable {j k : ℕ} {a b G H : ℝ}

theorem precisions (j : ℕ) :
    2 ^ 20 ≤ kT j ∧ kT j ≤ kA j ∧ kA j ≤ lo j := by
  refine ⟨lateK_min (length_min j), Nat.ceil_mono ?_, ceil_le_low j⟩
  linarith only [length_pos j]

theorem precision_M (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    2 ^ 20 ≤ kM j ∧ kM j ≤ kT j := by
  have h : (2 : ℝ) ^ 20 ≤ kM j := by
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hs]
  exact ⟨by exact_mod_cast h, Nat.ceil_mono (by linarith only [hs])⟩

private theorem exp_small : Real.exp (-37) ≤ 0.00000000000000009 := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he 37
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hp
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) hp).trans (by norm_num)

theorem K_linear (j : ℕ) : K j ≤ 4480000 * x j := by
  have h0 : (lateLength 0 : ℝ) ≤ 1.120001 * 2 ^ 31 := Entry.reset_real.2.1
  have h := mul_le_mul_of_nonneg_right h0 (x_pos j).le
  have he : (lateLength 0 : ℝ) * x j = lateLength j :=
    mul_div_cancel₀ _ (length_pos 0).ne'
  rw [he] at h
  unfold K
  linarith only [scale_linear j, h, x_pos j]

theorem Kp_scaled (j : ℕ) (hb : 0.14 ≤ b) : K j * p j ≤ 0.000000006 * b / x j := by
  have hx := x_pos j
  rw [p, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hx]
  calc
    _ ≤ 4480000 * x j * (2 * 0.00000000000000009) * x j := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (K_linear j)
        (mul_le_mul_of_nonneg_left exp_small (by norm_num)) (by positivity)
        (by positivity)) hx.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (x j)), sq_nonneg (x j)]

theorem Kp (j : ℕ) (hb : 0.14 ≤ b) : K j * p j ≤ 0.000000006 * b :=
  (Kp_scaled j hb).trans (div_le_self (mul_nonneg (by norm_num) (b_pos hb).le) (one_le_x j))

theorem Columns.pair_first (t : Columns j k b G H) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) :
    Real.sqrt (K j * a) * g j k ≤ 1.415 * b * G := by
  have hp := b_pos hb
  have hK := K_pos j
  have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha hK.le)
  have h₂ : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have he : K j * (2 * b) = 2 * b ^ 2 * (K j / b) := by field_simp
  rw [he, Real.sqrt_mul (show 0 ≤ 2 * b ^ 2 by positivity) (K j / b),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (b ^ 2), Real.sqrt_sq hp.le] at h₁
  refine (mul_le_mul_of_nonneg_right h₁ (g_nonneg j k)).trans ?_
  rw [mul_assoc _ (Real.sqrt (K j / b))]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₂ hp.le) t.first
    (mul_nonneg (Real.sqrt_nonneg _) (g_nonneg j k)) (by positivity)

theorem Columns.pair_second (t : Columns j k b G H) (hb : 0.14 ≤ b) :
    K j * h k ≤ H * b := (div_le_iff₀ (b_pos hb)).mp t.second

theorem E_scaled (j : ℕ) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) :
    E j a ≤ 0.0000004 * b / x j := by
  have t := table_A j hb
  have h₁ := t.pair_first hb ha
  have h₂ := t.pair_second hb
  have h₃ := Kp_scaled j hb
  unfold E
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃, mul_pos (b_pos hb) (inv_pos.mpr (x_pos j))]

theorem E_le (j : ℕ) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) : E j a ≤ 0.0000004 * b :=
  (E_scaled j hb ha).trans (div_le_self (mul_nonneg (by norm_num) (b_pos hb).le) (one_le_x j))

theorem Columns.D_le (t : Columns j k b G H) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) :
    D j a k ≤ (1.415 * G + H + 3 * 0.000000006) * b := by
  unfold D
  linarith only [t.pair_first hb ha, t.pair_second hb, Kp j hb]

theorem D_T (j : ℕ) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) :
    D j a (kT j) < 0.0031 * b := by
  linarith only [(table_T j hb).D_le hb ha, b_pos hb]

theorem D_T_large (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    D j a (kT j) < 0.00000023 * b := by
  linarith only [(table_T_large hb hs).D_le hb ha, b_pos hb]

theorem D_M (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    D j a (kM j) < 0.000211 * b := by
  linarith only [(table_M hb hs).D_le hb ha, b_pos hb]

end CollatzLocal.Five.LatePrices
end

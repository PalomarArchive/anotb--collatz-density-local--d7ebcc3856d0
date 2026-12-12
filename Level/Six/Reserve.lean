module

public import Level.Six.RowBase

/-!
# A summable allowance for the comparison of two precisions

The error in passing from one generation to the next is the sum of
a term charged to the previous potential and an absolute error. Their
remaining sums are bounded by a multiple of 1/x² and 1/x respectively.
-/

@[expose] public section
namespace CollatzPosDens.Level.FixedTime.Row6

private noncomputable def allowance (z : ℝ) (j : ℕ) :=
  0.38 * z / (x j)^2 + 0.215 / x j

private theorem covers {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    0.038 / x j ^ 2 * (2 * z) + 0.023 / x j + allowance z (j + 1) ≤
      allowance z j := by
  have hx := x_pos j
  have hy := x_pos (j + 1)
  have h : 0.38 * z / (x (j + 1))^2 ≤ 0.304 * z / (x j)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ := pow_le_pow_left₀ (by positivity) (x_lower j) 2
    linarith only [mul_le_mul_of_nonneg_left h₂ hz,
      mul_nonneg hz (sq_nonneg (x j))]
  have h' : 0.215 / x (j + 1) ≤ 0.192 / x j := by
    rw [div_le_div_iff₀ hy hx]
    linarith only [x_lower j, hx]
  unfold allowance
  apply le_trans (add_le_add_right (add_le_add h h') _)
  exact le_of_eq (by ring)

/-- A favorable initial difference suffices for a uniform lower bound. -/
theorem positive6 (Z D : ℕ → ℝ) (hD : 0 ≤ D 0) (h₀ : 0.6 + D 0 / 4 ≤ Z 0)
    (hshift : ∀ j, D (j + 1) ≤ Z j)
    (hstep : ∀ j, |Z (j + 1) - Z j| ≤ 0.038 / x j ^ 2 * D j + 0.023 / x j)
    (j : ℕ) : 0.2 ≤ Z j := by
  have hz : 0.6 ≤ Z 0 := by linarith only [h₀, hD]
  have hz₀ : 0 ≤ Z 0 := by linarith only [hz]
  have hn (i : ℕ) : 0 ≤ allowance (Z 0) i := by
    have := x_pos i
    unfold allowance
    positivity
  have hi (i : ℕ) : D (i + 1) ≤ 2 * Z 0 ∧
      |Z (i + 1) - Z 0| + allowance (Z 0) (i + 1) ≤ 0.456 * Z 0 + 0.124 := by
    induction i with
    | zero =>
      have h := hstep 0
      have hc := covers hz₀ 0
      rw [x_zero] at h hc
      rw [show allowance (Z 0) 0 = 0.38 * Z 0 + 0.215 by simp [allowance, x_zero]] at hc
      exact ⟨by linarith only [hshift 0, hz₀], by linarith only [h, hc, h₀]⟩
    | succ i ih =>
      have he := (hstep (i + 1)).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ih.1 (by positivity)) _)
      have htri := abs_add_le (Z (i + 2) - Z (i + 1)) (Z (i + 1) - Z 0)
      rw [sub_add_sub_cancel] at htri
      constructor
      · linarith only [hshift (i + 1), hn (i + 1), ih.2, hz, le_abs_self (Z (i + 1) - Z 0)]
      · linarith only [he, htri, ih.2, covers hz₀ (i + 1)]
  cases j with
  | zero => linarith only [hz]
  | succ i => linarith only [hz, hn (i + 1), (hi i).2, neg_abs_le (Z (i + 1) - Z 0)]

end CollatzPosDens.Level.FixedTime.Row6
end

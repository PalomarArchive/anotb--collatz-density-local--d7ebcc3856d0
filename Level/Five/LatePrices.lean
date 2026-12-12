module

public import Level.Five.LatePricesStable

/-!
# Numerical lower bound for the final visit comparison

At small lengths every parent remains available. At large lengths
the price bounds suffice for any subfamily whose extensions retain
at least 14 percent of the reference mass.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePrices

open LateSchedule

variable {j : ℕ} {a b w : ℝ}

/-- The low-projection exception and the two high-frequency charges. -/
noncomputable def losses (j : ℕ) (a : ℝ) : ℝ :=
  3 * K j * (lateLength j : ℝ) ^ (-1.9 : ℝ) +
    32 * g j (kT j) * Real.sqrt (K j * a) + 33 * K j * h (kT j)

noncomputable def visit (j : ℕ) (a w : ℝ) : ℝ :=
  0.49 * (w - D j a (kT j)) - losses j a

private theorem power_lower (j : ℕ) : (2 : ℝ) ^ 27 ≤ (lateLength j : ℝ) ^ (0.9 : ℝ) := by
  calc
    (2 : ℝ) ^ 27 = 2 ^ ((27 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((31 : ℕ) : ℝ) * 0.9) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((2 : ℝ) ^ 31) ^ (0.9 : ℝ) := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (length_min j) (by norm_num)

theorem exception_price (j : ℕ) (hb : 0.14 ≤ b) :
    3 * K j * (lateLength j : ℝ) ^ (-1.9 : ℝ) ≤ 0.000000001 * b := by
  have hs := length_pos j
  have hk : 3 * K j ≤ 0.0055 * lateLength j := by
    unfold K
    linarith only [scale_linear j, hs]
  have hp := Real.rpow_pos_of_pos hs (-1.9)
  calc
    _ ≤ 0.0055 * lateLength j * (lateLength j : ℝ) ^ (-1.9 : ℝ) :=
      mul_le_mul_of_nonneg_right hk hp.le
    _ = 0.0055 / (lateLength j : ℝ) ^ (0.9 : ℝ) := by
      rw [mul_assoc, mul_comm (lateLength j : ℝ), ← Real.rpow_add_one hs.ne',
        show (-1.9 : ℝ) + 1 = -0.9 by norm_num, Real.rpow_neg hs.le, div_eq_mul_inv]
    _ ≤ 0.0055 / (2 : ℝ) ^ 27 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (power_lower j)
    _ ≤ _ := by linarith only [hb]

theorem losses_small (j : ℕ) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) :
    losses j a < 0.102 * b := by
  have t := table_T j hb
  unfold losses
  linarith only [t.pair_first hb ha, t.pair_second hb, exception_price j hb, b_pos hb]

theorem losses_large (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j) :
    losses j a < 0.000007 * b := by
  have t := table_T_large hb hs
  unfold losses
  linarith only [t.pair_first hb ha, t.pair_second hb, exception_price j hb, b_pos hb]

theorem visit_small (j : ℕ) (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) (hw : 0.999 * b ≤ w) :
    0.38 * b < visit j a w := by
  unfold visit
  linarith only [D_T j hb ha, losses_small j hb ha, hw, b_pos hb]

theorem visit_large (hb : 0.14 ≤ b) (ha : a ≤ 2 * b) (hs : (2 : ℝ) ^ 40 ≤ lateLength j)
    (hw : 0.14 * b ≤ w) : 0.0685 * b < visit j a w := by
  unfold visit
  linarith only [D_T_large hb ha hs, losses_large hb ha hs, hw, b_pos hb]

/-- A scalar conclusion for any late family satisfying (7).
Here w is the one-block extension mass of the retained parents. -/
theorem Comparison.visit_lower {M : ℕ → ℝ} (hM : Comparison M)
    (hsmall : (lateLength j : ℝ) < 2 ^ 40 → M (j + 1) ≤ w)
    (hlarge : (2 : ℝ) ^ 40 ≤ lateLength j → 0.14 * M 1 ≤ w) :
    0.06 * M 1 < visit j (M j) w := by
  rcases lt_or_ge (lateLength j : ℝ) (2 ^ 40) with hs | hs
  · have hw := (hM.stable_next j).1.trans (hsmall hs)
    linarith only [visit_small j hM.base (hM.mass_le j) hw, hM.base]
  · linarith only [visit_large hM.base (hM.mass_le j) hs (hlarge hs), hM.base]

theorem Comparison.terminal {M : ℕ → ℝ} (hM : Comparison M)
    (hsmall : (lateLength j : ℝ) < 2 ^ 40 → M (j + 1) ≤ w)
    (hlarge : (2 : ℝ) ^ 40 ≤ lateLength j → 0.14 * M 1 ≤ w)
    {v : ℝ} (hv : visit j (M j) w ≤ v) : 1 / 5000 ≤ v := by
  linarith only [hM.visit_lower hsmall hlarge, hM.base, hv]

end CollatzLocal.Five.LatePrices
end

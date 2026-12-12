module

public import Level.Five.LatePricesCosts
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Propagation from the two masses at the reset

The comparison at j controls the difference between masses at j + 1
and j + 2 using the mass at j. The induction keeps the older mass
bound and the cumulative difference together.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePrices

open Finset LateSchedule

theorem reciprocal_step (j : ℕ) :
    1 / x (j + 1) ≤ 25 / 28 * (1 / x j) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (x_pos (j + 1)) (x_pos j)]
  linarith only [x_growth j]

theorem reciprocal_sum_aux (n : ℕ) :
    ∑ j ∈ range n, 1 / x j ≤ 28 / 3 * (1 - 1 / x n) := by
  induction n with
  | zero => simp [x_zero]
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih, reciprocal_step n]

theorem reciprocal_sum (n : ℕ) : ∑ j ∈ range n, 1 / x j < 9.34 := by
  linarith only [reciprocal_sum_aux n, one_div_pos.mpr (x_pos n)]

theorem reciprocal_total :
    Summable (fun j => 1 / x j) ∧ ∑' j, 1 / x j < 9.34 := by
  have hn : ∀ j, 0 ≤ 1 / x j := fun j => (one_div_pos.mpr (x_pos j)).le
  have hc : ∀ n, ∑ j ∈ range n, 1 / x j ≤ 28 / 3 := by
    intro n
    linarith only [reciprocal_sum_aux n, hn n]
  exact ⟨summable_of_sum_range_le hn hc,
    (Real.tsum_le_of_sum_range_le hn hc).trans_lt (by norm_num)⟩

/-- The three hypotheses required to propagate the late raw masses. -/
structure Comparison (M : ℕ → ℝ) : Prop where
  base : 0.14 ≤ M 1
  start : M 0 ≤ 2 * M 1
  step : ∀ j, |M (j + 2) - M (j + 1)| ≤ E j (M j)

namespace Comparison

variable {M : ℕ → ℝ} (hM : Comparison M)
include hM

private theorem drift (n : ℕ) :
    M n ≤ 2 * M 1 ∧
    |M (n + 1) - M 1| ≤ 0.0000004 * M 1 * ∑ j ∈ range n, 1 / x j := by
  induction n with
  | zero => exact ⟨hM.start, by simp⟩
  | succ n ih =>
    constructor
    · have h := mul_le_mul_of_nonneg_left (reciprocal_sum n).le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.0000004) (b_pos hM.base).le)
      linarith only [(abs_le.mp ih.2).2, h, hM.base]
    · calc
        |M (n + 2) - M 1| ≤ |M (n + 2) - M (n + 1)| + |M (n + 1) - M 1| :=
          abs_sub_le _ _ _
        _ ≤ 0.0000004 * M 1 / x n + 0.0000004 * M 1 * ∑ j ∈ range n, 1 / x j :=
          add_le_add ((hM.step n).trans (E_scaled n hM.base ih.1)) ih.2
        _ = _ := by rw [sum_range_succ]; ring

theorem mass_le (j : ℕ) : M j ≤ 2 * M 1 := (hM.drift j).1

theorem E_bound (j : ℕ) : E j (M j) ≤ 0.0000004 * M 1 / x j :=
  E_scaled j hM.base (hM.mass_le j)

theorem sum_E (n : ℕ) : ∑ j ∈ range n, E j (M j) < 0.000003736 * M 1 := by
  have hp := b_pos hM.base
  calc
    _ ≤ ∑ j ∈ range n, 0.0000004 * M 1 * (1 / x j) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_div_assoc, mul_one]
      exact hM.E_bound j
    _ = 0.0000004 * M 1 * ∑ j ∈ range n, 1 / x j := by rw [mul_sum]
    _ < 0.0000004 * M 1 * 9.34 :=
      mul_lt_mul_of_pos_left (reciprocal_sum n) (by positivity)
    _ = _ := by ring

theorem total_E :
    Summable (fun j => E j (M j)) ∧ ∑' j, E j (M j) ≤ 0.000003736 * M 1 := by
  have hn : ∀ j, 0 ≤ E j (M j) := fun j => E_nonneg _ _
  have hc : ∀ n, ∑ j ∈ range n, E j (M j) ≤ 0.000003736 * M 1 := fun n => (hM.sum_E n).le
  exact ⟨summable_of_sum_range_le hn hc, Real.tsum_le_of_sum_range_le hn hc⟩

theorem deviation (n : ℕ) : |M (n + 1) - M 1| < 0.000003736 * M 1 := by
  have hp := b_pos hM.base
  have h := mul_lt_mul_of_pos_left (reciprocal_sum n)
    (show 0 < 0.0000004 * M 1 by positivity)
  linarith only [(hM.drift n).2, h]

theorem stable {j : ℕ} (hj : 1 ≤ j) :
    0.999 * M 1 ≤ M j ∧ M j ≤ 1.001 * M 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hl, hu⟩ := abs_lt.mp (hM.deviation n)
  constructor <;> linarith only [hl, hu, hM.base]

theorem stable_next (j : ℕ) :
    0.999 * M 1 ≤ M (j + 1) ∧ M (j + 1) ≤ 1.001 * M 1 :=
  hM.stable (Nat.succ_pos j)

end Comparison

/-- The generation index is shifted by 95 only at this application. -/
noncomputable def masses (t j : ℕ) : ℝ := massAt t (95 + j)

theorem comparison_massAt {t : ℕ} (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hc : ∀ j, |massAt t (95 + j + 2) - massAt t (95 + j + 1)| ≤ E j (massAt t (95 + j))) :
    Comparison (masses t) := ⟨hb, ha, hc⟩

end CollatzLocal.Five.LatePrices
end

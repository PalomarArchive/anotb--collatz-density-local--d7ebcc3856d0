module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A single choice of duration for an entire law

The capacity benefits in this argument are already averaged over the
discarded digits. Hence all inputs in a block use the same duration,
even when their optimal translations differ.
-/

@[expose] public section
namespace FourRoute.Sweep
open Finset Real

private theorem growth (g : ℕ → ℝ)
    (hstart : ∀ i ∈ Icc 2 5, g i ≤ g 5)
    (hfail : ∀ j, 5 ≤ j → j ≤ 18 →
      16 / 3 * g j + 0.000001 < ∑ i ∈ Icc 2 (j + 1), g i)
    (k : ℕ) (hk : k ≤ 14) :
    (4 ^ k - 1 : ℝ) * 0.000001 ≤
      4 * g (5 + k) - ∑ i ∈ Icc 2 (5 + k), g i := by
  induction k with
  | zero =>
    have h := sum_le_sum hstart
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul] at h
    norm_num at h ⊢
    linarith only [h]
  | succ k ih =>
    have h := ih (by omega)
    have h' := hfail (5 + k) (by omega) (by omega)
    rw [sum_Icc_succ_top (by omega)] at h'
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), pow_succ]
    linarith only [h, h']

/-- An index among the fourteen available lengths controls both the
current cost and all the entropy increments up to the next scale. -/
theorem choose_index (g : ℕ → ℝ)
    (hstart : ∀ i ∈ Icc 2 5, g i ≤ g 5)
    (hpos : ∀ i ∈ Icc 2 19, 0 ≤ g i)
    (htop : g 19 ≤ 4 * log (19 * 166)) :
    ∃ j, 5 ≤ j ∧ j ≤ 18 ∧
      (∑ i ∈ Icc 2 (j + 1), g i) ≤ 16 / 3 * g j + 0.000001 := by
  by_contra! h
  have hgc := growth g hstart h 14 (by decide)
  have hl := log_le_log (by norm_num : (0 : ℝ) < 19 * 166)
    (by norm_num : (19 : ℝ) * 166 ≤ 2 ^ 12)
  rw [log_pow] at hl
  have hu : g 19 ≤ 48 := by
    norm_num at hl htop
    linarith only [hl, htop, log_two_lt_d9]
  have hp : 0 ≤ ∑ i ∈ Icc 2 19, g i := sum_nonneg hpos
  norm_num only [show 5 + 14 = 19 by rfl] at hgc
  linarith only [hu, hp, hgc]

/-- The cost of a whole active transition, after interpolation and
rounding down the preceding interval length. -/
theorem index_budget {G x y : ℝ} (h : x ≤ 16 / 3 * G + 0.000001)
    (h' : y ≤ 125 / 12 * x + 0.0000001) :
    y ≤ 500 / 9 * G + 0.000011 := by
  linarith only [h, h']

end FourRoute.Sweep
end

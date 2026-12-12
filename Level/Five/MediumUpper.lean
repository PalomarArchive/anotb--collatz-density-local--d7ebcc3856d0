module

public import Level.Five.MediumUpperRow
public import Level.Five.MediumTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three bounds at an intermediate cut

At the pivot, use the exponential error on the left and the stopping
price on the right. For the high tail the weight of the current depth
is bounded by the weight allowed at each count. A reverse tilt covers
the small lower tail at the first cut.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium
open Finset

theorem b_pos : 0 < b := by norm_num [b]

theorem c_nonneg (u : ℕ) : 0 ≤ c u := by
  unfold c b Swap.t
  positivity

private theorem tn : 0 ≤ Swap.t := by norm_num [Swap.t]

private theorem split_point (u k m j : ℕ) {A : ℝ} (hA : 0 ≤ A) (E : ℝ) :
    Swap.p k j * (c u * Swap.t ^ j * min 1 (A + E * 3 ^ j / 2 ^ k)) ≤
      c u * (atom k Swap.t j * A +
        (if j ≤ m then atom k (3 * Swap.t) j else 0) * (E / 2 ^ k) +
        (if m < j then atom k Swap.t j else 0)) := by
  have h := atom_nonneg k tn j
  calc
    _ = c u * (atom k Swap.t j * min 1 (A + E * 3 ^ j / 2 ^ k)) := by rw [atom]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (c_nonneg u)
      rcases le_or_gt j m with hj | hj
      · rw [ite_eq_left hj, ite_eq_right (not_lt.mpr hj)]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h).trans_eq ?_
        rw [atom, atom, mul_pow]
        ring
      rw [ite_eq_right (not_le.mpr hj), ite_eq_left hj, zero_mul, add_zero]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) h).trans
        ((mul_one _).le.trans (le_add_of_nonneg_left (mul_nonneg h hA)))

/-- A single pivot atom bounds the two sides of the minimum. -/
theorem main_le {k m : ℕ} (hm : m ≤ k) (hl : 80 * m ≤ 123 * (k - m + 1))
    (hr : 451 * (k - m) ≤ 320 * (m + 1)) (u : ℕ) {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) :
    main u k A E ≤ c u * ((81 / 80) ^ k * A +
      atom k Swap.t m * (2 * E * 3 ^ m / 2 ^ k + 8 / 3)) := by
  have hl' : 2 * (m : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) * (3 * Swap.t) := by
    have ht : 80 * (m : ℝ) ≤ 123 * ((k - m + 1 : ℕ) : ℝ) := by exact_mod_cast hl
    unfold Swap.t
    linarith only [ht]
  have hr' : 11 / 3 * ((k - m : ℕ) : ℝ) * Swap.t ≤ (11 / 3 - 1) * ((m : ℝ) + 1) := by
    have ht : 451 * ((k - m : ℕ) : ℝ) ≤ 320 * ((m : ℝ) + 1) := by exact_mod_cast hr
    unfold Swap.t
    linarith only [ht]
  have left := atom_head (by norm_num [Swap.t] : (0 : ℝ) < 3 * Swap.t) hm hl'
  have right := atom_tail_strict tn (by norm_num : (1 : ℝ) ≤ 11 / 3) hr'
  unfold main
  refine (sum_le_sum fun j _ => split_point u k m j hA E).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    atom_sum, show (1 + Swap.t) / 2 = 81 / 80 by norm_num [Swap.t]]
  apply mul_le_mul_of_nonneg_left _ (c_nonneg u)
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right left (by positivity : (0 : ℝ) ≤ E / 2 ^ k))) right).trans_eq ?_
  rw [atom, atom, mul_pow]
  ring

/-- Reprice each exhausted or nearly exhausted count before summing the tail. -/
theorem high_le {n s u : ℕ} (h4 : 4 ≤ s) (hs : s₀ u ≤ s)
    (hr : 287 * (n - start u) ≤ 200 * (start u + 1))
    {P : ℝ} (hP : P ≤ 13 / 5 * Swap.t ^ (s - 4)) :
    P * high n s ≤ 364 / 41 * atom n Swap.t (start u) := by
  have hr' : 7 / 2 * ((n - start u : ℕ) : ℝ) * Swap.t ≤
      (7 / 2 - 1) * ((start u : ℝ) + 1) := by
    have ht : 287 * ((n - start u : ℕ) : ℝ) ≤ 200 * ((start u : ℝ) + 1) := by
      exact_mod_cast hr
    unfold Swap.t
    linarith only [ht]
  have htail := atom_tail tn (by norm_num : (1 : ℝ) ≤ 7 / 2) hr'
  calc
    _ ≤ 104 / 41 * ∑ x ∈ range (n + 1), if start u ≤ x then atom n Swap.t x else 0 := by
      rw [high, mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : s ≤ x + 3
      · have hstart : start u ≤ x := by unfold start; omega
        have hpoint : P ≤ 104 / 41 * Swap.t ^ x := by
          refine hP.trans ?_
          calc
            _ = 104 / 41 * Swap.t ^ (s - 4 + 1) := by rw [pow_succ]; unfold Swap.t; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num [Swap.t]) (by omega)) (by norm_num)
        rw [ite_eq_left hx, mul_one, ite_eq_left hstart, atom]
        refine (mul_le_mul_of_nonneg_right hpoint (by unfold Swap.p; positivity :
          0 ≤ Swap.p n x)).trans_eq ?_
        ring
      rw [ite_eq_right hx, mul_zero, mul_zero]
      apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 104 / 41)
      split_ifs
      · exact atom_nonneg n tn x
      exact le_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left htail (by norm_num :
      (0 : ℝ) ≤ 104 / 41)).trans_eq (by ring)

/-- The lower-tail majorant remains valid when the lower cutoff is zero. -/
theorem low_le (u k : ℕ) :
    low u k ≤ (2 * b) ^ d u * (3 / 4 : ℝ) ^ k := by
  calc
    _ ≤ b ^ d u * (2 ^ d u * ∑ j ∈ range (k + 1), atom k (1 / 2) j) := by
      rw [low]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg b_pos.le _)
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [atom, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by unfold Swap.p; positivity)
      split_ifs with hj
      · rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hj.le
      positivity
    _ = _ := by
      rw [atom_sum, show (1 + 1 / 2) / 2 = (3 / 4 : ℝ) by norm_num, mul_pow]
      ring

end CollatzLocal.Five.Medium
end

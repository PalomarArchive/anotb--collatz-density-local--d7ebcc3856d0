module

public import Level.Five.SwapPriceScale
public import Level.Five.SwapPriceReplay
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The short-skip scalar inequality

The continuation and stopping prices decrease as the available depth
increases. Thus the exact integer check at the least depth s₀ suffices
for every larger admissible depth.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset

theorem one_le_R (d : ℕ) : 1 ≤ R d := by
  unfold R
  split_ifs <;> norm_num

theorem R_antitone : Antitone R := by
  intro a b hab
  unfold R
  split_ifs <;> first | omega | norm_num

theorem sign_le_one {m l : ℕ} (hm : 0 < m) (hl : l ≤ m) :
    |1 - 2 * (l : ℝ) / m| ≤ 1 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  refine abs_le.mpr ⟨le_sub_comm.mpr ?_, sub_le_self _ (by positivity)⟩
  rw [show (1 : ℝ) - -1 = 2 by norm_num, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num)

theorem A_antitone {m : ℕ} (hm : 0 < m) : Antitone (A m) := by
  intro a b hab
  unfold A
  apply sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ (by unfold p t; positivity)
  by_cases h : 4 ≤ b - l
  · rw [ite_eq_left h]
    split_ifs
    · exact le_rfl
    · exact (sign_le_one hm (Nat.le_of_lt_succ (mem_range.mp hl))).trans (one_le_R _)
  · rw [ite_eq_right h, ite_eq_right (show ¬ 4 ≤ a - l by omega)]
    exact R_antitone (Nat.sub_le_sub_right hab _)

theorem cost_antitone {m : ℕ} (hm : 0 < m) (k : ℕ) : Antitone (cost m k) := by
  intro a b hab
  unfold cost
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by unfold p t; positivity)
  have hj := Nat.sub_le_sub_right hab j
  exact min_le_min (R_antitone hj) (add_le_add (A_antitone hm hj) le_rfl)

/-- The floor in the least admissible depth records a strict length bound. -/
theorem s0_le_iff {n s : ℕ} : s0 n ≤ s ↔ 15 ≤ s ∧ 200 * n < 317 * s := by
  unfold s0
  omega

/-- The three table bounds in billionths apply to every admissible depth. -/
theorem cost_upper {n s : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 165) (hs : s0 n ≤ s) :
    cost (suffix n) (n - suffix n) s ≤ (upper n : ℝ) / 1000000000 := by
  have hm := lt_of_lt_of_le (by decide : 0 < 2) (suffix_bounds hlo).1
  exact (cost_antitone hm _ hs).trans (of_integer hm (replay n hlo (by omega)))

theorem cost_lt {n s : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 165) (hs : s0 n ≤ s) :
    cost (suffix n) (n - suffix n) s < 1 := by
  refine (cost_upper hlo hhi hs).trans_lt ?_
  unfold upper
  split_ifs <;> norm_num

/-- The scalar check in terms of the first cut k and suffix length m. -/
theorem scalar {m k s : ℕ} (hlo : 2 ≤ k + m) (hhi : k + m ≤ 165)
    (hm : m = suffix (k + m)) (hs : s0 (k + m) ≤ s) : cost m k s < 1 := by
  have h := cost_lt hlo hhi hs
  rw [← hm, Nat.add_sub_cancel] at h
  exact h

end CollatzLocal.Five.Swap
end

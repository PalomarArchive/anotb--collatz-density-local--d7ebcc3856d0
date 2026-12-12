module

public import Level.Five.SwapWordMoment

/-!
# The mean absolute exchange error on binary words

Positions are numbered from zero. The exchange at the final position is
the identity. The sum over positions satisfies the recursion for movement.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzPosDens.Level.FixedTime

def exchange : ℕ → BWord → BWord
  | _, [] => []
  | 0, b :: w => if w = [] then [b] else w.getLastD b :: (w.dropLast ++ [b])
  | i + 1, b :: w => b :: exchange i w

theorem exchange_ends (b c : Bool) (w : BWord) :
    exchange 0 (b :: (w ++ [c])) = c :: (w ++ [b]) := by
  simp [exchange]

theorem exchange_preserves (i : ℕ) (w : BWord) :
    (exchange i w).length = w.length ∧ ones (exchange i w) = ones w ∧
      exchange i (exchange i w) = w := by
  induction w generalizing i with
  | nil => simp [exchange]
  | cons b w ih =>
    cases i with
    | zero =>
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, c, rfl⟩
      · simp [exchange]
      · rw [exchange_ends, exchange_ends]
        cases b <;> cases c <;> simp [ones]
    | succ i =>
      obtain ⟨hl, hd, he⟩ := ih i
      have hc (v : BWord) : ones (b :: v) = ones v + if b then 1 else 0 := by
        cases b <;> simp [ones]
      simp [exchange, hl, he, hc, hd]

theorem movement_eq (w : BWord) :
    movement w = ∑ i ∈ range w.length, |(boff w : ℝ) - boff (exchange i w)| := by
  induction w with
  | nil => simp [movement]
  | cons b w ih =>
    have h : edge b w = |(boff (b :: w) : ℝ) - boff (exchange 0 (b :: w))| := by
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, c, rfl⟩
      · simp [edge_nil, exchange]
      · rw [exchange_ends, edge_change]
    rw [movement, List.length_cons, sum_range_succ', h, ih, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [exchange, cons_change]

/-- Fair mass times the tilt, averaged over the exchanged position. -/
theorem mean_change {m : ℕ} (hm : 0 < m) :
    (∑ w ∈ allWords m, t ^ ones w *
      ∑ i ∈ range m, |(boff w : ℝ) - boff (exchange i w)|) / 2 ^ m / m ≤
    ((m : ℝ) - 1) / 16 * (163 / 160) ^ m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have he : ∑ w ∈ allWords m, t ^ ones w *
      ∑ i ∈ range m, |(boff w : ℝ) - boff (exchange i w)| = movementSum m := by
    unfold movementSum
    apply sum_congr rfl
    intro w hw
    rw [movement_eq, mem_allWords.mp hw]
  rw [he]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (movementSum_le m)
    (by positivity : (0 : ℝ) ≤ 2 ^ m)) hp.le).trans_eq ?_
  rw [show (163 / 160 : ℝ) = G / 2 by norm_num [G], div_pow]
  field_simp

end CollatzLocal.Five.Swap
end

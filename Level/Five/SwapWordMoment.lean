module

public import Level.Five.SwapWord

/-!
# Tilted mean movement under exchanges with the final bit

We keep the original weight t to the number of ones and divide by the fair
word count at the end. The slope sum of one bit is 163/80. An endpoint
exchange contributes only in the two orders of a mixed pair.
-/

@[expose] public section

namespace CollatzLocal.Five.Swap

open Finset CollatzPosDens.Level.FixedTime

theorem t_pos : 0 < t := by norm_num [t]

noncomputable def G : ℝ := 163 / 80

theorem G_pos : 0 < G := by norm_num [G]

theorem tilt_mass (n : ℕ) :
    (∑ w ∈ allWords n, t ^ ones w) = (1 + t) ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [sum_cons_words, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro w _
    rw [show ones (true :: w) = ones w + 1 by simp [ones],
      show ones (false :: w) = ones w by simp [ones], pow_succ]
    ring

noncomputable def gapSum (n : ℕ) : ℝ :=
  ∑ w ∈ allWords n, t ^ ones w * gap w

theorem gapSum_succ (n : ℕ) :
    gapSum (n + 1) = G * gapSum n + (1 + t) ^ (n + 1) / 4 := by
  rw [gapSum, sum_cons_words, gapSum, mul_sum, pow_succ, ← tilt_mass, sum_mul,
    sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [gap_cons, gap_cons, show ones (true :: w) = ones w + 1 by simp [ones],
    show ones (false :: w) = ones w by simp [ones], pow_succ]
  norm_num [slope, t, G]
  ring

theorem gapSum_le (n : ℕ) : gapSum n ≤ ((n : ℝ) + 1) / 4 * G ^ n := by
  induction n with
  | zero => simp [gapSum, allWords, gap_nil]
  | succ n ih =>
    rw [gapSum_succ]
    have he : (1 + t) ^ (n + 1) ≤ G ^ (n + 1) :=
      pow_le_pow_left₀ (by norm_num [t]) (by norm_num [t, G]) _
    refine (add_le_add (mul_le_mul_of_nonneg_left ih G_pos.le)
      (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 4))).trans_eq ?_
    rw [pow_succ, Nat.cast_succ]
    ring

noncomputable def edgeSum (n : ℕ) : ℝ :=
  ∑ v ∈ allWords n,
    (t ^ ones (true :: v) * edge true v + t ^ ones (false :: v) * edge false v)

/-- Pair each middle word with both choices of the final bit. -/
theorem edgeSum_succ (n : ℕ) : edgeSum (n + 1) = 2 * t * gapSum n := by
  rw [edgeSum, sum_snoc_words, gapSum, mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [edge_snoc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
    add_zero]
  rw [show ones (false :: (w ++ [true])) = ones w + 1 by simp [ones],
    show ones (true :: (w ++ [false])) = ones w + 1 by simp [ones], pow_succ]
  ring

noncomputable def movementSum (n : ℕ) : ℝ :=
  ∑ v ∈ allWords n, t ^ ones v * movement v

theorem movementSum_succ (n : ℕ) :
    movementSum (n + 1) = G * movementSum n + edgeSum n := by
  rw [movementSum, sum_cons_words, movementSum, edgeSum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [movement, movement, show ones (true :: w) = ones w + 1 by simp [ones],
    show ones (false :: w) = ones w by simp [ones], pow_succ]
  norm_num [slope, t, G]
  ring

theorem movementSum_le (n : ℕ) :
    movementSum n ≤ (n : ℝ) * (n - 1) / 16 * G ^ n := by
  induction n with
  | zero => simp [movementSum, allWords, movement]
  | succ n ih =>
    rw [movementSum_succ]
    cases n with
    | zero => simp [movementSum, allWords, movement, edgeSum, edge_nil]
    | succ n =>
      rw [edgeSum_succ]
      refine (add_le_add (mul_le_mul_of_nonneg_left ih G_pos.le)
        (mul_le_mul_of_nonneg_left (gapSum_le n)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) t_pos.le))).trans ?_
      push_cast
      rw [pow_succ G (n + 1), pow_succ G n]
      have h : 4 * t ≤ G ^ 2 := by norm_num [G, t]
      have hp : 0 ≤ ((n : ℝ) + 1) * G ^ n := mul_nonneg (by positivity) (pow_nonneg G_pos.le _)
      linarith only [mul_le_mul_of_nonneg_right h hp]

/-- Fair-word mean, averaged over the choice of position and charged
at the Lipschitz constant of the phase. -/
theorem movement_price {m : ℕ} (hm : 0 < m) (j k : ℕ) :
    (22 / 7 * 3 ^ j / 2 ^ k) * movementSum m / m / 2 ^ m ≤ B m * 3 ^ j / 2 ^ k := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (movementSum_le m)
      (by positivity : (0 : ℝ) ≤ 22 / 7 * 3 ^ j / 2 ^ k)) hp.le)
        (by positivity : (0 : ℝ) ≤ 2 ^ m)).trans_eq ?_
  rw [B, show (163 / 160 : ℝ) = G / 2 by norm_num [G], div_pow]
  field_simp
  ring

end CollatzLocal.Five.Swap
end

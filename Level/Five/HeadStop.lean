module

public import Level.Five.HeadStopDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stopping the multiplier on a finite binary tree

For a prefix of weight x and offset y, the two fair children preserve
both x and the mean of

    4 δ y + x (log (3 B / 2) - log x).

At the first crossing of B the weight is between B and 3 B / 2.
Replacing the two quantities there by B and zero respectively can only
decrease the mean. This gives the cost of discarded heads and the
unnormalized offset moment of retained heads.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

private theorem weight_pos (w : BWord) : (0 : ℝ) < bwt w := by
  exact_mod_cast bwt_pos w

private theorem weight_false (w : BWord) :
    (bwt (w ++ [false]) : ℝ) = (bwt w : ℝ) * (1 / 2) := by
  rw [bwt_append]
  norm_num [bwt, ones]

private theorem weight_true (w : BWord) :
    (bwt (w ++ [true]) : ℝ) = (bwt w : ℝ) * (3 / 2) := by
  rw [bwt_append]
  norm_num [bwt, ones]

private theorem child_le {B : ℝ} {w : BWord} (hw : HeadSafe B w) (a : Bool) :
    (bwt (w ++ [a]) : ℝ) ≤ 3 / 2 * B := by
  cases a
  · rw [weight_false]
    linarith only [hw.weight_lt, weight_pos w]
  · rw [weight_true]
    linarith only [hw.weight_lt]

/-- Iterate a one-step mean inequality through H more fair bits. -/
private theorem sum_tree_le (f : BWord → ℝ)
    (hf : ∀ w, f (w ++ [true]) + f (w ++ [false]) ≤ 2 * f w)
    (H : ℕ) (w : BWord) :
    (∑ z ∈ allWords H, f (w ++ z)) ≤ 2 ^ H * f w := by
  induction H generalizing w with
  | zero => simp [allWords]
  | succ H ih =>
    have hi : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q he
      simp only [List.cons.injEq] at he
      exact Prod.ext he.1 he.2
    rw [allWords, sum_image (fun _ _ _ _ he => hi he), sum_product, Fintype.sum_bool]
    have h := add_le_add (ih (w ++ [true])) (ih (w ++ [false]))
    simp only [List.append_assoc, List.singleton_append] at h
    refine h.trans ?_
    rw [← mul_add, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf w) (by positivity)

open Classical in
/-- A constant payment on discarded paths suffices if it is bounded by
the potential throughout the first-crossing interval. -/
private theorem stopped_sum (H : ℕ) {B : ℝ} (hB : 1 ≤ B) (F : BWord → ℝ) (c : ℝ)
    (hstep : ∀ w, F (w ++ [true]) + F (w ++ [false]) = 2 * F w)
    (hcross : ∀ w, B ≤ (bwt w : ℝ) → (bwt w : ℝ) ≤ 3 / 2 * B → c ≤ F w) :
    (∑ w ∈ allWords H, if HeadSafe B w then F w else c) ≤ 2 ^ H * F [] := by
  let g (w : BWord) := if HeadSafe B w then F w else c
  have hchild (w : BWord) (hw : HeadSafe B w) (a : Bool) :
      g (w ++ [a]) ≤ F (w ++ [a]) := by
    unfold g
    split
    · exact le_rfl
    · rename_i hn
      exact hcross _ (le_of_not_gt fun h => hn (headSafe_snoc.mpr ⟨hw, h⟩)) (child_le hw a)
  have hg (w : BWord) : g (w ++ [true]) + g (w ++ [false]) ≤ 2 * g w := by
    by_cases hw : HeadSafe B w
    · have he : g w = F w := ite_eq_left hw
      rw [he, ← hstep]
      exact add_le_add (hchild w hw true) (hchild w hw false)
    · simp [g, headSafe_snoc, hw, two_mul]
  have hroot : g [] ≤ F [] := by
    unfold g
    split
    · exact le_rfl
    · rename_i hn
      refine hcross [] (by simpa [headSafe_nil] using hn) ?_
      rw [bwt_nil, Rat.cast_one]
      linarith only [hB]
  have h := sum_tree_le g hg H []
  simp only [List.nil_append] at h
  exact h.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

/-- Fair mass lost by the multiplier test, including equality at the barrier. -/
theorem head_omitted_le (H : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    1 - bmass (safeHeads B H) ≤ 1 / B := by
  classical
  have h := stopped_sum H hB (fun w => (bwt w : ℝ)) B (by
    intro w
    rw [weight_true, weight_false]
    ring) (fun _ hlo _ => hlo)
  rw [bwt_nil, Rat.cast_one, mul_one] at h
  have hraw : (2 : ℝ) ^ H * B - (safeHeads B H).card * B ≤ 2 ^ H := by
    calc
      _ = ∑ w ∈ allWords H, (B - if HeadSafe B w then B else 0) := by
        rw [sum_sub_distrib, ← sum_filter]
        simp [safeHeads, card_allWords]
      _ ≤ _ := by
        refine le_trans (sum_le_sum fun w _ => ?_) h
        by_cases hw : HeadSafe B w
        · simpa [hw] using (weight_pos w).le
        · simp [hw]
  have he : bmass (safeHeads B H) = (safeHeads B H).card / (2 : ℝ) ^ H := by
    rw [bmass, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w hw => ?_
    rw [(mem_safeHeads.mp hw).1]
  rw [he, show 1 - (safeHeads B H).card / (2 : ℝ) ^ H =
      (2 ^ H - (safeHeads B H).card) / (2 : ℝ) ^ H by rw [sub_div, div_self (by positivity)],
    div_le_div_iff₀ (by positivity) (by linarith only [hB] : 0 < B)]
  linarith only [hraw]

/-- Mean log increment under the multiplier tilt. -/
noncomputable def headDrift : ℝ := 3 / 4 * Real.log 3 - Real.log 2

theorem headDrift_lower : 0.1308 < headDrift := by
  unfold headDrift
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

private theorem drift_pos : 0 < headDrift := lt_trans (by norm_num) headDrift_lower

private noncomputable def potential (B : ℝ) (w : BWord) : ℝ :=
  4 * headDrift * (boff w : ℝ) +
    (bwt w : ℝ) * (Real.log (3 / 2 * B) - Real.log (bwt w : ℝ))

private theorem potential_step (B : ℝ) (w : BWord) :
    potential B (w ++ [true]) + potential B (w ++ [false]) = 2 * potential B w := by
  have ht : (boff (w ++ [true]) : ℝ) = (boff w : ℝ) + (bwt w : ℝ) * (1 / 2) := by
    rw [boff_append]
    norm_num [boff]
  have hf : (boff (w ++ [false]) : ℝ) = (boff w : ℝ) := by
    rw [boff_append]
    norm_num [boff]
  unfold potential headDrift
  rw [ht, hf, weight_true, weight_false,
    Real.log_mul (weight_pos w).ne' (by norm_num : (3 / 2 : ℝ) ≠ 0),
    Real.log_mul (weight_pos w).ne' (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  ring

private theorem potential_ge {B : ℝ} {w : BWord} (hw : (bwt w : ℝ) ≤ 3 / 2 * B) :
    4 * headDrift * (boff w : ℝ) ≤ potential B w :=
  le_add_of_nonneg_right (mul_nonneg (weight_pos w).le
    (sub_nonneg.mpr (Real.log_le_log (weight_pos w) hw)))

/-- The expectation uses the original fair mass of each retained word. -/
theorem head_offset_le (H : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    (∑ w ∈ safeHeads B H, (boff w : ℝ)) / 2 ^ H ≤
      Real.log (3 / 2 * B) / (4 * (3 / 4 * Real.log 3 - Real.log 2)) := by
  classical
  have h := stopped_sum H hB (potential B) 0 (potential_step B) (by
    intro w _ hw
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) drift_pos.le)
      (by exact_mod_cast boff_nonneg w : (0 : ℝ) ≤ boff w)) (potential_ge hw))
  rw [show potential B [] = Real.log (3 / 2 * B) by simp [potential, boff]] at h
  have hden : 0 < 4 * headDrift := mul_pos (by norm_num) drift_pos
  change _ ≤ Real.log (3 / 2 * B) / (4 * headDrift)
  rw [div_le_div_iff₀ (by positivity) hden, mul_comm _ ((2 : ℝ) ^ H),
    mul_comm _ (4 * headDrift), mul_sum, safeHeads, sum_filter]
  refine le_trans (sum_le_sum fun w _ => ?_) h
  by_cases hw : HeadSafe B w
  · rw [ite_eq_left hw, ite_eq_left hw]
    exact potential_ge (by linarith only [hw.weight_lt, hB])
  · simp [hw]

/-- Additional restrictions on the head, such as a count window, can only
decrease the nonnegative unnormalized moment. -/
theorem head_offset_le_of_subset {H : ℕ} {B : ℝ} {V : Finset BWord} (hB : 1 ≤ B)
    (hV : V ⊆ safeHeads B H) :
    (∑ w ∈ V, (boff w : ℝ)) / 2 ^ H ≤
      Real.log (3 / 2 * B) / (4 * (3 / 4 * Real.log 3 - Real.log 2)) := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (head_offset_le H hB)
  exact sum_le_sum_of_subset_of_nonneg hV fun w _ _ => by exact_mod_cast boff_nonneg w

/-- The normalization appearing after the count and residue classes are summed. -/
theorem head_offset_scaled_le {H : ℕ} {B : ℝ} {V : Finset BWord} (hB : 1 ≤ B)
    (hV : V ⊆ safeHeads B H) :
    1 + 2 * ((∑ w ∈ V, (boff w : ℝ)) / 2 ^ H) ≤
      1 + Real.log (3 / 2 * B) / (2 * (3 / 4 * Real.log 3 - Real.log 2)) := by
  have h := head_offset_le_of_subset hB hV
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  change 2 * (Real.log (3 / 2 * B) / (4 * headDrift)) = Real.log (3 / 2 * B) / (2 * headDrift)
  rw [← mul_div_assoc, show 4 * headDrift = 2 * (2 * headDrift) by ring,
    mul_div_mul_left _ _ (by norm_num)]

theorem head_omitted_dyadic_le (H c : ℕ) :
    1 - bmass (safeHeads ((2 : ℝ) ^ c) H) ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact head_omitted_le H (one_le_pow₀ (by norm_num))

/-- Rounding the logarithmic bound in the early-generation schedule. -/
theorem head_dyadic_constant (c : ℕ) :
    1 + Real.log (3 / 2 * (2 : ℝ) ^ c) / (2 * (3 / 4 * Real.log 3 - Real.log 2)) ≤
      (6716 + 7000 * (c : ℝ)) / 2616 := by
  have hlog : Real.log (3 / 2 * (2 : ℝ) ^ c) ≤ 0.41 + 0.7 * c := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    have h2 : Real.log 2 ≤ 0.7 := by linarith only [Real.log_two_lt_d9]
    linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c)]
  have hden : (0.2616 : ℝ) ≤ 2 * headDrift := by linarith only [headDrift_lower]
  have h := div_le_div₀ (by positivity) hlog (by norm_num : (0 : ℝ) < 0.2616) hden
  refine le_trans (add_le_add_right h 1) ?_
  rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
  linarith only

theorem head_offset_dyadic_le {H c : ℕ} {V : Finset BWord}
    (hV : V ⊆ safeHeads ((2 : ℝ) ^ c) H) :
    1 + 2 * ((∑ w ∈ V, (boff w : ℝ)) / 2 ^ H) ≤ (6716 + 7000 * (c : ℝ)) / 2616 :=
  (head_offset_scaled_le (one_le_pow₀ (by norm_num)) hV).trans (head_dyadic_constant c)

/-- The square barrier in the later bands gives a logarithmic bound. -/
theorem head_square_constant {n : ℝ} (hn : 8 ≤ n) :
    1 + Real.log (3 / 2 * n ^ 2) / (2 * (3 / 4 * Real.log 3 - Real.log 2)) ≤
      9 * Real.log n := by
  have hn0 : 0 < n := by linarith only [hn]
  have hl : 2 ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hn
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_gt_d9]
  have hlog : Real.log (3 / 2 * n ^ 2) ≤ 0.41 + 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hden : (0.2616 : ℝ) ≤ 2 * headDrift := by linarith only [headDrift_lower]
  have h := div_le_div₀ (by linarith only [hl]) hlog (by norm_num : (0 : ℝ) < 0.2616) hden
  refine le_trans (add_le_add_right h 1) ?_
  rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
  linarith only [hl]

theorem head_offset_square_le {H : ℕ} {n : ℝ} {V : Finset BWord} (hn : 8 ≤ n)
    (hV : V ⊆ safeHeads (n ^ 2) H) :
    1 + 2 * ((∑ w ∈ V, (boff w : ℝ)) / 2 ^ H) ≤ 9 * Real.log n :=
  (head_offset_scaled_le (one_le_pow₀ (by linarith only [hn])) hV).trans (head_square_constant hn)

end CollatzLocal.Five
end

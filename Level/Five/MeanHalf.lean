module

public import Level.Five.KrawPhaseWord
public import Level.Five.LateMomentDefs

/-!
# One-sided means for fair binary continuations

The centered count has mean zero and second moment L/4. Its positive
and negative parts therefore each have mean at most √L/4. A prescribed
prefix adds at most its own deviation before normalization and clipping.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

private noncomputable def halfDelta (L : ℕ) (w : BWord) : ℝ :=
  (ones w : ℝ) - (L : ℝ) / 2

private theorem halfDelta_false (L : ℕ) (w : BWord) :
    halfDelta (L + 1) (false :: w) = halfDelta L w - 1 / 2 := by
  simp [halfDelta, ones]
  ring

private theorem halfDelta_true (L : ℕ) (w : BWord) :
    halfDelta (L + 1) (true :: w) = halfDelta L w + 1 / 2 := by
  simp [halfDelta, ones]
  ring

private theorem halfDelta_sum (L : ℕ) :
    ∑ w ∈ allWords L, halfDelta L w = 0 := by
  induction L with
  | zero => simp [allWords, halfDelta]
  | succ L ih =>
    calc
      _ = 2 * ∑ w ∈ allWords L, halfDelta L w := by
        rw [Kraw.sum_words_cons, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [halfDelta_false, halfDelta_true]
        ring
      _ = 0 := by rw [ih, mul_zero]

private theorem halfDelta_sq (L : ℕ) :
    ∑ w ∈ allWords L, halfDelta L w ^ 2 = (2 : ℝ) ^ L * L / 4 := by
  induction L with
  | zero => simp [allWords, halfDelta]
  | succ L ih =>
    calc
      _ = 2 * (∑ w ∈ allWords L, halfDelta L w ^ 2) +
          ∑ _w ∈ allWords L, (1 : ℝ) / 2 := by
        rw [Kraw.sum_words_cons, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [halfDelta_false, halfDelta_true]
        ring
      _ = _ := by
        rw [ih, sum_const, nsmul_eq_mul, card_allWords, pow_succ (2 : ℝ) L]
        push_cast
        ring

private theorem mean_part {L : ℕ} (f : BWord → ℝ) (hz : ∑ w ∈ allWords L, f w = 0)
    (hs : ∑ w ∈ allWords L, f w ^ 2 = (2 : ℝ) ^ L * L / 4) :
    ∑ w ∈ allWords L, max (f w) 0 ≤ 2 ^ L * Real.sqrt L / 4 := by
  have ha : ∑ w ∈ allWords L, |f w| ≤ 2 ^ L * Real.sqrt L / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hc := sum_mul_sq_le_sq_mul_sq (allWords L) (fun w => |f w|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, card_allWords,
      Nat.cast_pow, Nat.cast_ofNat, hs] at hc
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hc.trans_eq (by ring)
  have he : 2 * (∑ w ∈ allWords L, max (f w) 0) =
      (∑ w ∈ allWords L, |f w|) + ∑ w ∈ allWords L, f w := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rcases le_total 0 (f w) with h | h
    · rw [max_eq_left h, abs_of_nonneg h, two_mul]
    · rw [max_eq_right h, abs_of_nonpos h, mul_zero, neg_add_cancel]
  linarith only [he, hz, ha]

theorem mean_positive (L : ℕ) :
    ∑ w ∈ allWords L, max ((ones w : ℝ) - (L : ℝ) / 2) 0 ≤ 2 ^ L * Real.sqrt L / 4 :=
  mean_part (halfDelta L) (halfDelta_sum L) (halfDelta_sq L)

theorem mean_negative (L : ℕ) :
    ∑ w ∈ allWords L, max ((L : ℝ) / 2 - (ones w : ℝ)) 0 ≤ 2 ^ L * Real.sqrt L / 4 := by
  have he (w : BWord) : (L : ℝ) / 2 - (ones w : ℝ) = -halfDelta L w := by
    rw [halfDelta, neg_sub]
  simp_rw [he]
  refine mean_part (fun w => -halfDelta L w) ?_ ?_
  · rw [sum_neg_distrib, halfDelta_sum, neg_zero]
  · simp only [neg_sq, halfDelta_sq]

variable {S V H d : ℕ}

private theorem shifted_part (hS : 0 < S) (f g : BWord → ℝ)
    (hm : ∑ w ∈ allWords (V - H), max (f w) 0 ≤
      2 ^ (V - H) * Real.sqrt ((V - H : ℕ) : ℝ) / 4)
    (hg : ∀ w, g w ≤ Real.sqrt S / 32 + f w) :
    ∑ w ∈ allWords (V - H), min 7 (max (g w) 0 / Real.sqrt S) ≤
      2 ^ (V - H) * (1 / 32 + Real.sqrt V / (4 * Real.sqrt S)) := by
  have hs : 0 < Real.sqrt (S : ℝ) := by positivity
  have hv : Real.sqrt ((V - H : ℕ) : ℝ) ≤ Real.sqrt V :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))
  calc
    _ ≤ ∑ w ∈ allWords (V - H), (Real.sqrt S / 32 + max (f w) 0) / Real.sqrt S := by
      refine sum_le_sum fun w _ => (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (max_le ((hg w).trans (add_le_add le_rfl (le_max_left _ _)))
          (add_nonneg (by positivity) (le_max_right _ _))) hs.le)
    _ = (2 ^ (V - H) * (Real.sqrt S / 32) +
        ∑ w ∈ allWords (V - H), max (f w) 0) / Real.sqrt S := by
      rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, card_allWords,
        Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 ^ (V - H) * (Real.sqrt S / 32) +
        2 ^ (V - H) * Real.sqrt V / 4) / Real.sqrt S :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (hm.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
          (by norm_num)))) hs.le
    _ = _ := by field_simp

/-- Charge the fixed prefix once before averaging the positive marker. -/
theorem mean_positive_shift (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 32) (hS : 0 < S) :
    ∑ w ∈ allWords (V - H), LateMoment.positive S V (d + ones w) ≤
      2 ^ (V - H) * (1 / 32 + Real.sqrt V / (4 * Real.sqrt S)) := by
  refine shifted_part (V := V) (H := H) hS
    (fun w => (ones w : ℝ) - ((V - H : ℕ) : ℝ) / 2)
    (fun w => ((d + ones w : ℕ) : ℝ) - (V : ℝ) / 2) (mean_positive (V - H)) ?_
  intro w
  rw [Nat.cast_add, Nat.cast_sub hH]
  linarith only [(abs_le.mp hd).2]

/-- Charge the fixed prefix once before averaging the negative marker. -/
theorem mean_negative_shift (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 32) (hS : 0 < S) :
    ∑ w ∈ allWords (V - H), LateMoment.negative S V (d + ones w) ≤
      2 ^ (V - H) * (1 / 32 + Real.sqrt V / (4 * Real.sqrt S)) := by
  refine shifted_part (V := V) (H := H) hS
    (fun w => ((V - H : ℕ) : ℝ) / 2 - (ones w : ℝ))
    (fun w => (V : ℝ) / 2 - ((d + ones w : ℕ) : ℝ)) (mean_negative (V - H)) ?_
  intro w
  rw [Nat.cast_add, Nat.cast_sub hH]
  linarith only [(abs_le.mp hd).1]

end CollatzLocal.Five
end

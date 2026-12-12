module

public import Level.Five.MarkedStreamFuture

/-!
# Real tests of a count moment

For a marker which vanishes below the conductor, the count at a chosen
bit length is determined, whenever needed, by the stopping time and
the unused bits. A bounded real marker thus pays its supremum once in
the Fourier estimate.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

/-- Once the required count has been reached, any further count comes
entirely from the suffix after that stopping time. -/
theorem count_at_stop {d : ℕ} {w : BWord} (hw : d ≤ ones w) (B : ℕ) :
    (stop d w ≤ B ∧ ones (w.take B) =
      d + ones ((w.drop (stop d w)).take (B - stop d w))) ∨
    (B < stop d w ∧ ones (w.take B) < d) := by
  induction w generalizing d B with
  | nil =>
    have hd : d = 0 := by simpa using hw
    simp [hd, stop]
  | cons b w ih =>
    cases d with
    | zero => simp [stop]
    | succ d =>
      cases B with
      | zero => cases b <;> simp [stop]
      | succ B =>
        cases b with
        | false =>
          have ho : d + 1 ≤ ones w := by simpa [ones] using hw
          simpa [stop, ones, Nat.one_add] using ih ho B
        | true =>
          have ho : d ≤ ones w := by simpa [ones] using hw
          simpa [stop, ones, Nat.one_add, Nat.succ_add] using ih ho B

/-- A real test may depend on the total and on all later bits. -/
theorem shiftedStream_real_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H L : ℕ) (hξ : IsUnit ξ) {C : ℝ} (hC : 0 < C)
    {g : ℕ → BWord → ℝ} (hg : ∀ n v, |g n v| ≤ C) :
    ‖((2 : ℂ) ^ L)⁻¹ * futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H))
      (fun n v => (g n v : ℂ))‖ ^ 2 ≤
      C ^ 2 * ((0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ)) := by
  let u (n : ℕ) (v : BWord) : ℂ := (g n v : ℂ) / C
  have hu : ∀ n v, ‖u n v‖ ≤ 1 := by
    intro n v
    unfold u
    rw [norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hg _ _
  have he : futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H)) (fun n v => (g n v : ℂ)) =
      (C : ℂ) * futureSum (a - d) L (3 ^ d * (ξ * 2⁻¹ ^ H)) u := by
    rw [futureSum, futureSum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_left_comm (C : ℂ)]
    unfold u
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC.ne')]
  rw [he, mul_left_comm _ (C : ℂ), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hC, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (shiftedStream_future_sq hs H L hξ (futureMean_bounded L hu)) (sq_nonneg _)

/-- A threshold at or above conductor depth is covered by taking
`F j = if v ≤ j then 1 else 0` with `a ≤ v`. The intermediate
horizon `B` for the count need not equal the full horizon `L`. -/
theorem shiftedStream_count_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H L B : ℕ) (hξ : IsUnit ξ) {C : ℝ} (hC : 0 < C)
    {F : ℕ → ℝ} (hF : ∀ j, |F j| ≤ C) (hzero : ∀ j < a, F j = 0) :
    ‖((2 : ℂ) ^ L)⁻¹ * (∑ v ∈ allWords L with a - d ≤ ones v,
      fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) *
        (F (d + ones (v.take B)) : ℂ))‖ ^ 2 ≤
      C ^ 2 * ((0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ)) := by
  let g (n : ℕ) (v : BWord) : ℝ := if n ≤ B then F (a + ones (v.take (B - n))) else 0
  have hg : ∀ n v, |g n v| ≤ C := by
    intro n v
    unfold g
    split
    · exact hF _
    · rw [abs_zero]
      exact hC.le
  refine le_trans (le_of_eq ?_) (shiftedStream_real_sq hs H L hξ hC hg)
  unfold futureSum
  refine congrArg (fun z : ℂ => ‖((2 : ℂ) ^ L)⁻¹ * z‖ ^ 2) ?_
  refine sum_congr rfl fun v hv => ?_
  have hw := (mem_filter.mp hv).2
  dsimp only [g]
  rcases count_at_stop hw B with ⟨hle, he⟩ | ⟨hlt, he⟩
  · rw [ite_eq_left hle, he, ← Nat.add_assoc, Nat.add_sub_of_le (by omega : d ≤ a)]
  · rw [ite_eq_right (not_le.mpr hlt), hzero _ (by omega)]

/-- At the full horizon, no condition on the marker below the conductor
is needed. All retained words have already reached the required count. -/
theorem shiftedStream_allCount_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H L : ℕ) (hξ : IsUnit ξ) {C : ℝ} (hC : 0 < C)
    {F : ℕ → ℝ} (hF : ∀ j, |F j| ≤ C) :
    ‖((2 : ℂ) ^ L)⁻¹ * (∑ v ∈ allWords L with a - d ≤ ones v,
      fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) *
        (F (d + ones v) : ℂ))‖ ^ 2 ≤
      C ^ 2 * ((0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ)) := by
  let g (_ : ℕ) (v : BWord) := F (a + ones v)
  have hg : ∀ n v, |g n v| ≤ C := fun _ _ => hF _
  refine le_trans (le_of_eq ?_) (shiftedStream_real_sq hs H L hξ hC hg)
  unfold futureSum
  refine congrArg (fun z : ℂ => ‖((2 : ℂ) ^ L)⁻¹ * z‖ ^ 2) ?_
  refine sum_congr rfl fun v hv => ?_
  have hw := (mem_filter.mp hv).2
  rcases count_at_stop hw v.length with ⟨_, he⟩ | ⟨hlt, _⟩
  · rw [List.take_length, ← List.length_drop, List.take_length] at he
    dsimp only [g]
    rw [he, ← Nat.add_assoc, Nat.add_sub_of_le (by omega : d ≤ a)]
  · exact (not_lt.mpr (stop_le_length _ _) hlt).elim

end CollatzLocal.Five.Marked
end

module

public import Level.Five.KrawErrorPhase
public import Level.Five.KrawCombine

/-!
# A fixed prefix with its original phase

Keep the whole-word real rotation inside the suffix sum. The suffix
frequency is any unit. In a cut of a single dyadic character, it is the
original unit multiplied by three to the prefix count.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime CrestCount
open Swap (rotation norm_rotation)

noncomputable def fullSuffix (M r : ℕ) (b : ZMod (2 ^ (r + 1))) (a : ℝ)
    (w : BWord) (f : ℕ → ℂ) : ℂ :=
  ((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ allWords M,
    rotation a (w ++ v) * ZMod.stdAddChar (b * (num v : ZMod (2 ^ (r + 1)))) * f (ones v)

/-- Split the full word at k without changing the real phase. -/
theorem block_eq_fullSuffix {M r : ℕ} (hM : r + 1 ≤ M) (k : ℕ)
    (b : ZMod (2 ^ (r + 1))) (a : ℝ) (f : ℕ → ℂ) :
    block (k + M) r b (rotation a) f =
      ((2 : ℂ) ^ k)⁻¹ * ∑ w ∈ allWords k,
        fullSuffix M r (b * 3 ^ ones w) a w (fun l => f (ones w + l)) := by
  have hz : ((2 ^ M : ℕ) : ZMod (2 ^ (r + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 hM)
  rw [block, sum_words_append, pow_add (2 : ℂ), mul_inv_rev]
  simp only [fullSuffix, mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v hv => ?_
  rw [ones_append, num_append, mem_allWords.mp hv, Nat.cast_add, Nat.cast_mul, hz,
    mul_zero, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc b]
  ring

theorem fullSuffix_sub_le (M r : ℕ) (b : ZMod (2 ^ (r + 1))) (a : ℝ) (w : BWord)
    (f : ℕ → ℂ) :
    ‖fullSuffix M r b a w f - rotation a w * suffixSum M r b f‖ ≤ suffixError M a w f := by
  rw [fullSuffix, suffixSum, mul_left_comm (rotation a w), ← mul_sub, mul_sum,
    ← sum_sub_distrib, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, suffixError]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_))
    (by positivity)
  rw [← mul_assoc (rotation a w), ← sub_mul, ← sub_mul, norm_mul, norm_mul,
    AddChar.norm_apply, mul_one]

private theorem suffix_scaled {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {c z : ℝ} (hc : 0 ≤ c) (hz : 1 ≤ z) (j : ℕ)
    {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → ‖f l‖ ≤ c * z ^ (j + l)) :
    ‖suffixSum M r b f‖ ≤ c * z ^ j * (L M (r + 1) * Real.sqrt (Tilt.J z ^ M)) := by
  refine (suffixSum_cost M r b (W := fun l => c * z ^ (j + l)) (fun l hl =>
    (hf l hl).trans (le_abs_self _))).trans ?_
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cost_shift hM hr hp hR hb hz j) hc)
  rw [cost, cost, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [abs_mul, abs_of_nonneg hc, mul_left_comm]

/-- The continuation price A+B·3^j/2^k in the intermediate cuts, with its initial weight. -/
theorem fullSuffix_le {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {a c z : ℝ} (ha : |a| ≤ 22 / 7) (hc : 0 ≤ c) (hz : 1 ≤ z) (w : BWord)
    {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → ‖f l‖ ≤ c * z ^ (ones w + l)) :
    ‖fullSuffix M r b a w f‖ ≤ c * z ^ ones w *
      (L M (r + 1) * Real.sqrt (Tilt.J z ^ M) + B M z * 3 ^ ones w / 2 ^ w.length) := by
  let x := rotation a w * suffixSum M r b f
  have hx : ‖x‖ ≤ c * z ^ ones w * (L M (r + 1) * Real.sqrt (Tilt.J z ^ M)) := by
    unfold x
    rw [norm_mul, norm_rotation, one_mul]
    exact suffix_scaled hM hr hp hR hb hc hz (ones w) hf
  have hy := (fullSuffix_sub_le M r b a w f).trans
    (suffixError_le ha (zero_le_one.trans hz) w hf)
  calc
    _ = ‖x + (fullSuffix M r b a w f - x)‖ := by rw [add_comm x, sub_add_cancel]
    _ ≤ _ := by rw [mul_add]; exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem indicator_bound {N : ℕ} {S : Set ℕ} {W : ℕ → ℝ} (hW : ∀ l, l ≤ N → 0 ≤ W l)
    {f : ℕ → ℂ} (hf : ∀ l, l ≤ N → l ∈ S → ‖f l‖ ≤ W l) :
    ∀ l, l ≤ N → ‖S.indicator f l‖ ≤ W l := by
  intro l hl
  by_cases h : l ∈ S
  · rw [Set.indicator_of_mem h]
    exact hf l hl h
  rw [Set.indicator_of_notMem h, norm_zero]
  exact hW l hl

/-- One may retain any subset of suffix counts. -/
theorem fullSuffix_retained {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {a c z : ℝ} (ha : |a| ≤ 22 / 7) (hc : 0 ≤ c) (hz : 1 ≤ z) (w : BWord)
    {T : Set ℕ} {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → l ∈ T → ‖f l‖ ≤ c * z ^ (ones w + l)) :
    ‖fullSuffix M r b a w (T.indicator f)‖ ≤ c * z ^ ones w *
      (L M (r + 1) * Real.sqrt (Tilt.J z ^ M) + B M z * 3 ^ ones w / 2 ^ w.length) :=
  fullSuffix_le hM hr hp hR hb ha hc hz w
    (indicator_bound (W := fun l => c * z ^ (ones w + l))
      (fun _ _ => mul_nonneg hc (pow_nonneg (zero_le_one.trans hz) _)) hf)

end CollatzLocal.Five.Kraw
end

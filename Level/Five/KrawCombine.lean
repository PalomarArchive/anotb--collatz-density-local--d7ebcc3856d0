module

public import Level.Five.KrawCombineCost

/-!
# Complex marked sums after the prefix cut

The continuation can depend on the prefix and the suffix count. A
restriction of counts is expressed by setting its mark to zero. With
one unit parameter for the whole word, the induced parameter on the
suffix is multiplied by three to the prefix count. The final inequality
separates out the cost of changing the real phase.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw
open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime CrestCount

noncomputable def suffixSum (M r : ℕ) (b : ZMod (2 ^ (r + 1))) (f : ℕ → ℂ) : ℂ :=
  ((2 : ℂ) ^ M)⁻¹ * ∑ v ∈ allWords M,
    ZMod.stdAddChar (b * (num v : ZMod (2 ^ (r + 1)))) * f (ones v)

noncomputable def markedSum (k M r : ℕ) (B : BWord → ZMod (2 ^ (r + 1)))
    (χ : BWord → ℂ) (F : BWord → ℕ → ℂ) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * ∑ w ∈ allWords k, χ w * suffixSum M r (B w) (F w)

theorem suffixSum_cost (M r : ℕ) (b : ZMod (2 ^ (r + 1))) {f : ℕ → ℂ} {W : ℕ → ℝ}
    (hf : ∀ l, l ≤ M → ‖f l‖ ≤ |W l|) :
    ‖suffixSum M r b f‖ ≤ cost M r b W := by
  rw [suffixSum, countMass_group, cost]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf l (mem_range_succ_iff.mp hl)) (norm_nonneg _)

/-- One slope, with a fixed initial count j. -/
theorem suffixSum_le {M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b) {z : ℝ} (hz : 1 ≤ z)
    (j : ℕ) {f : ℕ → ℂ} (hf : ∀ l, l ≤ M → ‖f l‖ ≤ z ^ (j + l)) :
    ‖suffixSum M r b f‖ ≤ z ^ j * (L M (r + 1) * Real.sqrt (Tilt.J z ^ M)) :=
  (suffixSum_cost M r b (W := fun l => z ^ (j + l)) (fun l hl =>
    (hf l hl).trans (le_abs_self _))).trans (cost_shift hM hr hp hR hb hz j)

theorem markedSum_cost {k M r : ℕ} (B : BWord → ZMod (2 ^ (r + 1))) {χ : BWord → ℂ}
    (hχ : ∀ w ∈ allWords k, ‖χ w‖ ≤ 1) {F : BWord → ℕ → ℂ} {W : ℕ → ℝ}
    (hF : ∀ w ∈ allWords k, ∀ l, l ≤ M → ‖F w l‖ ≤ |W (ones w + l)|) :
    ‖markedSum k M r B χ F‖ ≤ meanCost k M r B W := by
  rw [markedSum, meanCost, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_))
    (by positivity)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ w hw)).trans
    (suffixSum_cost M r (B w) (W := fun l => W (ones w + l)) (hF w hw))

/-- The finite weighted count bound with arbitrary bounded prefix phases. -/
theorem markedSum_le {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {B : BWord → ZMod (2 ^ (r + 1))}
    (hB : ∀ w ∈ allWords k, IsUnit (B w))
    {χ : BWord → ℂ} (hχ : ∀ w ∈ allWords k, ‖χ w‖ ≤ 1)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a z : ι → ℝ) (hz : ∀ x ∈ s, 1 ≤ z x)
    {W : ℕ → ℝ} (hW : ∀ n, n ≤ k + M → |W n| ≤ s.sup' hs (fun x => a x * z x ^ n))
    {F : BWord → ℕ → ℂ}
    (hF : ∀ w ∈ allWords k, ∀ l, l ≤ M → ‖F w l‖ ≤ |W (ones w + l)|) :
    ‖markedSum k M r B χ F‖ ≤
      L M (r + 1) * Real.sqrt (∑ x ∈ s, a x ^ 2 * S (z x) ^ k * Tilt.J (z x) ^ M) :=
  (markedSum_cost B hχ hF).trans (meanCost_le hM hr hp hR hB hs a z hz hW)

/-- A real-phase factor and a fixed dyadic character on the entire binary word. -/
noncomputable def block (n r : ℕ) (b : ZMod (2 ^ (r + 1))) (φ : BWord → ℂ) (f : ℕ → ℂ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ v ∈ allWords n,
    φ v * ZMod.stdAddChar (b * (num v : ZMod (2 ^ (r + 1)))) * f (ones v)

theorem block_eq {M r : ℕ} (hM : r + 1 ≤ M) (k : ℕ)
    (b : ZMod (2 ^ (r + 1))) (χ : BWord → ℂ) (f : ℕ → ℂ) :
    block (k + M) r b (fun v => χ (v.take k)) f =
      markedSum k M r (fun w => b * 3 ^ ones w) χ (fun w l => f (ones w + l)) := by
  have hz : ((2 ^ M : ℕ) : ZMod (2 ^ (r + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 hM)
  rw [block, markedSum, sum_words_append, pow_add (2 : ℂ), mul_inv_rev]
  simp only [suffixSum, mul_sum]
  refine sum_congr rfl fun w hw => sum_congr rfl fun v hv => ?_
  rw [List.take_left' (mem_allWords.mp hw), ones_append, num_append, mem_allWords.mp hv,
    Nat.cast_add, Nat.cast_mul, hz, mul_zero, zero_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc b]
  ring

/-- Equation (7) on the original words, with a phase evaluated on the first k bits. -/
theorem block_le {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {χ : BWord → ℂ} (hχ : ∀ w ∈ allWords k, ‖χ w‖ ≤ 1)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a z : ι → ℝ) (hz : ∀ x ∈ s, 1 ≤ z x)
    {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ s.sup' hs (fun x => a x * z x ^ n)) :
    ‖block (k + M) r b (fun v => χ (v.take k)) f‖ ≤
      L M (r + 1) * Real.sqrt (∑ x ∈ s, a x ^ 2 * S (z x) ^ k * Tilt.J (z x) ^ M) := by
  rw [block_eq (by omega : r + 1 ≤ M)]
  refine markedSum_le hM hr hp hR (fun w _ => hb.mul ((three_unit _).pow (ones w)))
    hχ hs a z hz (W := fun n => ‖f n‖) ?_ ?_
  · intro n hn
    exact (abs_of_nonneg (norm_nonneg _)).le.trans (hf n hn)
  · intro w _ l _
    exact le_abs_self _

/-- The fair weighted phase-change error, including exactly the chosen continuation marks. -/
noncomputable def errorCost (k M : ℕ) (φ χ : BWord → ℂ) (f : ℕ → ℂ) : ℝ :=
  ((2 : ℝ) ^ (k + M))⁻¹ * ∑ v ∈ allWords (k + M), ‖φ v - χ (v.take k)‖ * ‖f (ones v)‖

theorem block_sub_le (k M r : ℕ) (b : ZMod (2 ^ (r + 1))) (φ χ : BWord → ℂ) (f : ℕ → ℂ) :
    ‖block (k + M) r b φ f - block (k + M) r b (fun v => χ (v.take k)) f‖ ≤
      errorCost k M φ χ f := by
  rw [block, block, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, norm_pow,
    Complex.norm_ofNat, errorCost]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_))
    (by positivity)
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, AddChar.norm_apply, mul_one]

/-- The original phase costs at most the count bound plus its replacement error. -/
theorem block_with_error {k M r : ℕ} (hM : 63 ≤ M) (hr : 2 ≤ r) (hp : M < 2 ^ (r - 1))
    (hR : 3 * r < 2 * M - 3) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    (φ : BWord → ℂ) {χ : BWord → ℂ} (hχ : ∀ w ∈ allWords k, ‖χ w‖ ≤ 1)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a z : ι → ℝ) (hz : ∀ x ∈ s, 1 ≤ z x)
    {f : ℕ → ℂ} (hf : ∀ n, n ≤ k + M → ‖f n‖ ≤ s.sup' hs (fun x => a x * z x ^ n)) :
    ‖block (k + M) r b φ f‖ ≤
      L M (r + 1) * Real.sqrt (∑ x ∈ s, a x ^ 2 * S (z x) ^ k * Tilt.J (z x) ^ M) +
        errorCost k M φ χ f := by
  let Z := block (k + M) r b (fun v => χ (v.take k)) f
  calc
    _ = ‖Z + (block (k + M) r b φ f - Z)‖ := by rw [add_comm Z, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (block_le hM hr hp hR hb hχ hs a z hz hf)
      (block_sub_le k M r b φ χ f))

end CollatzLocal.Five.Kraw
end

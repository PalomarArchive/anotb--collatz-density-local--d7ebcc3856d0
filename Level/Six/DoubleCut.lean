module

public import Level.Six.Crest

/-!
# Cutting twice before taking a norm

The first k binary digits are unrestricted. In the next m digits
we group terms with exactly j ones. Only the total count in
the two pieces determines which terms enter the tail estimate.
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {s k m : ℕ} {M : ℝ}

noncomputable def overrun (s m i j : ℕ) : ℝ :=
  if 5 * s < 6 * (i + j) then ((part m j).card : ℝ) else 0

private theorem packet_bound (s m j : ℕ) (y : ResidueGroup s) :
    ‖packet s m j y‖ ≤ ((part m j).card : ℝ) := by
  rw [packet]
  exact (norm_sum_le _ _).trans_eq (by simp [AddChar.norm_apply])

private theorem charged_packet (hp : Crest s M)
    {a : ResidueGroup s} (ha : IsUnit a) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ m) :
    ‖packet s m j (3 ^ i * a) * refLawDft s (3 ^ j * (3 ^ i * a * ((2 : ResidueGroup s)⁻¹) ^ m))‖ ≤
      ‖packet s m j (3 ^ i * a)‖ * (factor (k + m) * M) + overrun s m i j := by
  have hf := mul_nonneg (factor_nn (k + m)) hp.pos.le
  rw [norm_mul, overrun]
  split
  · refine le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) hf) ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_refLawDft_le_one _ _)).trans
      (packet_bound _ _ _ _)
  · next ht =>
    have hiu : IsUnit ((2 : ResidueGroup s) ^ m * 2⁻¹ ^ m) := by
      rw [two_pow_mul_inv_two_pow]
      exact isUnit_one
    have hu := isUnit_of_mul_isUnit_right hiu
    have h := hp.continuation (Nat.add_le_add hi hj) (le_of_not_gt ht) (ha.mul hu)
    rw [add_zero, show 3 ^ j * (3 ^ i * a * ((2 : ResidueGroup s)⁻¹) ^ m) =
      3 ^ (i + j) * (a * 2⁻¹ ^ m) by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem two_cuts (hp : Crest s M) (k m : ℕ) {a : ResidueGroup s} (ha : IsUnit a) :
    ((2 : ℝ) ^ k * 2 ^ m) * ‖refLawDft s (2 ^ k * a)‖ ≤
      (∑ w ∈ allWords k, totalWeight s m (3 ^ ones w * a)) * (factor (k + m) * M) +
      ∑ w ∈ allWords k, ∑ j ∈ range (m + 1), overrun s m (ones w) j := by
  rw [mul_comm ((2 : ℝ) ^ k), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (skip _ _ _) (by positivity)).trans ?_
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have h := congrArg norm (grouped s m (3 ^ ones w * a))
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at h
  rw [h, totalWeight, sum_mul, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  exact charged_packet hp ha ((ones_le_length w).trans_eq (mem_allWords.mp hw))
    (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- At a peak a weighted cut with a strict discount is impossible. -/
theorem no_discount {a : ResidueGroup s} (ha : IsUnit a)
    (hp : Crest s ‖refLawDft s (2 ^ k * a)‖) (m : ℕ) {c d : ℝ}
    (hsum : (∑ w ∈ allWords k, totalWeight s m (3 ^ ones w * a)) ≤
      c * ((2 : ℝ) ^ k * 2 ^ m))
    (htail : (∑ w ∈ allWords k, ∑ j ∈ range (m + 1), overrun s m (ones w) j) *
      ((s : ℝ) / 2048) ^ 3 ≤ d * ((2 : ℝ) ^ k * 2 ^ m))
    (hd : c * factor (k + m) + d < 1) : False := by
  let M := ‖refLawDft s (2 ^ k * a)‖
  have hm : 0 < M := hp.pos
  let P := (2 : ℝ) ^ k * 2 ^ m
  let T := ∑ w ∈ allWords k, ∑ j ∈ range (m + 1), overrun s m (ones w) j
  have ht : 0 ≤ T := by
    refine sum_nonneg fun w _ => sum_nonneg fun j _ => ?_
    unfold overrun
    split <;> positivity
  have hsmall : T ≤ d * P * M := by
    have h₁ := le_mul_of_one_le_right ht hp.charge
    rw [← mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right htail hm.le)
  have h : P * M ≤ (c * factor (k + m) + d) * (P * M) := by
    refine (two_cuts hp k m ha).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_right hsum (mul_nonneg
      (factor_nn _) hm.le)) hsmall).trans_eq ?_
    unfold P
    ring
  have hpos : 0 < P := by unfold P; positivity
  exact (mul_lt_of_lt_one_left (mul_pos hpos hm) hd).not_ge h

end CollatzLocal.Binary
end

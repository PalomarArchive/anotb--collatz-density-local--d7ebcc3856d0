module

public import Level.Five.LateMomentDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A deterministic prefix for the middle-range markers

Choose an even prefix whose centered count window starts at the
projection depth. This prefix fits in either complete block horizon.
The lost fair mass is bounded uniformly throughout the middle range.
-/

@[expose] public section

namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule LatePrices

noncomputable def lowRadius (j : ℕ) : ℕ := ⌊Real.sqrt (lateLength j) / 32⌋₊

noncomputable def lowHead (j : ℕ) : ℕ := 2 * (kM j + lowRadius j)

noncomputable def lowHeads (j : ℕ) : Finset BWord :=
  (allWords (lowHead j)).filter fun w =>
    winLo (lowHead j) (lowRadius j) ≤ ones w ∧ ones w ≤ winHi (lowHead j) (lowRadius j)

theorem lowHeads_subset (j : ℕ) : lowHeads j ⊆ allWords (lowHead j) :=
  filter_subset _ _

theorem lowRadius_le (j : ℕ) : (lowRadius j : ℝ) ≤ Real.sqrt (lateLength j) / 32 :=
  Nat.floor_le (by positivity)

variable {j : ℕ}

theorem lowHeads_count {w : BWord} (hw : w ∈ lowHeads j) :
    kM j ≤ ones w ∧ |(ones w : ℝ) - (lowHead j : ℝ) / 2| ≤ lowRadius j := by
  obtain ⟨hl, hu⟩ := (mem_filter.mp hw).2
  unfold winLo at hl
  unfold winHi at hu
  have he : lowHead j = 2 * (kM j + lowRadius j) := rfl
  have hl' : (lowHead j : ℝ) ≤ 2 * ones w + 2 * lowRadius j := by
    exact_mod_cast (show lowHead j ≤ 2 * ones w + 2 * lowRadius j by omega)
  have hu' : 2 * (ones w : ℝ) ≤ lowHead j + 2 * (lowRadius j : ℝ) := by
    exact_mod_cast (show 2 * ones w ≤ lowHead j + 2 * lowRadius j by omega)
  exact ⟨by omega, abs_le.mpr ⟨by linarith only [hl'], by linarith only [hu']⟩⟩

private theorem Middle.sqrt_min (hj : Middle j) :
    1048576 ≤ Real.sqrt (lateLength j) :=
  (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hj.1])

theorem Middle.lowRadius_lower (hj : Middle j) :
    0.0312 * Real.sqrt (lateLength j) ≤ (lowRadius j : ℝ) := by
  have hr : Real.sqrt (lateLength j) / 32 < (lowRadius j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith only [hr, hj.sqrt_min]

theorem Middle.lowHead_bound (hj : Middle j) :
    (lowHead j : ℝ) ≤ 0.000031 * lateLength j := by
  have hk : (kM j : ℝ) < (lateLength j : ℝ) / 65536 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs : 1048576 * Real.sqrt (lateLength j) ≤ (lateLength j : ℝ) :=
    (mul_le_mul_of_nonneg_right hj.sqrt_min (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  rw [lowHead, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linarith only [hj.1, hk, hs, lowRadius_le j]

theorem Middle.lowHead_block (hj : Middle j) : lowHead j ≤ B j := by
  have h : (lowHead j : ℝ) ≤ B j := by
    linarith only [hj.lowHead_bound, (block_bounds j).1, hj.1]
  exact Nat.cast_le.mp h

theorem Middle.lowHead_joint (hj : Middle j) : lowHead j ≤ jointLength j :=
  hj.lowHead_block.trans (Nat.le_add_right _ _)

private theorem Middle.lowHead_pos (hj : Middle j) : 1 ≤ lowHead j := by
  have hr : (0 : ℝ) < lowRadius j := by linarith only [hj.lowRadius_lower, hj.sqrt_min]
  have hr' := Nat.cast_pos.mp hr
  unfold lowHead
  omega

private theorem Middle.lowHead_exponent (hj : Middle j) :
    62 * (lowHead j : ℝ) ≤ 2 * (lowRadius j : ℝ) ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) hj.lowRadius_lower 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  linarith only [h, hj.lowHead_bound, hj.1]

/-- The two-sided Hoeffding charge for the common prefix. -/
theorem Middle.lowHeads_lost (hj : Middle j) :
    bmass (allWords (lowHead j) \ lowHeads j) ≤ 1 / (2 : ℝ) ^ 80 := by
  have hpos : (0 : ℝ) < lowHead j := Nat.cast_pos.mpr hj.lowHead_pos
  have hr : 2 * lowRadius j ≤ lowHead j := by unfold lowHead; omega
  have hlog : 81 * Real.log 2 ≤ 62 := by linarith only [Real.log_two_lt_d9]
  have he : -2 * (lowRadius j : ℝ) ^ 2 / lowHead j ≤ -Real.log ((2 : ℝ) ^ 81) := by
    rw [div_le_iff₀ hpos, Real.log_pow]
    push_cast
    linarith only [hj.lowHead_exponent, mul_le_mul_of_nonneg_right hlog hpos.le]
  have hx := Real.exp_le_exp.mpr he
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hx
  rw [mass_complement (lowHeads_subset j)]
  refine (one_sub_bmass_window_le hj.lowHead_pos hr).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)

end CollatzLocal.Five.LateMoment
end

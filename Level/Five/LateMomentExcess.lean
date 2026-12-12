module

public import Level.Five.LateMomentDefs

/-!
# The two-block inequality for the excess of the parent count

The fixed allowance dominates the full count window at the first
generation of length at least 2^40. Before length 2^65, both marked
expressions on the retained blocks are below the cap seven.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule

noncomputable def root (j : ℕ) : ℝ := Real.sqrt (lateLength j)

variable {j : ℕ} {u v z : BWord}

theorem root_pos (j : ℕ) : 0 < root j :=
  Real.sqrt_pos_of_pos (length_pos j)

theorem root_upper (j : ℕ) : root (j + 1) ≤ 1.059 * root j := by
  unfold root
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (length_pos j).le, Real.sq_sqrt (length_pos (j + 1)).le]
  linarith only [(late_bounds j).2.2, length_pos j]

theorem root_lower (j : ℕ) : 1.058 * root j ≤ root (j + 1) := by
  unfold root
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (length_pos j).le, Real.sq_sqrt (length_pos (j + 1)).le]
  linarith only [growth j, length_pos j]

theorem scale_eq (hj : (lateLength j : ℝ) < 2 ^ 65) : scale j = root j := by
  have h := Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hj.le)
  rw [scale, Z, max_eq_left h, mul_one, root]

theorem excess_nonneg (j : ℕ) (u : BWord) : 0 ≤ excess j u := le_max_right _ _

theorem centered_le (hj : (lateLength j : ℝ) < 2 ^ 65) (hu : u ∈ parents j) :
    (ones u : ℝ) - (lateLength j : ℝ) / 2 ≤ 54 * root j := by
  have h := (abs_le.mp (family_count hu)).2
  rwa [scale_eq hj] at h

theorem excess_bound (hj : Middle j) (hu : u ∈ parents j) :
    0 ≤ excess j u ∧ excess j u ≤ 54 * root j := by
  refine ⟨excess_nonneg j u, max_le ?_ (mul_nonneg (by norm_num) (root_pos j).le)⟩
  exact (sub_le_self _ (show 0 ≤ allowance by unfold allowance; positivity)).trans
    (centered_le hj.2 hu)

theorem excess_zero (hj : (lateLength j : ℝ) ≤ 1.120001 * 2 ^ 40) (hu : u ∈ parents j) :
    excess j u = 0 := by
  have hh := centered_le (hj.trans_lt (by norm_num)) hu
  have hr : root j ≤ Real.sqrt (1.120001 * 2 ^ 40) := Real.sqrt_le_sqrt hj
  exact max_eq_right (sub_nonpos.mpr (hh.trans (mul_le_mul_of_nonneg_left hr (by norm_num))))

theorem retained_of_excess (hu : u ∈ parents j) (he : excess j u ≤ 6 * root j) :
    u ∈ retained j := by
  refine retained_mem.mpr ⟨hu, LateCounts.of_bound (window hu) le_rfl ?_⟩
  intro _ _
  have h := (le_max_left _ _).trans he
  change (ones u : ℝ) - (lateLength j : ℝ) / 2 ≤ allowance + 6 * root j
  linarith only [h]

theorem retained_all (hj : ¬ Middle j) : retained j = parents j := by
  refine Subset.antisymm (retained_subset j) ?_
  intro w hw
  exact retained_mem.mpr ⟨hw, window hw, fun hl hh => (hj ⟨hl, hh⟩).elim⟩

private theorem radius_local (hj : Middle j) :
    (r j : ℝ) ≤ 3.001 * root j := by
  rw [← scale_eq hj.2]
  exact radius_scale j

theorem positive_exact (hj : Middle j) (hn : Middle (j + 1))
    (hv : v ∈ block j) (hz : z ∈ block (j + 1)) :
    root j * positive (lateLength j) (jointLength j) (ones (v ++ z)) =
      max ((ones (v ++ z) : ℝ) - (jointLength j : ℝ) / 2) 0 := by
  have hh : max ((ones (v ++ z) : ℝ) - (jointLength j : ℝ) / 2) 0 ≤ 7 * root j := by
    have hv' : |(ones v : ℝ) - (B j : ℝ) / 2| ≤ r j := block_count hv
    have hz' : |(ones z : ℝ) - (B (j + 1) : ℝ) / 2| ≤ r (j + 1) := block_count hz
    refine max_le ?_ (mul_nonneg (by norm_num) (root_pos j).le)
    rw [jointLength, ones_append, Nat.cast_add (ones v), Nat.cast_add (B j)]
    linarith only [(abs_le.mp hv').2, (abs_le.mp hz').2, radius_local hj, radius_local hn,
      root_upper j, root_pos j]
  rw [positive, show Real.sqrt (lateLength j) = root j by rfl,
    min_eq_right ((div_le_iff₀ (root_pos j)).mpr hh)]
  exact mul_div_cancel₀ _ (root_pos j).ne'

theorem negative_exact (hj : Middle j) (hv : v ∈ block j) :
    root j * negative (lateLength j) (B j) (ones v) =
      max ((B j : ℝ) / 2 - (ones v : ℝ)) 0 := by
  have hh : max ((B j : ℝ) / 2 - (ones v : ℝ)) 0 ≤ 7 * root j := by
    have hv' : |(ones v : ℝ) - (B j : ℝ) / 2| ≤ r j := block_count hv
    refine max_le ?_ (mul_nonneg (by norm_num) (root_pos j).le)
    linarith only [(abs_le.mp hv').1, radius_local hj, root_pos j]
  rw [negative, show Real.sqrt (lateLength j) = root j by rfl,
    min_eq_right ((div_le_iff₀ (root_pos j)).mpr hh)]
  exact mul_div_cancel₀ _ (root_pos j).ne'

/-- Inequality (D), pointwise before summing over the valid words. -/
theorem excess_step (hj : Middle j) (hn : Middle (j + 1)) (u : BWord)
    (hv : v ∈ block j) (hz : z ∈ block (j + 1)) :
    excess (j + 1) (u ++ v) ≤ excess j u +
      root j * positive (lateLength j) (jointLength j) (ones (v ++ z)) +
      root (j + 1) * negative (lateLength (j + 1)) (B (j + 1)) (ones z) := by
  rw [positive_exact hj hn hv hz, negative_exact hn hz, excess, excess, jointLength,
    ones_append, ones_append, LateSchedule.next]
  push_cast
  generalize (ones u : ℝ) = d, (ones v : ℝ) = a, (ones z : ℝ) = c,
    (lateLength j : ℝ) = S, (B j : ℝ) = A, (B (j + 1) : ℝ) = C
  refine max_le ?_ ?_
  · linarith only [le_max_left (d - S / 2 - allowance) 0,
      le_max_left (a + c - (A + C) / 2) 0, le_max_left (C / 2 - c) 0]
  · exact add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

end CollatzLocal.Five.LateMoment
end

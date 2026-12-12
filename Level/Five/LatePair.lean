module

public import Level.Five.LateMomentDefs
public import Level.Five.CompareLoss

/-!
# Comparison with a finite reference law

To compare the next two blocks, it suffices to use the whole binary
horizon in place of an infinite geometric sequence. Below the lower
count of the next block projection costs at most its omitted mass
twice, for every later horizon.
-/

@[expose] public section
namespace CollatzLocal.Five.LatePair

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open LateSchedule LatePrices LateMoment

variable {t j k q N : ℕ} {W : Finset BWord}

theorem spaced (ht : 1 ≤ t) (hw : W ⊆ parents j)
    (hq : (q : ℝ) ≤ 0.1275 * lateLength j) : Spaced q (K j) t W := by
  refine spaced_of_counts (C := W.image ones) (S := lateLength j) ht ?_ ?_ (family_width hw)
  · intro w h
    obtain ⟨hl, _, ho⟩ := family_shape (hw h)
    exact ⟨hl, mem_image_of_mem _ h, ho⟩
  · intro d hd
    obtain ⟨w, h, rfl⟩ := mem_image.mp hd
    exact LateSchedule.pack (hw h) hq

theorem mass_le (t : ℕ) (hw : W ⊆ parents j) :
    ∑ w ∈ W, rawTerm t w ≤ masses t j :=
  sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => rawTerm_nonneg _ _)

theorem bound_test (ht : 1 ≤ t) (hw : W ⊆ parents j) (hq : (q : ℝ) ≤ 0.1275 * lateLength j)
    (hk : k ≤ q) (hn : q ≤ N) {f : ResidueGroup N → ℝ} {G R : ℝ}
    (hc : BandBound k q f (G ^ 2) R) (hg : 0 ≤ G) :
    |weigh t W (detail k q f)| ≤ √(K j * masses t j) * G + K j * R := by
  refine (hc.test hk hn (spaced ht hw hq) (K_pos j).le).trans ?_
  apply add_le_add_left
  have hK := (K_pos j).le
  rw [Real.sqrt_mul hK, Real.sqrt_sq hg, Real.sqrt_mul hK,
    mul_right_comm (Real.sqrt (K j)) G]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mass_le t hw)) (Real.sqrt_nonneg _)) hg

theorem hi_le_Q (j : ℕ) : hi j ≤ Q j := Nat.le_add_right _ _
theorem Q_le (j : ℕ) : Q j ≤ jointLength j :=
  Nat.add_le_add (high_le_block _) (high_le_block _)

theorem B_le (j : ℕ) : B j ≤ lateLength j := by
  have := length_eq j
  have := (late_bounds j).1
  omega

theorem joint_le (j : ℕ) : jointLength j ≤ lateLength j := by
  have he : (jointLength j : ℝ) ≤ lateLength j := by
    rw [jointLength, Nat.cast_add]
    linarith only [joint_length j, length_pos j]
  exact_mod_cast he

theorem hi_max (j : ℕ) : (hi j : ℝ) ≤ 0.1275 * lateLength j :=
  (Nat.cast_le.mpr (hi_le_Q j)).trans (joint_high j)

theorem first_size (j : ℕ) : 1585 * hi j ≤ 1000 * B j := by
  have h : 1585 * (hi j : ℝ) ≤ 1000 * B j := by linarith only [first_fits j]
  exact_mod_cast h

theorem joint_size (j : ℕ) : 1585 * Q j ≤ 1000 * jointLength j := by
  have h : 1585 * (Q j : ℝ) ≤ 1000 * jointLength j := by
    rw [jointLength, Nat.cast_add (B j) (B (j + 1))]
    linarith only [joint_fits j]
  exact_mod_cast h

theorem first_floor (j : ℕ) : 2 ^ 20 ≤ kA j := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  linarith only [length_min j]

theorem min_first (j : ℕ) : kA j ≤ hi j := (ceil_le_low j).trans (low_le_high j)
theorem min_two (j : ℕ) : kA j ≤ Q j := (min_first j).trans (hi_le_Q j)

theorem min_T (j : ℕ) : kT j ≤ kA j := by
  apply Nat.ceil_mono
  linarith only [length_pos j]

theorem min_M (j : ℕ) : kM j ≤ kA j := by
  apply Nat.ceil_mono
  linarith only [length_pos j]

theorem marked_floor (hm : Middle j) : 2 ^ 20 ≤ kM j := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  linarith only [hm.1]

theorem first_subset (j : ℕ) : block j ⊆ allWords (B j) := block_subset _ _

theorem both_subset (j : ℕ) : both j ⊆ allWords (jointLength j) :=
  concat_words (first_subset _) (first_subset _)

theorem first_count (j : ℕ) : ∀ w ∈ block j, ones w ≤ hi j := block_counts _ _ le_rfl
theorem both_count (j : ℕ) : ∀ w ∈ both j, ones w ≤ Q j :=
  concat_counts (first_count _) (first_count _)

theorem count_lower (hk : k ≤ kA j) : ∀ w ∈ block j, k ≤ ones w :=
  fun _ hw => (hk.trans (ceil_le_low j)).trans (Sched.mem_blk.mp hw).2.1

end CollatzLocal.Five.LatePair
end

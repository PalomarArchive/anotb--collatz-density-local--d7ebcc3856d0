module

public import Level.Five.LateScheduleScale
import Level.FixedTime.Rows

/-!
# Support and packing for the actual late families

The count before the reset uses the cumulative entry radius. Each
subsequent block costs at most the increase of the new count bound.
-/

@[expose] public section
namespace CollatzLocal.Five.LateSchedule

open Finset CollatzPosDens.Level.FixedTime

variable {i j q : ℕ} {w v : BWord}

theorem block_count {σ : Sched} (hv : v ∈ σ.blk i) :
    |(ones v : ℝ) - (σ.B i : ℝ) / 2| ≤ σ.r i := by
  obtain ⟨_, hl, hu⟩ := Sched.mem_blk.mp hv
  unfold Sched.dminB winLo at hl
  unfold Sched.dmaxB winHi at hu
  have ha : σ.B i ≤ 2 * ones v + 2 * σ.r i := by omega
  have hb : 2 * ones v ≤ σ.B i + 2 * σ.r i := by omega
  have ha' : (σ.B i : ℝ) ≤ 2 * ones v + 2 * (σ.r i : ℝ) := by exact_mod_cast ha
  have hb' : 2 * (ones v : ℝ) ≤ σ.B i + 2 * (σ.r i : ℝ) := by exact_mod_cast hb
  exact abs_le.mpr ⟨by linarith only [ha'], by linarith only [hb']⟩

private theorem count_aux {σ : Sched} (hw : w ∈ σ.fam i) :
    |(ones w : ℝ) - (σ.S i : ℝ) / 2| ≤ sumUpTo σ.r i := by
  induction i generalizing w with
  | zero =>
    change w ∈ σ.F0 at hw
    have h := block_count (σ := σ) (i := 0) (v := w) (mem_filter.mp hw).1
    simpa only [Sched.S, sumUpTo, zero_add, sum_range_one] using h
  | succ i ih =>
    simp only [Sched.fam, mem_image, mem_product] at hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hw
    change u ∈ σ.fam i at hu
    change v ∈ σ.blk (i + 1) at hv
    obtain ⟨h₁, h₂⟩ := abs_le.mp (ih hu)
    obtain ⟨h₃, h₄⟩ := abs_le.mp (block_count hv)
    have hS : σ.S (i + 1) = σ.S i + σ.B (i + 1) := by
      simp only [Sched.S, sumUpTo, sum_range_succ (n := i + 1)]
    have hr : sumUpTo σ.r (i + 1) = sumUpTo σ.r i + σ.r (i + 1) := by
      simp only [sumUpTo, sum_range_succ (n := i + 1)]
    rw [ones_append, hS, hr]
    push_cast
    exact abs_le.mpr ⟨by linarith only [h₁, h₃], by linarith only [h₂, h₄]⟩

theorem early_radius (hi : i ≤ 95) : sumUpTo row5.r i = Entry.R i := by
  induction i with
  | zero =>
    simp only [sumUpTo, zero_add, sum_range_one]
    rfl
  | succ i ih =>
    have h : i ≤ 95 := by omega
    rw [sumUpTo, sum_range_succ (n := i + 1), ← sumUpTo, ih h, row5_radius h, Entry.R_next]

theorem early_count (hi : i ≤ 95) (hw : w ∈ row5.fam i) :
    |(ones w : ℝ) - (Entry.S i : ℝ) / 2| ≤ Entry.R i := by
  have h := count_aux hw
  rwa [early_radius hi, row5_length] at h

theorem cumulative_radius (j : ℕ) : (sumUpTo row5.r (95 + j) : ℝ) ≤ 54 * scale j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, early_radius le_rfl]
    refine Entry.reset_real.2.2.trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_Z 0)) (by norm_num)
  | succ j ih =>
    have hr : sumUpTo row5.r (95 + (j + 1)) = sumUpTo row5.r (95 + j) + r j := by
      rw [← Nat.add_assoc, sumUpTo, sum_range_succ (n := 95 + j + 1)]
      rfl
    rw [hr, Nat.cast_add]
    linarith only [ih, scale_step j]

theorem family_length (hw : w ∈ row5.fam (95 + j)) : w.length = lateLength j :=
  (Sched.fam_length hw).trans (row5_length _)

theorem family_split (hw : w ∈ row5.fam (95 + (j + 1))) :
    ∃ u ∈ row5.fam (95 + j), ∃ v ∈ row5.blk (95 + j + 1), w = u ++ v := by
  rw [← Nat.add_assoc, Sched.fam] at hw
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hw
  exact ⟨u, (mem_product.mp huv).1, v, (mem_product.mp huv).2, rfl⟩

theorem family_count (hw : w ∈ row5.fam (95 + j)) :
    |(ones w : ℝ) - (lateLength j : ℝ) / 2| ≤ 54 * scale j := by
  have h := count_aux hw
  rw [row5_length] at h
  exact h.trans (cumulative_radius j)

theorem window (hw : w ∈ row5.fam (95 + j)) :
    |(ones w : ℝ) - (lateLength j : ℝ) / 2| ≤
      54 * Real.sqrt (lateLength j) * max 1 (Real.sqrt ((lateLength j : ℝ) / 2^65)) := by
  rw [mul_assoc]
  exact family_count hw

theorem relative_count (hw : w ∈ row5.fam (95 + j)) :
    (ones w : ℝ) / lateLength j ≤ 0.5 + 54 / Real.sqrt (2^31) := by
  rw [div_le_iff₀ (length_pos j)]
  have h := (abs_le.mp (family_count hw)).2
  have he : (0.5 + 54 / Real.sqrt (2^31)) * (lateLength j : ℝ) =
      (lateLength j : ℝ) / 2 + 54 * ((lateLength j : ℝ) / Real.sqrt (2^31)) := by ring
  rw [he]
  linarith only [h, scale_le j]

theorem count_upper (hw : w ∈ row5.fam (95 + j)) :
    (ones w : ℝ) ≤ 0.5012 * lateLength j := by
  linarith only [(abs_le.mp (family_count hw)).2, scale_linear j, length_pos j]

theorem packing (hw : w ∈ row5.fam (95 + j)) (hq : (q : ℝ) ≤ 0.1275 * lateLength j) :
    1.585 * ((ones w : ℝ) + q) ≤ (lateLength j : ℝ) - 40 := by
  linarith only [count_upper hw, hq, length_min j]

theorem packing_joint (hw : w ∈ row5.fam (95 + j)) :
    1.585 * ((ones w : ℝ) + Q j) ≤ (lateLength j : ℝ) - 40 :=
  packing hw (joint_high j)

theorem packing_first (hw : w ∈ row5.fam (95 + j)) :
    1.585 * ((ones w : ℝ) + hi j) ≤ (lateLength j : ℝ) - 40 :=
  packing hw (by linarith only [count_high j, length_pos j])

theorem packing_pow (hw : w ∈ row5.fam (95 + j)) (hq : (q : ℝ) ≤ 0.1275 * lateLength j) :
    3 ^ (ones w + q) * 2 ^ 40 ≤ 2 ^ lateLength j := by
  apply three_pow_mul_le_of
  rw [Nat.cast_add]
  have h := mul_le_mul_of_nonneg_left L3_lt.le (show 0 ≤ (ones w : ℝ) + q by positivity)
  linarith only [packing hw hq, h]

end CollatzLocal.Five.LateSchedule
end

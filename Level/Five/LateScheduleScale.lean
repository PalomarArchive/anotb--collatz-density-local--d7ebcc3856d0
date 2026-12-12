module

public import Level.Five.LateScheduleBlocks

/-!
# A common scale for the post-reset count windows

For the first 450 blocks the square of the radius factor is at most
four. By that point the length exceeds 2^65 and its geometric growth
dominates the remaining linear increase of the factor.
-/

@[expose] public section
namespace CollatzLocal.Five.LateSchedule

noncomputable def Z (j : ℕ) : ℝ := max 1 (Real.sqrt ((lateLength j : ℝ) / 2^65))
noncomputable def scale (j : ℕ) : ℝ := Real.sqrt (lateLength j) * Z j

theorem one_le_Z (j : ℕ) : 1 ≤ Z j := le_max_left _ _

theorem Z_pos (j : ℕ) : 0 < Z j := zero_lt_one.trans_le (one_le_Z j)

theorem scale_pos (j : ℕ) : 0 < scale j :=
  mul_pos (Real.sqrt_pos_of_pos (length_pos j)) (Z_pos j)

theorem Z_mono : Monotone Z := by
  intro i j hij
  have hs : (lateLength i : ℝ) ≤ lateLength j := Nat.cast_le.mpr
    ((strictMono_nat_of_lt_succ (fun k => (late_bounds k).2.1)).monotone hij)
  exact max_le_max le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs (by positivity)))

theorem scale_min (j : ℕ) : 46000 ≤ scale j := by
  have hr : 46000 ≤ Real.sqrt (lateLength j) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (length_pos j).le]
    exact le_trans (by norm_num) (length_min j)
  exact hr.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_Z j))

theorem scale_growth (j : ℕ) : 1.058 * scale j ≤ scale (j+1) := by
  have h : 1.058 * Real.sqrt (lateLength j) ≤ Real.sqrt (lateLength (j+1)) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (length_pos j).le, Real.sq_sqrt (length_pos (j+1)).le]
    linarith only [growth j, length_pos j]
  rw [scale, scale, ← mul_assoc]
  exact mul_le_mul h (Z_mono (Nat.le_succ j)) (Z_pos j).le (Real.sqrt_nonneg _)

theorem scale_le (j : ℕ) :
    scale j ≤ (lateLength j : ℝ) / Real.sqrt (2^31) := by
  have hs := (length_pos j).le
  unfold scale Z
  rcases le_total (Real.sqrt ((lateLength j : ℝ) / 2^65)) 1 with h | h
  · rw [max_eq_left h, mul_one, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (length_min j))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hs)
  · rw [max_eq_right h, Real.sqrt_div hs, ← mul_div_assoc, Real.mul_self_sqrt hs]
    exact div_le_div_of_nonneg_left hs (by positivity) (Real.sqrt_le_sqrt (by norm_num))

theorem scale_linear (j : ℕ) : 46000 * scale j ≤ lateLength j := by
  have hr : (46000 : ℝ) ≤ Real.sqrt (2^31) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have h := (le_div_iff₀ (by positivity)).mp (scale_le j)
  rw [mul_comm] at h
  exact (mul_le_mul_of_nonneg_right hr (scale_pos j).le).trans h

private theorem lower_geometric (j : ℕ) :
    (1.12 : ℝ)^j * 2^31 ≤ lateLength j := by
  induction j with
  | zero => simpa using length_min 0
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (growth j)

theorem length_450 : (2 : ℝ)^65 ≤ lateLength 450 := by
  have ht : (2 : ℝ) ≤ 1.12 ^ 10 := by norm_num
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 45
  rw [← pow_mul] at hp
  apply le_trans _ (lower_geometric 450)
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 2^31))

private theorem large_index (j : ℕ) :
    (2 : ℝ)^65 * (150 + ((450 + j : ℕ) : ℝ)) ≤ 600 * lateLength (450+j) := by
  induction j with
  | zero =>
    push_cast
    linarith only [length_450]
  | succ j ih =>
    rw [← Nat.add_assoc]
    have h := growth (450+j)
    push_cast at ih h ⊢
    linarith only [ih, h, Nat.cast_nonneg (α := ℝ) j]

theorem index_le (j : ℕ) : (150 : ℝ) + j ≤ 600 * (Z j)^2 := by
  rcases le_total j 450 with hj | hj
  · have hj' : (j : ℝ) ≤ 450 := by exact_mod_cast hj
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_Z j) 2
    linarith only [hj', hp]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hr : Real.sqrt ((lateLength (450+i) : ℝ) / 2^65) ≤ Z (450+i) := le_max_right _ _
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rw [Real.sq_sqrt (by positivity)] at h
    linarith only [h, large_index i]

theorem radius_scale (j : ℕ) : (r j : ℝ) ≤ 3.001 * scale j := by
  have h : (r j : ℝ) - 1 ≤ 3 * scale j := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (scale_pos j).le)
    rw [mul_pow, scale, mul_pow, Real.sq_sqrt (length_pos j).le]
    linarith only [(radius_sq j).1,
      mul_le_mul_of_nonneg_left (index_le j) (length_pos j).le]
  linarith only [h, scale_min j]

theorem scale_step (j : ℕ) :
    54 * scale j + r j ≤ 54 * scale (j+1) := by
  linarith only [radius_scale j, scale_growth j, scale_pos j]

end CollatzLocal.Five.LateSchedule
end

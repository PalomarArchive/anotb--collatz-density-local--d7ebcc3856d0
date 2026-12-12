module

public import Level.Five.EstimateBridge

/-!
# The post-reset block and its rounding

The first appended block has schedule index 96. Its radius is still
read from the early table, where it agrees with the new formula at zero.
-/

@[expose] public section
namespace CollatzLocal.Five.LateSchedule

open CollatzPosDens.Level.FixedTime

noncomputable abbrev B (j : ℕ) := row5.B (95 + j + 1)
noncomputable abbrev r (j : ℕ) := row5.r (95 + j + 1)
noncomputable abbrev lo (j : ℕ) := row5.dminB (95 + j + 1)
noncomputable abbrev hi (j : ℕ) := row5.dmaxB (95 + j + 1)
noncomputable abbrev Q (j : ℕ) := hi j + hi (j + 1)

theorem length_min (j : ℕ) : (2 : ℝ)^31 ≤ lateLength j := by
  exact_mod_cast (late_bounds j).1

theorem length_pos (j : ℕ) : (0 : ℝ) < lateLength j :=
  lt_of_lt_of_le (by positivity) (length_min j)

theorem next (j : ℕ) : lateLength (j + 1) = lateLength j + B j := by
  unfold lateLength
  rw [← Nat.add_assoc, Entry.S_next]
  rfl

theorem length_eq (j : ℕ) : B j = (120 * lateLength j + 999) / 1000 :=
  Nat.add_left_cancel ((next j).symm.trans (late_next j))

theorem block_bounds (j : ℕ) :
    0.12 * lateLength j ≤ (B j : ℝ) ∧ (B j : ℝ) ≤ 0.120001 * lateLength j := by
  have h := (late_bounds j).1
  have ha : 120 * lateLength j ≤ 1000 * B j := by rw [length_eq]; omega
  have hb : 1000000 * B j ≤ 120001 * lateLength j := by rw [length_eq]; omega
  have ha' : 120 * (lateLength j : ℝ) ≤ 1000 * B j := by exact_mod_cast ha
  have hb' : 1000000 * (B j : ℝ) ≤ 120001 * lateLength j := by exact_mod_cast hb
  constructor <;> linarith only [ha', hb']

theorem growth (j : ℕ) : 1.12 * lateLength j ≤ (lateLength (j + 1) : ℝ) := by
  rw [next, Nat.cast_add]
  linarith only [(block_bounds j).1]

theorem block_pos (j : ℕ) : 1 ≤ B j := by
  have h := (late_bounds j).1
  rw [length_eq]
  omega

theorem radius_eq (j : ℕ) :
    r j = Nat.sqrt ((9 * lateLength j * (150 + j) - 1) / 600) + 1 := by
  cases j with
  | zero =>
    change row5.r (95 + 1) = Nat.sqrt ((9 * Entry.S 95 * (150 + 0) - 1) / 600) + 1
    rw [row5_radius (by omega), Entry.reset.2.2.2.2, Entry.endpoint.1]
    exact Entry.Root.nat (by decide +kernel) (by decide +kernel)
  | succ j =>
    simp only [r, row5, prefixRadius, lateLength, ite_eq_right (show ¬95 + (j+1) ≤ 95 by omega),
      Nat.add_sub_cancel_left]

private theorem root_eq {a : ℕ} (ha : 0 < a) :
    Entry.Root a 600 (Nat.sqrt ((a - 1) / 600) + 1) := by
  have h := Nat.eq_sqrt'.mp (rfl : Nat.sqrt ((a - 1) / 600) = _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 600), Nat.div_lt_iff_lt_mul (by decide : 0 < 600)] at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, Nat.mul_comm]
    omega
  · rw [Nat.mul_comm]
    omega

theorem radius_root (j : ℕ) : Entry.Root (9 * lateLength j * (150 + j)) 600 (r j) := by
  rw [radius_eq]
  have hp : 0 < lateLength j := lt_of_lt_of_le (by decide) (late_bounds j).1
  exact root_eq (by positivity)

theorem radius_sq (j : ℕ) :
    600 * ((r j : ℝ) - 1)^2 < 9 * (lateLength j : ℝ) * (150 + j) ∧
    9 * (lateLength j : ℝ) * (150 + j) ≤ 600 * (r j : ℝ)^2 := by
  obtain ⟨hw, hl, hu⟩ := radius_root j
  constructor
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hw]
    exact_mod_cast hl
  · exact_mod_cast hu

private theorem index_bound (j : ℕ) :
    (2 : ℝ)^31 * (150 + j) ≤ 150 * lateLength j := by
  induction j with
  | zero =>
    push_cast
    linarith only [length_min 0]
  | succ j ih =>
    push_cast
    linarith only [ih, length_min j, growth j]

theorem radius_relative (j : ℕ) : (r j : ℝ) ≤ 0.000033 * lateLength j := by
  have he := mul_le_mul_of_nonneg_left (index_bound j) (length_pos j).le
  have hr : (r j : ℝ) - 1 ≤ 0.0000329 * lateLength j := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he, (radius_sq j).1, sq_nonneg (lateLength j : ℝ)]
  linarith only [hr, length_min j]

theorem twice_radius (j : ℕ) : 2 * r j ≤ B j := by
  have h : 2 * (r j : ℝ) ≤ B j := by
    linarith only [radius_relative j, (block_bounds j).1, length_pos j]
  exact_mod_cast h

theorem count_low (j : ℕ) : 0.059 * lateLength j < (lo j : ℝ) := by
  have h : B j ≤ 2 * lo j + 2 * r j := by
    change B j ≤ 2 * ((B j + 1 - 2 * r j) / 2) + 2 * r j
    omega
  have hc : (B j : ℝ) ≤ 2 * lo j + 2 * r j := by exact_mod_cast h
  linarith only [hc, radius_relative j, (block_bounds j).1, length_pos j]

theorem ceil_le_low (j : ℕ) : ⌈0.059 * (lateLength j : ℝ)⌉₊ ≤ lo j :=
  Nat.ceil_le.mpr (count_low j).le

theorem low_le_high (j : ℕ) : lo j ≤ hi j := by
  have h := (radius_root j).1
  change (B j + 1 - 2 * r j) / 2 ≤ (B j + 2 * r j) / 2
  omega

theorem high_le_block (j : ℕ) : hi j ≤ B j := by
  have h := twice_radius j
  change (B j + 2 * r j) / 2 ≤ B j
  omega

theorem count_high (j : ℕ) : (hi j : ℝ) ≤ 0.060034 * lateLength j := by
  have h : 2 * hi j ≤ B j + 2 * r j := by
    change 2 * ((B j + 2 * r j) / 2) ≤ B j + 2 * r j
    omega
  have hc : 2 * (hi j : ℝ) ≤ B j + 2 * r j := by exact_mod_cast h
  linarith only [hc, radius_relative j, (block_bounds j).2, length_pos j]

theorem joint_high (j : ℕ) : (Q j : ℝ) ≤ 0.1275 * lateLength j := by
  rw [Q, Nat.cast_add]
  linarith only [count_high j, count_high (j+1), (late_bounds j).2.2, length_pos j]

theorem first_fits (j : ℕ) : 1.585 * (hi j : ℝ) ≤ B j := by
  linarith only [count_high j, (block_bounds j).1, length_pos j]

theorem joint_fits (j : ℕ) : 1.585 * (Q j : ℝ) ≤ B j + (B (j+1) : ℝ) := by
  rw [Q, Nat.cast_add]
  linarith only [first_fits j, first_fits (j+1)]

theorem joint_length (j : ℕ) :
    (B j : ℝ) + B (j+1) ≤ 0.25441 * lateLength j := by
  linarith only [(block_bounds j).2, (block_bounds (j+1)).2, (late_bounds j).2.2, length_pos j]

theorem head_first (j : ℕ) : ⌈1.585 * (hi j : ℝ)⌉₊ ≤ B j :=
  Nat.ceil_le.mpr (first_fits j)

theorem head_joint (j : ℕ) : ⌈1.585 * (Q j : ℝ)⌉₊ ≤ B j + B (j+1) := by
  rw [Nat.ceil_le]
  exact (joint_fits j).trans_eq (Nat.cast_add (B j) (B (j+1))).symm

end CollatzLocal.Five.LateSchedule
end

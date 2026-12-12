module

public import Level.Five.LateScheduleCounts
public import Level.Five.LateScheduleTail
import Level.Five.EarlyPack

/-!
# Late prefix families for the precision 99652 route

The initial offset is certified on the 95th generation. Every new
block consumes at most half the current geometric offset reserve.
-/

@[expose] public section
namespace CollatzLocal.Five.LateSchedule

open Finset CollatzPosDens.Level.FixedTime

variable {j q : ℕ} {u v w : BWord}

private theorem index_margin (j : ℕ) :
    31 + (j : ℝ) ≤ 0.01 * lateLength j := by
  induction j with
  | zero =>
    push_cast
    linarith only [length_min 0]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [ih, growth j, length_min j]

theorem offset_step (hu : u ∈ row5.fam (95 + j)) (hv : v ∈ row5.blk (95 + j + 1)) :
    (boff (u ++ v) : ℝ) ≤ (boff u : ℝ) + 1 / 2 ^ (31 + j) := by
  have hvl : v.length = B j := (Sched.mem_blk.mp hv).1
  apply offset_increment
  rw [family_length hu, hvl]
  have h : 1585 * ((ones u : ℝ) + B j) + 1000 * (31 + (j : ℝ)) ≤
      1000 * ((lateLength j : ℝ) + B j) := by
    linarith only [count_upper hu, index_margin j, (block_bounds j).2, length_pos j]
  exact_mod_cast h

private theorem offset_aux (j : ℕ) :
    ∀ w ∈ row5.fam (95 + j),
      (boff w : ℝ) ≤ 0.7501 + 1 / 2 ^ 30 - 1 / 2 ^ (30 + j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, add_sub_cancel_right]
    exact fun w => Early.offset (j := 95) (w := w) le_rfl
  | succ j ih =>
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := family_split hw
    have h : (1 : ℝ) / 2 ^ (30 + j) = 2 * (1 / 2 ^ (31 + j)) := by
      rw [show 31 + j = (30 + j) + 1 by omega, pow_succ]
      field_simp
    rw [show 30 + (j + 1) = 31 + j by omega]
    linarith only [ih u hu, offset_step hu hv, h]

theorem offset (hw : w ∈ row5.fam (95 + j)) : (boff w : ℝ) ≤ 0.7502 := by
  have hp : (0 : ℝ) ≤ 1 / 2 ^ (30 + j) := by positivity
  linarith only [offset_aux j w hw, hp]

theorem pack (hw : w ∈ row5.fam (95 + j)) (hq : (q : ℝ) ≤ 0.1275 * lateLength j) :
    (3 : ℝ) ^ (q + ones w) / 2 ^ lateLength j ≤ 1 / 2 ^ 40 := by
  rw [Nat.add_comm q, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast packing_pow hw hq

theorem family_shape (hw : w ∈ row5.fam (95 + j)) :
    w.length = lateLength j ∧
    |(ones w : ℝ) - (lateLength j : ℝ) / 2| ≤
      54 * Real.sqrt (lateLength j) * max 1 (Real.sqrt ((lateLength j : ℝ) / 2^65)) ∧
    (boff w : ℝ) ≤ 0.7502 :=
  ⟨family_length hw, window hw, offset hw⟩

/-- A cardinality bound for any set of counts in the late window. -/
theorem count_card {D : Finset ℕ}
    (hD : ∀ d ∈ D, |(d : ℝ) - (lateLength j : ℝ) / 2| ≤ 54 * scale j) :
    (D.card : ℝ) ≤ 108 * scale j + 1 := by
  rcases D.eq_empty_or_nonempty with he | h
  · rw [he, card_empty, Nat.cast_zero]
    linarith only [scale_pos j]
  have hl := (abs_le.mp (hD _ (D.min'_mem h))).1
  have hu := (abs_le.mp (hD _ (D.max'_mem h))).2
  have hs : D ⊆ Icc (D.min' h) (D.max' h) := fun d hd =>
    mem_Icc.mpr ⟨D.min'_le d hd, D.le_max' d hd⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hm := D.min'_le _ (D.max'_mem h)
  have he : D.card + D.min' h ≤ D.max' h + 1 := by omega
  have he' : (D.card : ℝ) + D.min' h ≤ (D.max' h : ℝ) + 1 := by exact_mod_cast he
  linarith only [hl, hu, he']

theorem family_width {V : Finset BWord} (hV : V ⊆ row5.fam (95 + j)) :
    0.751 * ((V.image ones).card : ℝ) ≤ 84 * scale j := by
  have hc : ((V.image ones).card : ℝ) ≤ 108 * scale j + 1 := by
    apply count_card
    intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    exact family_count (hV hu)
  linarith only [hc, scale_min j]

end CollatzLocal.Five.LateSchedule
end

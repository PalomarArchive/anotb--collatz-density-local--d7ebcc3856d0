module

public import Level.Five.VisitLowRise
public import Level.Five.CompareBits
public import Level.Five.VisitTail

/-!
# A lower comparison at the common low precision

Every word outside the two endpoint tails has a first shortfall.
The nonnegative visit sum counts all candidate shortfalls, so it
dominates this cover even when several candidates occur on a path.
Replacing each candidate by a true final bit costs exactly half of
its projected mass.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {S : ℕ} {ℓ : ℝ}

private theorem cover_sum (V : Finset BWord) (I : Finset ℕ)
    (A B : BWord → Prop) (C : ℕ → BWord → Prop)
    [DecidablePred A] [DecidablePred B] [∀ d, DecidablePred (C d)]
    (hc : ∀ w, A w ∨ B w ∨ ∃ d ∈ I, C d w)
    (f : BWord → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ w ∈ V, f w) ≤
      (∑ w ∈ V.filter A, f w) + (∑ w ∈ V.filter B, f w) +
        ∑ d ∈ I, ∑ w ∈ V.filter (C d), f w := by
  simp only [sum_filter]
  rw [sum_comm (s := I), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have ha : 0 ≤ if A w then f w else 0 := by split <;> first | exact hf w | exact le_rfl
  have hb : 0 ≤ if B w then f w else 0 := by split <;> first | exact hf w | exact le_rfl
  have hd (d : ℕ) (_ : d ∈ I) : 0 ≤ if C d w then f w else 0 := by
    split <;> first | exact hf w | exact le_rfl
  have hs := sum_nonneg hd
  rcases hc w with h | h | ⟨d, hdi, h⟩
  · rw [ite_eq_left h]
    linarith only [hb, hs]
  · rw [ite_eq_left h]
    linarith only [ha, hs]
  · have hle := single_le_sum hd hdi
    rw [ite_eq_left h] at hle
    linarith only [ha, hb, hle]

noncomputable def visitMissLeft (S : ℕ) (ℓ : ℝ) : Finset BWord :=
  (allWords S).filter (fun w => ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S)

noncomputable def visitMissRight (S : ℕ) (ℓ : ℝ) : Finset BWord :=
  (allWords S).filter (fun w => lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1)))

/-- Each tail is charged half of its fair mass. -/
noncomputable def visitLowError (S : ℕ) (ℓ : ℝ) (y : ResidueGroup S) : ℝ :=
  (proj (lateK S) (groupMass S (visitMissLeft S ℓ)) y +
    proj (lateK S) (groupMass S (visitMissRight S ℓ)) y) / 2

theorem visitLowError_nonneg (S : ℕ) (ℓ : ℝ) (y : ResidueGroup S) :
    0 ≤ visitLowError S ℓ y :=
  div_nonneg (add_nonneg (proj_nonneg _ (groupMass_nonneg _) y)
    (proj_nonneg _ (groupMass_nonneg _) y)) (by norm_num)

theorem visitLowError_mean (S : ℕ) (ℓ : ℝ) :
    residueAvg S (visitLowError S ℓ) =
      (bmass (visitMissLeft S ℓ) + bmass (visitMissRight S ℓ)) / 2 := by
  have hhalf (f : ResidueGroup S → ℝ) :
      residueAvg S (fun y => f y / 2) = residueAvg S f / 2 := by
    rw [residueAvg_def, residueAvg_def, ← sum_div, mul_div_assoc]
  have hleft : visitMissLeft S ℓ ⊆ allWords S := filter_subset _ _
  have hright : visitMissRight S ℓ ⊆ allWords S := filter_subset _ _
  unfold visitLowError
  rw [hhalf, residueAvg_add, residueAvg_proj, residueAvg_proj,
    groupMass_mean (fixed_words_counts hleft le_rfl),
    groupMass_mean (fixed_words_counts hright le_rfl)]

private theorem visit_cover (hL : LateTarget (S : ℝ) ℓ) (y : ResidueGroup S) :
    bits S S y ≤ groupMass S (visitMissLeft S ℓ) y + groupMass S (visitMissRight S ℓ) y +
      ∑ d ∈ Ioc (lateK S) (lateH S ℓ), groupMass S (riseAt S ℓ d) y := by
  refine cover_sum (allWords S) (Ioc (lateK S) (lateH S ℓ))
    (fun w => ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S)
    (fun w => lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1)))
    (fun d w => ones (w.take (lateB ℓ d - 1)) + 1 = d) ?_
    (fun w => bT S 0 w (fun _ => 1) y) (fun _ => bT_nonneg (fun _ => zero_le_one) _)
  intro w
  by_cases hl : ones (w.take (lateB ℓ (lateK S) - 1)) < lateK S
  · exact Or.inl hl
  by_cases hr : lateH S ℓ ≤ ones (w.take (lateB ℓ (lateH S ℓ) - 1))
  · exact Or.inr (Or.inl hr)
  exact Or.inr (Or.inr (visit_rise_exists hL.indices.1 (le_of_not_gt hl) (lt_of_not_ge hr)))

/-- Deterministic pointwise comparison before using any tail bounds. -/
theorem LateTarget.visit_low_half (hL : LateTarget (S : ℝ) ℓ) (y : ResidueGroup S) :
    1 / 2 * proj (lateK S) (bits S S) y ≤
      proj (lateK S) (groupMass S (visits S ℓ)) y + visitLowError S ℓ y := by
  have hsum :
      (∑ d ∈ Ioc (lateK S) (lateH S ℓ), proj (lateK S) (groupMass S (riseAt S ℓ d)) y) =
        2 * proj (lateK S) (groupMass S (visits S ℓ)) y := by
    rw [proj_groupMass_apply (lateK S) (visits S ℓ), sum_visits, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [hL.proj_riseAt hd]
    exact congrArg (2 * ·) (proj_groupMass_apply (lateK S) (visitAt ℓ d) y)
  have h := proj_mono (lateK S) (visit_cover hL) y
  simp only [proj_add_apply, proj_sum, hsum] at h
  unfold visitLowError
  linarith only [h]

theorem LateTarget.visit_low_sharp (hL : LateTarget (S : ℝ) ℓ) :
    ∃ R : ResidueGroup S → ℝ, (∀ y, 0 ≤ R y) ∧
      residueAvg S R ≤ ((S : ℝ) ^ (-7 : ℝ) + (S : ℝ) ^ (-2 : ℝ)) / 2 ∧
      ∀ y, 1 / 2 * proj (lateK S) (bits S S) y ≤
        proj (lateK S) (groupMass S (visits S ℓ)) y + R y := by
  refine ⟨visitLowError S ℓ, visitLowError_nonneg S ℓ, ?_, hL.visit_low_half⟩
  rw [visitLowError_mean]
  exact div_le_div_of_nonneg_right (add_le_add hL.tail_left_sharp hL.tail_right_sharp)
    (by norm_num)

/-- The comparison with the constants of the common terminal estimate. -/
theorem LateTarget.visit_low (hL : LateTarget (S : ℝ) ℓ) :
    ∃ R : ResidueGroup S → ℝ, (∀ y, 0 ≤ R y) ∧
      residueAvg S R ≤ 3 * (S : ℝ) ^ (-1.9 : ℝ) ∧
      ∀ y, 0.49 * proj (lateK S) (bits S S) y ≤
        proj (lateK S) (groupMass S (visits S ℓ)) y + R y := by
  refine ⟨visitLowError S ℓ, visitLowError_nonneg S ℓ, ?_, fun y => ?_⟩
  · rw [visitLowError_mean, visitMissLeft, visitMissRight]
    linarith only [hL.tail_left, hL.tail_right]
  · have hpos : 0 ≤ proj (lateK S) (bits S S) y :=
      proj_nonneg _ (groupMass_nonneg (allWords S)) y
    exact (mul_le_mul_of_nonneg_right (by norm_num : (0.49 : ℝ) ≤ 1 / 2) hpos).trans
      (hL.visit_low_half y)

end CollatzLocal.Five
end

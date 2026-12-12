module

public import Level.Five.VisitLow
public import Level.Five.LateMomentDefs

/-!
# Testing a terminal visit on one parent count

The parents in one count class have the same slope. The spacing
constant is therefore 0.751, independent of the number of counts.
Project the endpoint error again before applying this spacing bound.
-/

@[expose] public section
namespace CollatzLocal.Five.VisitPair

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open LateSchedule LatePrices LateMoment

variable {j t d q : ℕ} {W : Finset BWord} {ℓ : ℝ}

theorem count_spaced (ht : 1 ≤ t) (hw : W ⊆ parents j) (hd : ∀ w ∈ W, ones w = d)
    (hq : (q : ℝ) ≤ 0.1275 * lateLength j) : Spaced q 0.751 t W := by
  refine spaced_of_counts (C := W.image ones) (S := lateLength j) ht ?_ ?_ ?_
  · intro w h
    obtain ⟨hl, _, ho⟩ := family_shape (hw h)
    exact ⟨hl, mem_image_of_mem _ h, ho⟩
  · intro a ha
    obtain ⟨w, h, rfl⟩ := mem_image.mp ha
    exact LateSchedule.pack (hw h) hq
  · have hsub : W.image ones ⊆ {d} := by
      intro a ha
      obtain ⟨w, h, rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (hd w h)
    have hc : (W.image ones).card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton d)
    exact mul_le_of_le_one_right (by norm_num) (by exact_mod_cast hc)

private theorem weigh_scale {s : ℕ} (a : ℝ) (f : ResidueGroup s → ℝ) :
    weigh t W (fun y => a * f y) = a * weigh t W f := by
  unfold weigh
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The witness need not be measurable at the low precision. Projecting
the whole comparison preserves both laws and the mean of the error. -/
private theorem test_low {s k : ℕ} {f g : ResidueGroup s → ℝ} {A : ℝ}
    (hk : k ≤ q) (hq : q ≤ s) (hs : Spaced q 0.751 t W)
    (hl : ∃ R : ResidueGroup s → ℝ, (∀ y, 0 ≤ R y) ∧ residueAvg s R ≤ A ∧
      ∀ y, 0.49 * proj k f y ≤ proj k g y + R y) :
    0.49 * weigh t W (proj k f) ≤ weigh t W (proj k g) + 0.751 * A := by
  obtain ⟨R, hR, hm, hp⟩ := hl
  have h := proj_mono k hp
  simp only [proj_const_mul, proj_add, proj_idem] at h
  have hw := weigh_mono (t := t) (W := W) h
  rw [weigh_scale, weigh_add] at hw
  have ha := hs.abs_le (through_fixed hq (proj_finer hk R))
  have he : (fun y => |proj k R y|) = proj k R :=
    funext fun y => abs_of_nonneg (proj_nonneg k hR y)
  rw [he, residueAvg_proj] at ha
  exact hw.trans (add_le_add le_rfl ((le_abs_self _).trans
    (ha.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))))

/-- Error charged at a single count whose valid parents have mass a. -/
noncomputable def countLoss (j : ℕ) (a : ℝ) : ℝ :=
  32 * g j (kT j) * (Real.sqrt 0.751 * Real.sqrt a) +
    0.751 * (3 * (lateLength j : ℝ) ^ (-1.9 : ℝ) + 33 * h (kT j))

theorem one_count (ht : 1 ≤ t) (hw : W ⊆ parents j) (hd : ∀ w ∈ W, ones w = d)
    (hL : LateTarget (lateLength j) ℓ)
    (hc : BandBound (kT j) (lateH (lateLength j) ℓ)
      (groupMass (lateLength j) (visits (lateLength j) ℓ))
      ((32 * g j (kT j)) ^ 2) (32 * h (kT j))) :
    0.49 * weigh t W (proj (kT j) (bits (lateLength j) (lateLength j))) -
      countLoss j (∑ u ∈ W, rawTerm t u) ≤
        ∑ u ∈ W, ∑ v ∈ visits (lateLength j) ℓ, rawTerm t (u ++ v) := by
  have hk : kT j ≤ lateH (lateLength j) ℓ := hL.indices.1.le
  have hq : lateH (lateLength j) ℓ ≤ lateLength j := Nat.cast_le (α := ℝ) |>.mp
    (by linarith only [hL.indices.2, length_pos j])
  have hs := count_spaced (q := lateH (lateLength j) ℓ) ht hw hd
    (by linarith only [hL.indices.2, length_pos j])
  have hl := test_low hk hq hs hL.visit_low
  have hu := hc.test hk hq hs (by norm_num)
  have ho : ∀ v ∈ visits (lateLength j) ℓ, ones v ≤ lateH (lateLength j) ℓ :=
    fun _ hv => (mem_visits.mp hv).2.1
  have hg : 0 ≤ 32 * g j (kT j) := mul_nonneg (by norm_num) (g_nonneg _ _)
  unfold detail at hu
  rw [proj_groupMass_of_le ho, weigh_sub,
    weigh_words t W (fun v hv => (ho v hv).trans hq),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 0.751), Real.sqrt_sq hg] at hu
  unfold countLoss
  linarith only [hl, (abs_le.mp hu).1, h_nonneg (kT j)]

end CollatzLocal.Five.VisitPair
end

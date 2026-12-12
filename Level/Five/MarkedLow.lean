module

public import Level.Five.MarkedLowWindow
public import Level.Five.MarkedLowProj

/-!
# Low projection for complete-block count markers

On either horizon, a common fixed prefix supplies all the low digits.
The only input about the marker beyond its range is a bound on its
mean after every count in this prefix window.
-/

@[expose] public section

namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LateSchedule LatePrices

variable {j V D : ℕ} {F : ℕ → ℝ} {C : ℝ}

/-- Exact integer window of the retained prefix counts. -/
theorem Middle.marked_low_radius (hj : Middle j) (hV : lowHead j ≤ V) (hD : V ≤ D)
    (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7) (hC : 0 ≤ C)
    (hm : ∀ d : ℕ, |(d : ℝ) - (lowHead j : ℝ) / 2| ≤ lowRadius j →
      (∑ v ∈ allWords (V - lowHead j), F (d + ones v)) ≤ (2 : ℝ) ^ (V - lowHead j) * C) :
    ∃ R : ResidueGroup D → ℝ, (∀ y, 0 ≤ R y) ∧ residueAvg D R ≤ 7 / 2 ^ 80 ∧
      ∀ y, proj (kM j) (markedBits D V F) y ≤ C * proj (kM j) (bits D D) y + R y := by
  obtain ⟨R, hr, he, h⟩ := proj_marked_low (lowHeads_subset j) (fun _ hw => (lowHeads_count hw).1)
    hV hD (fun d => (hF d).2) hC (fun _ hw => hm _ (lowHeads_count hw).2)
  refine ⟨R, hr, ?_, h⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left hj.lowHeads_lost (by norm_num : (0 : ℝ) ≤ 7)).trans_eq ?_
  rw [← mul_div_assoc, mul_one]

/-- A conditional mean bound on deviations at most √S/32 suffices. -/
theorem Middle.marked_low (hj : Middle j) (hV : lowHead j ≤ V) (hD : V ≤ D)
    (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7) (hC : 0 ≤ C)
    (hm : ∀ d : ℕ, |(d : ℝ) - (lowHead j : ℝ) / 2| ≤ Real.sqrt (lateLength j) / 32 →
      (∑ v ∈ allWords (V - lowHead j), F (d + ones v)) ≤ (2 : ℝ) ^ (V - lowHead j) * C) :
    ∃ R : ResidueGroup D → ℝ, (∀ y, 0 ≤ R y) ∧ residueAvg D R ≤ 7 / 2 ^ 80 ∧
      ∀ y, proj (kM j) (markedBits D V F) y ≤ C * proj (kM j) (bits D D) y + R y :=
  hj.marked_low_radius hV hD hF hC (fun d hd => hm d (hd.trans (lowRadius_le j)))

end CollatzLocal.Five.LateMoment
end

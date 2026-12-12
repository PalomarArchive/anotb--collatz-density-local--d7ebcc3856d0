module

public import Level.Five.LateMomentStep

/-!
# Retained one-block extension mass for the strict clocks

Outside the middle range every parent satisfies the clock window.
Inside the range, a discarded parent spends more than six square-root
units of excess, charged at its one-block extension weight.
-/

@[expose] public section
namespace CollatzLocal.Five.LateMoment

open Finset CollatzPosDens.Level.FixedTime LateSchedule LatePrices

variable {t j q : ℕ}

/-- The bound charged to excluded parents uses precisely the weight
in the last moment, including all retained one-block continuations. -/
theorem markov (t j : ℕ) :
    6 * root j * masses t (j + 1) ≤ 6 * root j * retainedMass t j + moment t j := by
  classical
  rw [← sum_one, retainedMass, retained, sum_filter, moment, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  by_cases h : LateCounts (lateLength j) (ones u)
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (one_nonneg t j u) (excess_nonneg j u))
  · rw [ite_eq_right h, mul_zero, zero_add, mul_comm]
    have hx : 6 * root j < excess j u :=
      lt_of_not_ge (fun he => h (retained_mem.mp (retained_of_excess hu he)).2)
    exact mul_le_mul_of_nonneg_left hx.le (one_nonneg t j u)

theorem retained_outside (t : ℕ) (hj : ¬ Middle j) :
    retainedMass t j = masses t (j + 1) := by
  rw [retainedMass, retained_all hj, sum_one]

theorem retained_small (t : ℕ) (hj : (lateLength j : ℝ) < 2 ^ 40) :
    retainedMass t j = masses t (j + 1) :=
  retained_outside t (fun h => (not_lt.mpr h.1) hj)

theorem retained_large (t : ℕ) (hj : (2 : ℝ) ^ 65 ≤ lateLength j) :
    retainedMass t j = masses t (j + 1) :=
  retained_outside t (fun h => (not_lt.mpr hj) h.2)

theorem retained_middle (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (hj : Middle j) :
    0.149 * masses t 1 ≤ retainedMass t j := by
  have h := mul_le_mul_of_nonneg_left (hm.stable_next j).1 (root_pos j).le
  apply (mul_le_mul_iff_of_pos_left (root_pos j)).mp
  linarith only [h, markov t j, moment_bound hm hs hc hj.2]

theorem retained_lower (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (j : ℕ) :
    0.14 * masses t 1 < retainedMass t j := by
  by_cases hj : Middle j
  · linarith only [retained_middle hm hs hc hj, hm.base]
  · rw [retained_outside t hj]
    linarith only [(hm.stable_next j).1, hm.base]

theorem retained_pairing (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (hq : hi j ≤ q) :
    0.14 * masses t 1 < weigh t (retained j) (groupMass q (block j)) := by
  rw [retained_weigh t j hq]
  exact retained_lower hm hs hc j

theorem visit_lower (hm : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hc : BlockBounds t) (j : ℕ) :
    0.06 * masses t 1 < visit j (masses t j) (retainedMass t j) :=
  hm.visit_lower (fun hj => (retained_small t hj).ge)
    (fun _ => (retained_lower hm hs hc j).le)

/-- Only the two reset masses, subfamily comparison, marker estimates
and final comparison at the retained parents are required here. -/
theorem terminal (hb : 0.14 ≤ massAt t 96) (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hs : SubfamilyComparison t) (hc : BlockBounds t)
    {v : ℝ} (hv : visit j (masses t j) (retainedMass t j) ≤ v) :
    1 / 5000 ≤ v := by
  have hm := hs.comparison hb ha
  exact hm.terminal (fun hj => (retained_small t hj).ge)
    (fun _ => (retained_lower hm hs hc j).le) hv

end CollatzLocal.Five.LateMoment
end

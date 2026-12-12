module

public import Level.Five.HeadCutVisitCap
public import Level.Five.VisitFuture

/-!
# One terminal band, summed over all visit counts

At a conductor above the lower band endpoint, the indicator of a
terminal word becomes a test of the remaining bits after the conductor
is reached. The same uniform future bound pays for any discarded head.
-/

@[expose] public section
namespace CollatzLocal.Five
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {ℓ : ℝ} {H D m n h : ℕ} {V : Finset BWord} {J : Finset ℕ}

/-- No restriction on the counts of discarded heads is needed. -/
theorem visitMass_avg_le (hℓ : 0 ≤ ℓ) (hV : V ⊆ allWords H)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D) :
    residueAvg D (visitMass D ℓ H V m h) ≤ 32 * bmass V :=
  visitMass_avg_of_cap hV hB fun a => sum_reachProb_le hℓ a H h

/-- Bound the discarded mean relative to the full law of visits above m. -/
theorem visitMass_discard (hℓ : 0 ≤ ℓ) (V : Finset BWord)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D) :
    residueAvg D (fun y => |(∑ i ∈ Ioc m h, groupMass D (visitAt ℓ i) y) -
        visitMass D ℓ H V m h y|) ≤ 32 * bmass (allWords H \ V) := by
  refine le_trans (le_of_eq ?_) (visitMass_avg_le hℓ sdiff_subset hB)
  refine congrArg (residueAvg D) (funext fun y => ?_)
  rw [← visitMass_complement_add (fun i hi => (hB i hi).1) V, add_sub_cancel_right,
    abs_of_nonneg (visitMass_nonneg ..)]

/-- A single application of the marked comparison at each head count.
All terminal counts have already been summed before taking the norm. -/
theorem visitMass_energy (hℓ : 0 ≤ ℓ) (hmn : m ≤ n) (hn : n ≤ D)
    (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hdepth : ∀ d ∈ J, d + 1158 ≤ m + 1)
    (hB : ∀ i ∈ Ioc m h, H ≤ lateB ℓ i ∧ lateB ℓ i ≤ D) :
    residueAvg D (fun y => detail m n (visitMass D ℓ H V m h) y ^ 2) ≤
      (32 ^ 2 * ((0.00001 : ℝ) ^ 2 * ∑ d ∈ J, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5)) *
        ∑ d ∈ J, residueAvg n (fun y => headDensity n H V d y ^ 2) :=
  visitMass_energy_of_cap (by norm_num) (fun a T => sum_reachProb_le hℓ a T h)
    hmn hn hV hJ hdepth hB

end CollatzLocal.Five
end

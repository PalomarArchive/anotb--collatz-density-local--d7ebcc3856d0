module

public import Level.Five.ClockPair
public import Level.Five.ClockTrace

/-!
# Terminal count interfaces for the 99652 route

The exact trace cost allows entry at a length between 2^31 and
1.120001 times 2^31. The weighted counts below take the family of
visits and its excess estimates as explicit inputs.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

theorem clock_level_99652 {N t : ℕ} {S : ℕ → ℕ}
    (h : FourRoute.Trace 1 t 5791673 3752023969)
    (hN : (2 : ℝ) ^ (2 ^ 32 : ℕ) ≤ N) (h0 : (S 0 : ℝ) ≤ 1.120001 * 2 ^ 31)
    (hstep : ∀ j, S j < S (j + 1))
    (hgrowth : ∀ j, (S (j + 1) : ℝ) ≤ 1.120001 * S j) :
    ∃ j, 0.2243 * S j ≤ clockLevel N t ∧ clockLevel N t ≤ 0.2517 * S j := by
  have hτ := (clock_trace_heights h (by norm_num)).2
  apply clock_level_reachable h.pos hN _ hstep hgrowth
  push_cast at hτ ⊢
  linarith only [hτ, h0]

theorem clock_count_of_trace_words {N t : ℕ} {S : ℝ} {V : Finset BWord}
    (ht : Odd t) (h : FourRoute.Trace 1 t 5791673 3752023969)
    (hN : 0 < N) (hL : 0.21 * S + 1 ≤ clockLevel N t)
    (hm : 1 / 5000 ≤ ∑ v ∈ V, (bwt v : ℝ)) (hV : ∀ v ∈ V, ClockWord N t v)
    (hr : ∀ v ∈ V, UniformRanges S ((ones v : ℝ) - v.length / 2)) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  clock_count_of_words (clockSeed_99652 ht h) hN hL hm hV fun v hv _ hP =>
    (hr v hv).budget (clockSeed_99652_tall h) (by norm_num) hP

/-- The fixed-length split can be left in the weighted sum. -/
theorem clock_count_of_trace_pairs {N t S : ℕ} {V : Finset (BWord × BWord)}
    (ht : Odd t) (h : FourRoute.Trace 1 t 5791673 3752023969)
    (hN : 0 < N) (hS : (2 : ℝ) ^ 31 ≤ S) (hL : 0.2243 * S ≤ clockLevel N t)
    (hm : 1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2)
    (hV : ∀ p ∈ V, ClockVisit N t S p.1 p.2)
    (hr : ∀ p ∈ V, UniformRanges S
      (((ones p.1 : ℝ) - S / 2) + ((ones p.2 : ℝ) - p.2.length / 2))) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤
      #{n ∈ range N | N < 3 * n ∧ Odd n ∧
        ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
        ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  have hS' : (2 : ℝ) ^ 28 ≤ S := le_trans (by norm_num) hS
  exact clock_count_of_pairs (clockSeed_99652 ht h) hN hS' (clock_level_margin hS' hL) hm hV
    fun p hp _ hP => (hr p hp).budget (clockSeed_99652_tall h) (by norm_num) hP

end CollatzLocal.Five
end

module

public import Level.Five.ClockLateRanges
public import Level.Five.ClockRoute

/-!
# From a common terminal window to the two-clock count

A fixed-length parent and an admissible child give a terminal visit
and the excess bound for the seed. The counting argument uses only
the upper cutoff on the child's odd count.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime

/-- Conditions on a binary pair before the clock and source estimates. -/
structure LateVisit (N t S : ℕ) (u v : BWord) : Prop where
  len : u.length = S
  counts : LateCounts S (ones u)
  offset : (boff u : ℝ) ≤ 7 / 8
  valid : BValid (t : ℚ) (u ++ v)
  last : v.getLast? = some true
  horizon : ones v ≤ lateH S (lateEll N t S (ones u))
  total : v.length = lateB (lateEll N t S (ones u)) (ones v)

namespace LateVisit

variable {N t S : ℕ} {u v : BWord}

theorem of_child (hlen : u.length = S) (hp : LateCounts S (ones u))
    (hoff : (boff u : ℝ) ≤ 7 / 8) (hu : BValid (t : ℚ) u)
    (hv : BValid (bsrc u t) v) (hlast : v.getLast? = some true)
    (hd : ones v ≤ lateH S (lateEll N t S (ones u)))
    (hb : v.length = lateB (lateEll N t S (ones u)) (ones v)) :
    LateVisit N t S u v := by
  have hvalid := bvalid_append_iff (n := (t : ℤ)) (u := u) (v := v)
  push_cast at hvalid
  exact ⟨hlen, hp, hoff, hvalid.mpr ⟨hu, hv⟩, hlast, hd, hb⟩

theorem clockVisit (h : LateVisit N t S u v) (ht : LateTarget S (lateEll N t S (ones u))) :
    ClockVisit N t S u v := by
  have hs : (2 : ℝ) ^ 28 ≤ S := le_trans (by norm_num) ht.start
  have he : clockLevel N t - Yv u = lateEll N t S (ones u) := by
    rw [Yv, h.len, lateEll]
    ring
  obtain ⟨hl, hu⟩ := ht.length_eq_iff.mp h.total
  refine ⟨h.len, h.valid, h.last, h.offset, ?_, ?_, ?_, ?_⟩
  · rw [Yv, h.len]
    exact (clock_parent_window hs h.counts.window).1
  · rw [h.total]
    linarith only [ht.length_le h.horizon, hs]
  · rw [he, Yv, mul_comm (ones v : ℝ)]
    exact hl
  · rw [he, Yv, mul_comm (ones v : ℝ)]
    exact hu

theorem ranges (h : LateVisit N t S u v) (ht : LateTarget S (lateEll N t S (ones u))) :
    UniformRanges S
      (((ones u : ℝ) - S / 2) + ((ones v : ℝ) - v.length / 2)) := by
  rw [h.total]
  exact ht.ranges h.counts h.horizon

end LateVisit

theorem clock_count_of_late_pairs {N t S : ℕ} {V : Finset (BWord × BWord)}
    (ht : Odd t) (h : FourRoute.Trace 1 t 5791673 3752023969)
    (hN : 0 < N) (hS : (2 : ℝ) ^ 31 ≤ S)
    (hL : 0.2243 * S ≤ clockLevel N t) (hU : clockLevel N t ≤ 0.2517 * S)
    (hm : 1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2)
    (hV : ∀ p ∈ V, LateVisit N t S p.1 p.2) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  have htarget : ∀ p ∈ V, LateTarget S (lateEll N t S (ones p.1)) :=
    fun p hp => lateTarget_of_count hS hL hU (hV p hp).counts.window
  exact clock_count_of_trace_pairs ht h hN hS hL hm
    (fun p hp => (hV p hp).clockVisit (htarget p hp))
    (fun p hp => (hV p hp).ranges (htarget p hp))

/-- Only a family at a reachable generation is required, and only when
the density denominator is at most the cutoff. -/
theorem clock_count_of_late_family {N t : ℕ} {S : ℕ → ℕ}
    (ht : Odd t) (h : FourRoute.Trace 1 t 5791673 3752023969)
    (hlo : (2 : ℝ) ^ 31 ≤ S 0) (hhi : (S 0 : ℝ) ≤ 1.120001 * 2 ^ 31)
    (hstep : ∀ j, S j < S (j + 1))
    (hgrowth : ∀ j, (S (j + 1) : ℝ) ≤ 1.120001 * S j)
    (hfamily : (2 : ℝ) ^ (2 ^ 32 : ℕ) ≤ N → ∀ j,
      0.2243 * S j ≤ clockLevel N t → clockLevel N t ≤ 0.2517 * S j →
      ∃ V : Finset (BWord × BWord), (1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2) ∧
        ∀ p ∈ V, LateVisit N t (S j) p.1 p.2) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_floor_of_large
  intro hN
  obtain ⟨j, hl, hu⟩ := clock_level_99652 h hN hhi hstep hgrowth
  obtain ⟨V, hm, hV⟩ := hfamily hN j hl hu
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hS : (2 : ℝ) ^ 31 ≤ S j := by
    apply hlo.trans
    exact Nat.cast_le.mpr ((strictMono_nat_of_lt_succ hstep).monotone (Nat.zero_le j))
  exact clock_count_of_late_pairs ht h (by exact_mod_cast hN0) hS hl hu hm hV

end CollatzLocal.Five
end

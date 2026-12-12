module

public import Level.Five.MarkerEstimate
public import Level.Five.EarlyEstimate
public import Level.Five.VisitPair

/-!
# Odd starts in the interval (N/3, N)

Apply the finite comparison through the first reset and the uniform
bounds thereafter. For each retained parent we use the visits at its
own level. Only valid pairs enter the count.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens.Level.FixedTime LatePrices LateMoment LateSchedule

variable {j N t : ℕ}

theorem selected_visits (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    1 / 5000 ≤ ∑ u ∈ retained j,
      ∑ v ∈ visits (lateLength j) (lateEll N t (lateLength j) (ones u)),
        rawTerm t (u ++ v) := by
  have hk : 2 ^ 20 ≤ kT j := lateK_min (length_min j)
  have hc := LatePair.reference ht (retained_subset j) hk
    (LatePair.min_T j) (LatePair.B_le j)
  rw [retained_weigh t j ((high_le_block j).trans (LatePair.B_le j))] at hc
  have hp : retainedMass t j - D j (masses t j) (kT j) ≤
      weigh t (retained j) (proj (kT j) (bits (lateLength j) (lateLength j))) := by
    linarith only [(abs_le.mp hc).1]
  exact LateMoment.terminal hb ha (LatePair.subfamilies ht)
    (both_markers ht (LatePair.stable ht hb ha)) (VisitPair.retained_visit ht hL hU hp)

theorem valid_pairs (t : ℕ) (U : Finset BWord) (V : BWord → Finset BWord) :
    ∃ W : Finset (BWord × BWord),
      (∑ p ∈ W, (bwt p.1 : ℝ) * bwt p.2) =
        (∑ u ∈ U, ∑ v ∈ V u, rawTerm t (u ++ v)) ∧
      ∀ p ∈ W, p.1 ∈ U ∧ p.2 ∈ V p.1 ∧ BValid (t : ℚ) (p.1 ++ p.2) := by
  let P (u : BWord) : Finset (BWord × BWord) := {u} ×ˢ V u
  have hd : (U : Set BWord).PairwiseDisjoint P := by
    intro x _ y _ hxy
    refine disjoint_left.mpr fun p hx hy => hxy ?_
    have he : p.1 = x := mem_singleton.mp (mem_product.mp hx).1
    exact he.symm.trans (mem_singleton.mp (mem_product.mp hy).1)
  refine ⟨(U.biUnion P).filter (fun p => BValid (t : ℚ) (p.1 ++ p.2)), ?_, ?_⟩
  · rw [sum_filter, sum_biUnion hd]
    refine sum_congr rfl fun u _ => ?_
    unfold P
    rw [sum_product, sum_singleton]
    simp only [rawTerm, bwt_append, Rat.cast_mul]
  · intro p hp
    obtain ⟨hu, hv⟩ := mem_filter.mp hp
    obtain ⟨u, hu, hp⟩ := mem_biUnion.mp hu
    obtain ⟨he, hm⟩ := mem_product.mp hp
    have he' : p.1 = u := mem_singleton.mp he
    exact ⟨he'.symm ▸ hu, he'.symm ▸ hm, hv⟩

theorem terminal_estimate : TerminalEstimate LateVisit := by
  intro t _ ht hb ha N _ j hL hU
  obtain ⟨W, hsum, hw⟩ := valid_pairs t (retained j) fun u =>
    visits (lateLength j) (lateEll N t (lateLength j) (ones u))
  refine ⟨W, (selected_visits ht.pos hb ha hL hU).trans_eq hsum.symm, ?_⟩
  intro p hp
  obtain ⟨hu, hv, hvalid⟩ := hw p hp
  obtain ⟨hu', hcounts⟩ := retained_mem.mp hu
  obtain ⟨hlen, _, hoff⟩ := LateSchedule.family_shape hu'
  obtain ⟨_, hhi, he, hlast⟩ := mem_visits.mp hv
  exact ⟨hlen, hcounts, hoff.trans (by norm_num), hvalid, hlast, hhi, he⟩

end CollatzLocal.Five

namespace CollatzLocal
open Finset

/-- At least this many odd integers in (N/3,N) reach 1 within both
logarithmic step bounds. -/
theorem density5 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 32 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  Five.count_of_two_estimates Five.early_estimate Five.terminal_estimate N

end CollatzLocal
end

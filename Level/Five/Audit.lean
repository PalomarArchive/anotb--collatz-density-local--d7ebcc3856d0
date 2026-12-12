module

import Solution

/-!
# Independent statement check

Build this file separately to print the definitions and axiom lists. The final
example expands reachability into iterates of the two explicit maps.
-/

open Finset

#check CollatzLocal.localized_positive_density

#print collatz
#print collatzAccel
#print ReachWithin

#print axioms FourRoute.route_to_set
#print axioms CollatzLocal.Five.Marked.power_bound_sq
#print axioms CollatzLocal.Five.head_offset_le
#print axioms CollatzLocal.Five.head_collision_dyadic
#print axioms CollatzLocal.Five.early_comparison
#print axioms CollatzLocal.Five.seeded_mass
#print axioms CollatzLocal.Five.LatePair.subfamilies
#print axioms CollatzLocal.Five.LatePair.stable
#print axioms CollatzLocal.Five.LateMoment.both_markers
#print axioms CollatzLocal.Five.LateTarget.visit_low
#print axioms CollatzLocal.Five.sum_reachProb_le
#print axioms CollatzLocal.Five.LateTarget.visit_high
#print axioms CollatzLocal.Five.VisitPair.retained_visit
#print axioms CollatzLocal.Five.terminal_estimate
#print axioms CollatzLocal.Five.clock_count_of_late_family
#print axioms CollatzLocal.density5
#print axioms CollatzLocal.localized_positive_density

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ ((2 : ℕ) ^ (32 : ℕ)))) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.localized_positive_density N

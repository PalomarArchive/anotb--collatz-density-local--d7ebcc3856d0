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

#print axioms CollatzLocal.Binary.center
#print axioms CollatzLocal.Binary.cut
#print axioms CollatzLocal.Binary.bin_residue
#print axioms CollatzLocal.Binary.order_spread
#print axioms CollatzLocal.Binary.energy_quarter
#print axioms CollatzLocal.Binary.short_phase
#print axioms CollatzLocal.Binary.long_phase
#print axioms CollatzLocal.Binary.short_discount
#print axioms CollatzLocal.Binary.long_discount
#print axioms CollatzLocal.Binary.cases_long
#print axioms CollatzLocal.Binary.discount
#print axioms CollatzLocal.Binary.cubic
#print axioms CollatzPosDens.smooth7_of_cubic
#print axioms CollatzPosDens.Level.FixedTime.row7_good
#print axioms CollatzPosDens.Level.FixedTime.Sched.band_density_of_formAq7
#print axioms ShortRoute.routing
#print axioms ShortRoute.formAq
#print axioms ShortRoute.seed
#print axioms ShortRoute.seed_bounds
#print axioms CollatzLocal.engine
#print axioms CollatzLocal.density7
#print axioms CollatzLocal.localized_positive_density

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ ((2 : ℕ) ^ (128 : ℕ)))) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.localized_positive_density N

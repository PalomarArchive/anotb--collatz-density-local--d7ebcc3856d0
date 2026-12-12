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

#print axioms CollatzLocal.Binary.angle_phase
#print axioms CollatzLocal.Binary.angle_error
#print axioms CollatzLocal.Binary.lastWeight_eq
#print axioms CollatzLocal.Binary.lastWeight_le
#print axioms CollatzLocal.Binary.pair_sign
#print axioms CollatzLocal.Binary.sign_packet
#print axioms CollatzLocal.Binary.sign_cost
#print axioms CollatzLocal.Binary.pair_tail
#print axioms CollatzLocal.Binary.two_cuts
#print axioms CollatzLocal.Binary.sign_decay
#print axioms CollatzPosDens.Band6.collision
#print axioms CollatzPosDens.Band6.retained_energy
#print axioms CollatzPosDens.band6_of_fourier
#print axioms CollatzPosDens.Level.FixedTime.excess_avg_le
#print axioms CollatzPosDens.scale6
#print axioms CollatzPosDens.Level.FixedTime.Sched.pack6
#print axioms CollatzPosDens.Level.FixedTime.Sched.delete_block6
#print axioms CollatzPosDens.Level.FixedTime.Sched.compare6
#print axioms CollatzPosDens.Level.FixedTime.Row6.advance
#print axioms CollatzPosDens.Level.FixedTime.Row6.positive6
#print axioms CollatzPosDens.Level.FixedTime.Row6.propagate
#print axioms CollatzPosDens.Level.FixedTime.selector6
#print axioms CollatzPosDens.Level.FixedTime.row6_bridge
#print axioms CollatzPosDens.Level.FixedTime.row6_engine
#print axioms CollatzPosDens.Level.FixedTime.clock_localized6
#print axioms CollatzPosDens.Level.FixedTime.Sched.band_density_of_seed6
#print axioms NineRoute.realizes
#print axioms NineRoute.pair
#print axioms NineRoute.grows
#print axioms NineRoute.reach
#print axioms NineRoute.seed
#print axioms CollatzLocal.initial_band
#print axioms CollatzLocal.mean_change
#print axioms CollatzLocal.late_smooth
#print axioms CollatzLocal.density6
#print axioms CollatzLocal.localized_positive_density

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ ((2 : ℕ) ^ (64 : ℕ)))) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.localized_positive_density N

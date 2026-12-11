/- Apache-2.0. Rahil Banthia. The three definitions are from the unchanged
upstream CollatzPosDens.Definitions. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Level.Advance.Density

@[expose] public section

open Finset

namespace CollatzLocal

/-- Odd starts strictly between N/5 and N reaching 1 within both time bounds. -/
theorem localized_positive_density (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ (139 * 10 ^ 24) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.FixedTime.localized_density N

end CollatzLocal

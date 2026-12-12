/- Apache-2.0. `collatz`, `ReachWithin` and `collatzAccel` are copied verbatim from
`Challenge/Basic.lean` of AxiomMath/CollatzPositiveDensity at commit
c2e1f71e5ac8f54292d633cda70d23853c4e2c42 (Kenny Lau, Axiom Math). Statements adapted by
Rahil Banthia. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A local positive-density theorem for Collatz convergence by binary Fourier cancellation

The denominator is 2^(2^128). The interval is open at both ends.
The density is relative to N. Both time bounds use the natural logarithm
of the starting integer. The maps and reachability predicate are the
upstream definitions.
-/

@[expose] public section

open Finset

/-- The Collatz map: `n ↦ n / 2` for even `n`, and `n ↦ 3n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `f` starting from `n` reaches target within `steps` steps. -/
@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

/-- Accelerated Collatz map, aka Syracuse map. Sends odd `n` to `3n + 1` divided by the highest
power of 2 that divides `3n + 1`. -/
def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

namespace CollatzLocal

/-- Odd starts strictly between N/5 and N reaching 1 within both time bounds. -/
theorem localized_positive_density (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 128 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  sorry

end CollatzLocal

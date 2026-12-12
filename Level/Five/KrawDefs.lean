module

public import Level.Five.TiltDefs

/-!
# Krawtchouk coefficients for suffix counts

The index d counts the ones among the r bits after the sign bit.
The index i is the degree in the generating polynomial.
-/

@[expose] public section
namespace CollatzLocal.Five.Kraw

open Polynomial

noncomputable def row (r d : ℕ) : ℝ[X] := (1 + X) ^ (r - d) * (1 - X) ^ d

noncomputable def K (r d i : ℕ) : ℝ := (row r d).coeff i

end CollatzLocal.Five.Kraw
end

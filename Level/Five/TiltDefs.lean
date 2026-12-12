module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic

/-!
# Signed count coefficients

The second argument of `D` counts all negative factors, including the
first sign. The central coefficient `mass` uses the probability scaling.
-/

@[expose] public section
namespace CollatzLocal.Five.Tilt

open Polynomial

noncomputable def D (M k l : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ M)⁻¹ * (((1 - X : ℝ[X]) ^ k * (1 + X) ^ (M - k)).coeff l)

noncomputable def J (z : ℝ) : ℝ := z ^ 2 - z + 1

noncomputable def mass (a b : ℕ) : ℝ :=
  ((4 : ℝ) ^ (a + b))⁻¹ * ((2 * a).choose a : ℝ) * ((2 * b).choose b : ℝ) /
    ((a + b).choose a : ℝ)

end CollatzLocal.Five.Tilt
end

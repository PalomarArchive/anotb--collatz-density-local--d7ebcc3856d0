module

public import Level.Five.TiltDefs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Central coefficients of the signed count polynomials

Raising either exponent by one gives a two-term identity. Adding these
identities gives the recursion for multiplication by the sum of the two
quadratic factors.
-/

@[expose] public section
namespace CollatzLocal.Five.Tilt

theorem mass_nonneg (a b : ℕ) : 0 ≤ mass a b := by
  unfold mass
  positivity

theorem mass_comm (a b : ℕ) : mass a b = mass b a := by
  unfold mass
  rw [Nat.add_comm b a, Nat.choose_symm_add (a := a) (b := b), mul_right_comm]

theorem mass_zero_left (b : ℕ) :
    mass 0 b = ((4 : ℝ) ^ b)⁻¹ * ((2 * b).choose b : ℝ) := by
  simp [mass]

theorem mass_succ_left (a b : ℕ) :
    2 * ((a : ℝ) + b + 1) * mass (a + 1) b = (2 * (a : ℝ) + 1) * mass a b := by
  have h₀ : ((a + b).choose a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have h₁ : ((a + b + 1).choose (a + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.succ_le_succ (Nat.le_add_right _ _))).ne'
  have ha : ((a : ℝ) + 1) * ((2 * (a + 1)).choose (a + 1) : ℝ) =
      2 * (2 * (a : ℝ) + 1) * ((2 * a).choose a : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ a
  have hn : ((a : ℝ) + b + 1) * ((a + b).choose a : ℝ) =
      ((a + b + 1).choose (a + 1) : ℝ) * ((a : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (a + b) a
  unfold mass
  rw [Nat.add_right_comm a 1 b, pow_succ, mul_inv_rev, ← mul_div_assoc,
    ← mul_div_assoc, div_eq_div_iff h₁ h₀]
  linear_combination ((4 : ℝ) ^ (a + b))⁻¹ * ((2 * b).choose b : ℝ) / 2 *
    (((2 * (a + 1)).choose (a + 1) : ℝ) * hn + ((a + b + 1).choose (a + 1) : ℝ) * ha)

theorem mass_succ_right (a b : ℕ) :
    2 * ((a : ℝ) + b + 1) * mass a (b + 1) = (2 * (b : ℝ) + 1) * mass a b := by
  rw [mass_comm a (b + 1), mass_comm a b, add_comm (a : ℝ) b, mass_succ_left]

theorem mass_split (a b : ℕ) : mass (a + 1) b + mass a (b + 1) = mass a b := by
  apply mul_left_cancel₀ (by positivity : 2 * ((a : ℝ) + b + 1) ≠ 0)
  rw [mul_add, mass_succ_left, mass_succ_right]
  ring

end CollatzLocal.Five.Tilt
end

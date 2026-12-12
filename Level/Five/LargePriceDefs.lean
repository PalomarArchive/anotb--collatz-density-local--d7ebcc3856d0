module

public import Level.Five.MediumPriceDefs
public import Level.Five.PrefixWeightDefs
public import Level.Five.CrestCount
public import Level.Five.KrawMoment

/-!
# Three exponential prices for the longer skips

The comparison point is the smallest feasible integer depth. The
continuation factor uses the square sum, while the phase errors add.
-/

@[expose] public section
namespace CollatzLocal.Five.Large
open Weight CrestCount Kraw Tilt

noncomputable def cost (u k M s : ℕ) (P : ℝ) : ℝ :=
  let y : ℝ := Medium.s₀ u
  L M 15 * Real.sqrt
    (aT y ^ 2 * S Swap.t ^ k * J Swap.t ^ M +
      (aB y ^ 2 * S b ^ k * J b ^ M + S c ^ k * J c ^ M)) +
    (30 * 0.9692 ^ k * aT y * Z Swap.t ^ (k + M) +
      (30 * 0.9692 ^ k * aB y * Z b ^ (k + M) + 30 * 0.9692 ^ k * Z c ^ (k + M))) +
    P * Medium.high (k + M) s

end CollatzLocal.Five.Large
end

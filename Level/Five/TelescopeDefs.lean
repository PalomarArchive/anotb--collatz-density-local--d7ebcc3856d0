module

public import Level.Five.IntervalBasic
public import Level.Five.BlockDefs

/-!
# The auxiliary entropy gain

In the cyclic coordinate modulo Route.P n, divide the independent interval
by the fixed step 2^166. The interval keeps all multiplicities.
-/

@[expose] public section
namespace FourRoute.Sweep

/-- Entropy gain from adding a uniform interval divided by 2^166. -/
noncomputable def noise {n : ℕ} (p : ZMod (Route.P n) → ℝ) (M : ℕ) : ℝ :=
  ent (convolve p (interval ((2 : ZMod (Route.P n)) ^ 166)⁻¹ M)) - ent p

theorem noise_nonneg {n M : ℕ} {p : ZMod (Route.P n) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hM : 0 < M) : 0 ≤ noise p M :=
  sub_nonneg.mpr (ent_convolve_interval_ge hp _ hM)

end FourRoute.Sweep
end

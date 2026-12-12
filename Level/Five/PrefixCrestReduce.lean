module

public import Level.Five.PrefixCrestLarge
public import Level.Five.MediumCutPeak
public import Level.Five.LongSkip
public import Level.Five.PrefixWeight

/-!
# Reduction to the two scalar rows of the three-weight estimate

The first failure supplies a centered frequency at a maximizing depth.
The direct sign estimate, intermediate cuts and large-skip estimate
leave only the two finite rows with three exponential weights.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open CollatzPosDens

/-- A weighted Fourier comparison for all bounded marks, given (16). -/
theorem weighted_of_costs
    (h320 : ∀ {u s : ℕ}, 550 ≤ u → u ≤ 1000 → Medium.s₀ u ≤ s →
      ∀ {P : ℝ}, P ≤ 13 / 5 * Swap.t ^ (s - 4) → Large.cost u 320 (u - 305) s P < 1)
    (h440 : ∀ {u s : ℕ}, 1000 ≤ u → u ≤ 6000 → Medium.s₀ u ≤ s →
      ∀ {P : ℝ}, P ≤ 13 / 5 * Swap.t ^ (s - 4) → Large.cost u 440 (u - 425) s P < 1)
    {s : ℕ} (hs : 4 ≤ s) {x : ResidueGroup s} (hx : IsUnit x)
    {f : ℕ → ℂ} (hf : Bounded f) : Weight.P s * ‖dft s x f‖ ≤ 1 := by
  by_contra! hbad
  obtain ⟨d, -, y, g, hp, u, hl, hy, a, ha, hb, -, he⟩ :=
    Weight.long_of_failure hs hx hf hbad
  rcases le_total u 550 with hu | hu
  · exact Medium.no_peak hp hl hu hy he ha hb
  rcases le_total 6000 u with hut | hut
  · exact LongSkip.no_peak hp hut hy he ha hb
  have hd : Medium.s₀ u ≤ d := by unfold Medium.s₀; omega
  have hP := (hp.slope Weight.comparison).first
  rcases le_total u 1000 with hk | hk
  · exact (h320 hu hk hd hP).not_ge (Large.peak_le_cost hp (by omega) (by omega)
      (by omega) hu hy he ha hb)
  · exact (h440 hk hut hd hP).not_ge (Large.peak_le_cost hp (by omega) (by omega)
      (by omega) hu hy he ha hb)

end CollatzLocal.Five.Marked
end

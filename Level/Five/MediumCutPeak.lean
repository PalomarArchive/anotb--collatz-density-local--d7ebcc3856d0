module

public import Level.Five.MediumCut
public import Level.Five.MediumPrice
public import Level.Five.PrefixWeightPeak

/-!
# Excluding intermediate skips at a peak

The integer lower bound on the depth is common to the two cuts.
All three rows use the same normalized continuation prices.
-/

@[expose] public section
namespace CollatzLocal.Five.Medium
open CollatzPosDens Marked

theorem dft_lt {s u : ℕ} (hl : 165 ≤ u) (hu : u ≤ 550) (hs : s₀ u ≤ s)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P) (hP' : P ≤ 13 / 5 * Swap.t ^ (s - 4))
    (hreg : ∀ n j, 4 ≤ s - j → d u ≤ j → P * price s n j x f ≤ c u * Swap.t ^ j)
    (hearly : ∀ n j, 4 ≤ s - j → j < d u → P * price s n j x f ≤ b ^ d u) :
    P * ‖dft s x f‖ < 1 := by
  by_cases h : u ≤ 240
  · exact (dft_le_cost (k := u - 55) Kraw.cut63 (by omega) hx ha hb hf hP
      hreg (hearly _)).trans_lt (cost63 hl h hs hP')
  by_cases h' : u ≤ 290
  · exact (dft_le_cost (k := u - 117) Kraw.cut126 (by omega) hx ha hb hf hP
      hreg (hearly _)).trans_lt (cost126 (by omega) h' hs hP')
  exact (dft_le_cost (k := u - 148) Kraw.cut158 (by omega) hx ha hb hf hP
    hreg (hearly _)).trans_lt (cost158 (by omega) hu hs hP')

theorem no_peak {s u : ℕ} {x : ResidueGroup s} {f : ℕ → ℂ} (hp : Peak Weight.P s x f)
    (hl : 165 ≤ u) (hu : u ≤ 550) (hy : 200 * (u + 1) < 317 * s)
    {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) : False := by
  have h := hp.slope Weight.comparison
  exact (dft_lt hl hu (by unfold s₀; omega) hx ha hb hp.bounded h.nonneg h.first
    (fun n _ hd hi => Weight.peak_medium hp hy n hd hi)
    (fun n _ hd hi => Weight.peak_low hp hy n hd hi)).ne hp.normalized

end CollatzLocal.Five.Medium
end

module

public import Level.Six.BandEnergy
public import Level.Six.BandNumerics
public import CollatzPosDens.Mixing.MxOscForm

/-!
# Unmarked smoothing on a single band

The retained term is controlled in mean square and the discarded
term in absolute mean. Both are densities relative to uniform measure.
-/

@[expose] public section

open Finset

namespace CollatzPosDens
namespace Band6

/-- Rescale the mass left after removing its low-frequency projection. -/
noncomputable def highDensity {a b : ℕ} (hab : a ≤ b)
    (c : ResidueGroup b → ℝ) (y : ResidueGroup b) : ℝ :=
  3 ^ b * (c y - fiberAvg hab c y)

theorem decompose {a b : ℕ} (hab : a ≤ b) (y : ResidueGroup b) :
    refDensity b y - refDensity a (residueReduction hab y) =
      highDensity hab (retained b) y + highDensity hab (errMass b) y := by
  have h3 : (3 : ℝ) ^ a = 3 ^ b * (3 : ℝ) ^ ((a : ℤ) - b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_sub_cancel]
  have he : fiberAvg hab (errMass b) y =
      fiberAvg hab (fun x => (refLaw b x).toReal) y - fiberAvg hab (retained b) y := by
    simp only [fiberAvg, errMass, sum_sub_distrib, mul_sub]
  rw [highDensity, highDensity, he, fiberAvg_refLaw, errMass, refDensity, refDensity, h3]
  ring

theorem highDensity_square {a b : ℕ} (hab : a ≤ b) (c : ResidueGroup b → ℝ) :
    residueAvg b (fun y => highDensity hab c y ^ 2) =
      (3 : ℝ) ^ b * ∑ y, (c y - fiberAvg hab c y) ^ 2 := by
  rw [residueAvg_def]
  simp only [highDensity, mul_pow, ← mul_sum]
  rw [← mul_assoc, sq ((3 : ℝ) ^ b), inv_mul_cancel_left₀ (by positivity)]

theorem highDensity_abs {a b : ℕ} (hab : a ≤ b) (c : ResidueGroup b → ℝ) :
    residueAvg b (fun y => |highDensity hab c y|) =
      ∑ y, |c y - fiberAvg hab c y| := by
  rw [residueAvg_def]
  simp only [highDensity, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ b), ← mul_sum]
  rw [inv_mul_cancel_left₀ (by positivity)]

end Band6

/-- The primitive Fourier estimate gives the two-norm decomposition
for every pair of levels with ratio at most 1.06 above 54 million. -/
theorem band6_of_fourier
    (hF : ∀ (s : ℕ), 2 ^ 23 ≤ s → ∀ y : ResidueGroup s, IsResidueUnit y →
      ‖refLawDft s y‖ ^ 2 * (s : ℝ) ^ 5 ≤ (2048 : ℝ) ^ 5)
    {a b : ℕ} (ha : 54000000 ≤ a) (hab : a ≤ b) (hr : 100 * b ≤ 106 * a) :
    ∃ g f : ResidueGroup b → ℝ,
      (∀ y, refDensity b y - refDensity a (residueReduction hab y) = g y + f y) ∧
      residueAvg b (fun y => g y ^ 2) ≤ (0.000008 / ((a : ℝ) / 54000000) ^ 2) ^ 2 ∧
      residueAvg b (fun y => |f y|) ≤ 18 / (b : ℝ) ^ 2 := by
  refine ⟨Band6.highDensity hab (Band6.retained b), Band6.highDensity hab (Band6.errMass b),
    Band6.decompose hab, ?_, ?_⟩
  · rw [Band6.highDensity_square]
    exact (Band6.retained_energy hF ha hab hr).trans (Band6.numeric ha hab hr)
  · rw [Band6.highDensity_abs]
    exact Band6.error_l1 (ha.trans hab) hab

end CollatzPosDens
end

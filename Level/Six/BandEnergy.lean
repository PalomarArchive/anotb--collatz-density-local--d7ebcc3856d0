/-
Adapted from CollatzPosDens.Mixing, Copyright (c) 2026 Axiom Math.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Level.Six.BandFourier
public import CollatzPosDens.Mixing.MxCollisionOsc
public import CollatzPosDens.Mixing.MxOscSubadditive

/-!
# Energy of a retained band

Apply Parseval before the absolute first moment in MxCollisionOsc.
Cauchy–Schwarz over degrees then uses the aggregated head energy.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Band6

private theorem convolution_energy {m n : ℕ} (hmn : m ≤ n)
    (h t c : ResidueGroup n → ℝ) (hc : ∀ x, c x = ∑ y, h y * t (x - y))
    (κ : ℝ) (hκ : 0 ≤ κ)
    (ht : ∀ ξ : ResidueGroup n, (3 : ResidueGroup n) ^ m * ξ ≠ 0 →
      ‖fxDft n (fun y => (t y : ℂ)) ξ‖ ^ 2 ≤ κ) :
    (3 : ℝ) ^ n * ∑ y, (c y - fiberAvg hmn c y) ^ 2 ≤ κ * (3 ^ n * ∑ y, h y ^ 2) := by
  set d : ResidueGroup n → ℝ := fun y => c y - fiberAvg hmn c y
  have hcC : ∀ x, (c x : ℂ) = ∑ y : ResidueGroup n, (h y : ℂ) * (t (x - y) : ℂ) := by
    intro x
    rw [hc]
    push_cast
    rfl
  have hpt : ∀ ξ : ResidueGroup n, ‖fxDft n (fun y => (d y : ℂ)) ξ‖ ^ 2 ≤
      κ * ‖fxDft n (fun y => (h y : ℂ)) ξ‖ ^ 2 := by
    intro ξ
    rw [fxDft_sub_fiberAvg hmn c d (fun y => rfl) ξ,
      fxDft_eq_mul_of_convolution n (fun y => (h y : ℂ)) (fun y => (t y : ℂ)) _ hcC ξ]
    by_cases h0 : (3 : ResidueGroup n) ^ m * ξ ≠ 0
    · rw [ite_eq_left h0, one_mul, norm_mul, mul_pow, mul_comm κ]
      exact mul_le_mul_of_nonneg_left (ht ξ h0) (sq_nonneg _)
    · rw [ite_eq_right h0, zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
  have hPd := sum_norm_fxDft_sq n (fun y => (d y : ℂ))
  have hPh := sum_norm_fxDft_sq n (fun y => (h y : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hPd hPh
  calc
    _ = ∑ ξ : ResidueGroup n, ‖fxDft n (fun y => (d y : ℂ)) ξ‖ ^ 2 := hPd.symm
    _ ≤ ∑ ξ : ResidueGroup n, κ * ‖fxDft n (fun y => (h y : ℂ)) ξ‖ ^ 2 :=
      sum_le_sum fun ξ _ => hpt ξ
    _ = _ := by rw [← mul_sum, hPh]

theorem retained_energy (hF : FourierBound) {a b : ℕ} (ha : 54000000 ≤ a)
    (hab : a ≤ b) (hr : 100 * b ≤ 106 * a) :
    (3 : ℝ) ^ b * ∑ y, (retained b y - fiberAvg hab (retained b) y) ^ 2 ≤
      3 * Real.sqrt ((b : ℝ) * Real.log b) * (spectralCost a * (42 * Real.log b)) := by
  let R (d : ℕ) (y : ResidueGroup b) := piece b d y - fiberAvg hab (piece b d) y
  have hb := ha.trans hab
  have hk := spectralCost_nonneg a
  have hpiece : ∀ d ∈ degrees b, 3 ^ b * ∑ y, R d y ^ 2 ≤
      spectralCost a * (3 ^ b * ∑ y, gamma b d y ^ 2) := by
    intro d hd
    exact convolution_energy hab (gamma b d) (tailMass b d) (piece b d) (fun _ => rfl)
      (spectralCost a) hk (fun _ hξ => tail_fourier hF ha hab hr hd hξ)
  have hs : 3 ^ b * ∑ d ∈ degrees b, ∑ y, R d y ^ 2 ≤
      spectralCost a * (42 * Real.log b) := by
    rw [mul_sum]
    refine (sum_le_sum hpiece).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (collision hb _) hk
  have hpoint (y : ResidueGroup b) :
      (retained b y - fiberAvg hab (retained b) y) ^ 2 ≤
        (#(degrees b) : ℝ) * ∑ d ∈ degrees b, R d y ^ 2 := by
    rw [retained, fiberAvg_sum, Finset.sum_apply, ← sum_sub_distrib]
    exact sq_sum_le_card_mul_sum_sq (s := degrees b) (f := fun d => R d y)
  calc
    _ ≤ (3 : ℝ) ^ b * ∑ y, (#(degrees b) : ℝ) * ∑ d ∈ degrees b, R d y ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpoint y) (by positivity)
    _ = (#(degrees b) : ℝ) * (3 ^ b * ∑ d ∈ degrees b, ∑ y, R d y ^ 2) := by
      rw [← mul_sum, sum_comm, mul_left_comm]
    _ ≤ _ := mul_le_mul (degrees_card hb) hs (by positivity) (by positivity)

end CollatzPosDens.Band6
end

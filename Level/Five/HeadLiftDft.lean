module

public import Level.Five.HeadCollisionDefs
public import Level.Five.PrefixCrestCutoff

/-!
# Fourier coefficients of exact head densities on a larger group

For a frequency lifted from precision `a ≤ n`, the phase is constant
on the fibers over precision `n`. Averaging out these fibers leaves
the same fair sum over the binary heads.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

variable {a n D : ℕ}

theorem complex_mean_reduction (hn : n ≤ D) (F : ResidueGroup n → ℂ) :
    ((3 : ℂ) ^ D)⁻¹ * ∑ y, F (residueReduction hn y) =
      ((3 : ℂ) ^ n)⁻¹ * ∑ z, F z := by
  rw [← sum_fiberwise' univ (residueReduction hn) F]
  simp only [sum_const, card_filter_residueReduction_eq, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_sum]
  rw [show (3 : ℂ) ^ D = 3 ^ n * 3 ^ (D - n) by rw [← pow_add, Nat.add_sub_cancel' hn]]
  field_simp

/-- The ambient normalization cancels the size of each fiber. -/
theorem fxDft_lift_pair (ha : a ≤ n) (hn : n ≤ D) (f : ResidueGroup n → ℂ)
    (ξ : ResidueGroup a) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => f (residueReduction hn y))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ((3 : ℂ) ^ n)⁻¹ * ∑ z, f z * fxChar a (-(residueReduction ha z * ξ)) := by
  refine Eq.trans ?_ (complex_mean_reduction hn
    (fun z => f z * fxChar a (-(residueReduction ha z * ξ))))
  simp only [fxDft, fxChar_lift (ha.trans hn), residueReduction_residueReduction]

theorem residueReduction_headResidue (ha : a ≤ n) (w : BWord) :
    residueReduction ha (headResidue n w) = headResidue a w :=
  residueReduction_dyadicRed ha _

/-- The identity holds for all frequencies, including zero and nonunits. -/
theorem headDensity_fxDft_lift (ha : a ≤ n) (hn : n ≤ D) (H : ℕ) (V : Finset BWord)
    (d : ℕ) (ξ : ResidueGroup a) :
    ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (headDensity n H V d (residueReduction hn y) : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      ((2 : ℂ) ^ H)⁻¹ * ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ)) := by
  rw [fxDft_lift_pair ha hn (fun z => (headDensity n H V d z : ℂ)) ξ,
    headDensity_sum_complex n H V d (fun z => fxChar a (-(residueReduction ha z * ξ)))]
  simp only [residueReduction_headResidue]
  field_simp

end CollatzLocal.Five
end

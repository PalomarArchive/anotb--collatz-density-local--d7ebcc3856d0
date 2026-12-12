module

public import Level.Five.FiltersDefs
public import CollatzPosDens.Mixing.MxDftFiber

/-!
# Ternary frequency windows

The Fourier transform of a projection keeps exactly the frequencies
annihilated by the corresponding power of three. The detail between
m and n thus selects conductor exponents in the half-open interval (m,n].
-/

@[expose] public section
namespace CollatzLocal.Five

open CollatzPosDens Finset

variable {D m n k : ℕ}

theorem fxDft_sub_real (f g : ResidueGroup D → ℝ) (ξ : ResidueGroup D) :
    fxDft D (fun y => ((f y - g y : ℝ) : ℂ)) ξ =
      fxDft D (fun y => (f y : ℂ)) ξ - fxDft D (fun y => (g y : ℂ)) ξ := by
  simp only [fxDft_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem fxDft_proj (hk : k ≤ D) (f : ResidueGroup D → ℝ) (ξ : ResidueGroup D) :
    fxDft D (fun y => (proj k f y : ℂ)) ξ =
      if (3 : ResidueGroup D) ^ k * ξ = 0 then fxDft D (fun y => (f y : ℂ)) ξ else 0 := by
  have h := fxDft_sub_fiberAvg hk f (fun y => f y - proj k f y)
    (fun y => by rw [proj_eq_fiberAvg hk]) ξ
  rw [fxDft_sub_real] at h
  by_cases hz : (3 : ResidueGroup D) ^ k * ξ = 0
  · rw [ite_eq_right (not_not.mpr hz), zero_mul] at h
    rw [ite_eq_left hz]
    exact (sub_eq_zero.mp h).symm
  · rw [ite_eq_left hz, one_mul] at h
    rw [ite_eq_right hz]
    exact sub_eq_self.mp h

theorem freq_zero_of_le (hmn : m ≤ n) {ξ : ResidueGroup D}
    (hm : (3 : ResidueGroup D) ^ m * ξ = 0) : (3 : ResidueGroup D) ^ n * ξ = 0 := by
  rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc, hm, mul_zero]

/-- This form also covers levels higher than the ambient depth. -/
theorem fxDft_proj_all (k : ℕ) (f : ResidueGroup D → ℝ) (ξ : ResidueGroup D) :
    fxDft D (fun y => (proj k f y : ℂ)) ξ =
      if (3 : ResidueGroup D) ^ k * ξ = 0 then fxDft D (fun y => (f y : ℂ)) ξ else 0 := by
  rcases le_total k D with hk | hk
  · exact fxDft_proj hk f ξ
  have hz : (3 : ResidueGroup D) ^ k * ξ = 0 :=
    freq_zero_of_le hk (by rw [three_pow_self_residueGroup, zero_mul])
  rw [proj_eq_of_le hk, ite_eq_left hz]

theorem fxDft_detail_all (hmn : m ≤ n) (f : ResidueGroup D → ℝ) (ξ : ResidueGroup D) :
    fxDft D (fun y => (detail m n f y : ℂ)) ξ =
      if (3 : ResidueGroup D) ^ m * ξ ≠ 0 ∧ (3 : ResidueGroup D) ^ n * ξ = 0 then
        fxDft D (fun y => (f y : ℂ)) ξ else 0 := by
  unfold detail
  rw [fxDft_sub_real, fxDft_proj_all, fxDft_proj_all]
  by_cases hm : (3 : ResidueGroup D) ^ m * ξ = 0
  · simp [hm, freq_zero_of_le hmn hm]
  · simp [hm]

theorem fxDft_detail (hmn : m ≤ n) (_hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (ξ : ResidueGroup D) :
    fxDft D (fun y => (detail m n f y : ℂ)) ξ =
      if (3 : ResidueGroup D) ^ m * ξ ≠ 0 ∧ (3 : ResidueGroup D) ^ n * ξ = 0 then
        fxDft D (fun y => (f y : ℂ)) ξ else 0 :=
  fxDft_detail_all hmn f ξ

end CollatzLocal.Five
end

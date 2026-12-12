module

public import CollatzPosDens.Mixing.MxParseval
import Mathlib.Data.Nat.PadicValNat

/-!
# Primitive coordinates on a ternary frequency window

For a nonzero frequency in the window, removing the full power of three
from its representative leaves a unit at the exact conductor. Parseval
for normalized coefficients then uses uniform probability on the group.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens

variable {D m n k : ℕ}

private theorem annihilated_iff (hk : k ≤ D) (ω : ResidueGroup D) :
    (3 : ResidueGroup D) ^ k * ω = 0 ↔ 3 ^ (D - k) ∣ ω.val := by
  have h : (3 : ResidueGroup D) ^ k * ω = ((3 ^ k * ω.val : ℕ) : ResidueGroup D) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  refine Iff.trans ?_ (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ k))
  rw [← pow_add, Nat.add_sub_cancel' hk]

/-- All frequencies in the detail come from a primitive frequency in the stated interval. -/
theorem detail_frequency (hmn : m ≤ n) (hn : n ≤ D) {ω : ResidueGroup D}
    (hmω : (3 : ResidueGroup D) ^ m * ω ≠ 0) (hnω : (3 : ResidueGroup D) ^ n * ω = 0) :
    ∃ a, m < a ∧ a ≤ n ∧ ∃ ξ : ResidueGroup a, IsUnit ξ ∧
      ω = 3 ^ (D - a) * (ξ.val : ResidueGroup D) := by
  have hm := mt (annihilated_iff (hmn.trans hn) ω).mpr hmω
  have hω : ω.val ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  let j := padicValNat 3 ω.val
  let t := Nat.divMaxPow ω.val 3
  let a := D - j
  have hi : j < D - m :=
    lt_of_not_ge fun hj => hm ((Nat.pow_dvd_iff_le_padicValNat (by decide) hω).mpr hj)
  have lo : D - n ≤ j := (Nat.pow_dvd_iff_le_padicValNat (by decide) hω).mp
    ((annihilated_iff hn ω).mp hnω)
  have he : 3 ^ j * t = ω.val := Nat.pow_padicValNat_mul_divMaxPow _ _
  have ht : t < 3 ^ a := by
    have h : 3 ^ j * t < 3 ^ j * 3 ^ a := by
      rw [he, ← pow_add, show j + a = D by unfold a; omega]
      exact val_lt_three_pow ω
    exact Nat.lt_of_mul_lt_mul_left h
  have hv : (t : ResidueGroup a).val = t := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  have ha : m < a := by unfold a; omega
  refine ⟨a, ha, by unfold a; omega, t, ?_, ?_⟩
  · rw [← isResidueUnit_iff_isUnit (by omega), isResidueUnit_iff, hv]
    exact Nat.not_dvd_divMaxPow (by decide) hω
  · rw [hv, show D - a = j by unfold a; omega, ← ZMod.natCast_zmod_val ω,
      ← he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Parseval with the normalization matching `residueAvg`. -/
theorem normalized_fxDft_energy (f : ResidueGroup D → ℝ) :
    ∑ ω, ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ)) ω‖ ^ 2 =
      residueAvg D (fun y => f y ^ 2) := by
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow]
  rw [← mul_sum, sum_norm_fxDft_sq, residueAvg_def]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

end CollatzLocal.Five
end

module

public import Level.FixedTime.Transfer

/-!
# Exact head residues

Each retained binary head deposits its full fair mass at the reduction
of its offset modulo `3^n`. The density is relative to uniform probability
on that group, even when the head has fewer than `n` ones.
-/

@[expose] public section

namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

/-- The offset of the entire head at the band's upper precision. -/
noncomputable def headResidue (n : ℕ) (w : BWord) : ResidueGroup n :=
  dyadicRed n ⟨boff w, boff_mem_dyadic w⟩

/-- Exact head density at count `d`, for a family of length-`H` words. -/
noncomputable def headDensity (n H : ℕ) (V : Finset BWord) (d : ℕ) (y : ResidueGroup n) : ℝ :=
  (3 : ℝ) ^ n / 2 ^ H * (((V.filter (fun w => ones w = d)).filter
    (fun w => headResidue n w = y)).card : ℝ)

theorem headDensity_nonneg (n H : ℕ) (V : Finset BWord) (d : ℕ) (y : ResidueGroup n) :
    0 ≤ headDensity n H V d y := by
  unfold headDensity
  positivity

/-- Pairing the density against a real test function recovers the fair head law. -/
theorem headDensity_avg (n H : ℕ) (V : Finset BWord) (d : ℕ) (f : ResidueGroup n → ℝ) :
    residueAvg n (fun y => headDensity n H V d y * f y) =
      (∑ w ∈ V with ones w = d, f (headResidue n w)) / 2 ^ H := by
  rw [residueAvg_def, mul_sum, ← sum_fiberwise' (V.filter (fun w => ones w = d))
    (headResidue n) f, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [headDensity, sum_const, nsmul_eq_mul]
  field_simp

theorem headDensity_mean (n H : ℕ) (V : Finset BWord) (d : ℕ) :
    residueAvg n (headDensity n H V d) =
      ((V.filter (fun w => ones w = d)).card : ℝ) / 2 ^ H := by
  simpa using headDensity_avg n H V d (fun _ => 1)

/-- The unnormalized complex pairing, for Fourier sums. -/
theorem headDensity_sum_complex (n H : ℕ) (V : Finset BWord) (d : ℕ)
    (f : ResidueGroup n → ℂ) :
    ∑ y, (headDensity n H V d y : ℂ) * f y =
      (3 : ℂ) ^ n / 2 ^ H * ∑ w ∈ V with ones w = d, f (headResidue n w) := by
  rw [← sum_fiberwise' (V.filter (fun w => ones w = d)) (headResidue n) f, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [headDensity, sum_const, nsmul_eq_mul]
  push_cast
  ring

end CollatzLocal.Five
end

module

public import Level.Dyadic.Cut

/-!
# The absolute weights after a cut with the count retained
-/

@[expose] public section
namespace CollatzLocal.Binary
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def packet (s h j : ℕ) (y : ResidueGroup s) : ℂ :=
  ∑ w ∈ part h j,
    fxChar s (-(y * (num w : ResidueGroup s) * ((2 : ResidueGroup s)⁻¹)^h))

noncomputable def totalWeight (s h : ℕ) (y : ResidueGroup s) : ℝ :=
  ∑ j ∈ range (h+1), ‖packet s h j y‖

theorem totalWeight_nonneg (s h : ℕ) (y : ResidueGroup s) : 0 ≤ totalWeight s h y :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem grouped (s h : ℕ) (x : ResidueGroup s) :
    (2:ℂ)^h * refLawDft s x =
      ∑ j ∈ range (h+1), packet s h j x * refLawDft s (3^j * (x * ((2 : ResidueGroup s)⁻¹)^h)) := by
  rw [cut]
  symm
  conv_rhs => rw [← sum_fiberwise_of_maps_to (s := allWords h) (g := ones) (t := range (h+1))
    (fun w hw => mem_range.mpr
      (Nat.lt_succ_of_le ((ones_le_length w).trans_eq (mem_allWords.mp hw))))]
  refine sum_congr rfl fun j _ => ?_
  rw [packet,sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [(mem_filter.mp hw).2]

end CollatzLocal.Binary
end

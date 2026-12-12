module

public import Level.FixedTime.Transfer

/-!
# Binary transfers with a marker on the total count

The marker sees the full length, including the suffix after the
conductor has been reached.
-/

@[expose] public section
namespace CollatzLocal.Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def markedBits (D B : ℕ) (F : ℕ → ℝ) (y : ResidueGroup D) : ℝ :=
  ∑ w ∈ allWords B, bT D 0 w (fun _ => 1) y * F (ones w)

theorem markedBits_nonneg {D B : ℕ} {F : ℕ → ℝ} (hF : ∀ d, 0 ≤ F d)
    (y : ResidueGroup D) : 0 ≤ markedBits D B F y :=
  sum_nonneg fun w _ => mul_nonneg (bT_nonneg (fun _ => zero_le_one) _) (hF (ones w))

end CollatzLocal.Five
end

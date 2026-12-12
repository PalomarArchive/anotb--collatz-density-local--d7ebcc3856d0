module

public import Level.Five.MarkedStreamCut
public import Level.Five.PrefixCrestFinal

/-!
# Fifth-power bounds for finite binary streams

The bounds for a single horizon and a difference of nested horizons
have the same constant. The second uses one interval mark.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

theorem bounded_cutoff (L : ℕ) : Bounded (fun n => if n ≤ L then 1 else 0) := by
  intro n
  by_cases h : n ≤ L <;> simp [h]

theorem bounded_window (L L' : ℕ) :
    Bounded (fun n => if L < n ∧ n ≤ L' then 1 else 0) := by
  intro n
  by_cases h : L < n ∧ n ≤ L' <;> simp [h]

theorem stream_sq {s : ℕ} {y : ResidueGroup s} (hs : 1158 ≤ s) (L : ℕ)
    (hy : IsUnit y) :
    ‖stream s L y‖ ^ 2 ≤ (0.00001 : ℝ) ^ 2 * (1000 / (s : ℝ)) ^ (5 : ℕ) := by
  rw [stream_eq]
  exact power_bound_sq hs hy (bounded_cutoff L)

theorem stream_sub_sq {s L L' : ℕ} {y : ResidueGroup s} (hs : 1158 ≤ s) (h : L ≤ L')
    (hy : IsUnit y) :
    ‖stream s L' y - stream s L y‖ ^ 2 ≤
      (0.00001 : ℝ) ^ 2 * (1000 / (s : ℝ)) ^ (5 : ℕ) := by
  rw [stream_sub_eq s h]
  exact power_bound_sq hs hy (bounded_window L L')

theorem shiftedStream_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d) (H L : ℕ)
    (hξ : IsUnit ξ) :
    ‖shiftedStream a d H L ξ‖ ^ 2 ≤
      (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ) := by
  rw [shiftedStream_eq (by omega)]
  exact power_bound_sq hs (unit_shift (hξ.map _) H) (bounded_cutoff L)

theorem shiftedStream_sub_sq {a d L L' : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H : ℕ) (h : L ≤ L') (hξ : IsUnit ξ) :
    ‖shiftedStream a d H L' ξ - shiftedStream a d H L ξ‖ ^ 2 ≤
      (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ) := by
  rw [shiftedStream_sub_eq (by omega) H h]
  exact power_bound_sq hs (unit_shift (hξ.map _) H) (bounded_window L L')

/-- The same power bound for any bounded test of the stopped total. -/
theorem shiftedStream_mark_sq {a d : ℕ} {ξ : ResidueGroup a} (hs : 1158 ≤ a - d)
    (H L : ℕ) (hξ : IsUnit ξ) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖((2 : ℂ) ^ L)⁻¹ * (∑ v ∈ allWords L with a - d ≤ ones v,
      fxChar a (-(headResidue a v * (3 ^ d * (ξ * 2⁻¹ ^ H)))) * f (stop (a - d) v))‖ ^ 2 ≤
      (0.00001 : ℝ) ^ 2 * (1000 / ((a - d : ℕ) : ℝ)) ^ (5 : ℕ) := by
  rw [shiftedStream_mark_eq (by omega) H L ξ hf]
  exact power_bound_sq hs (unit_shift (hξ.map _) H) (hf.through L)

end CollatzLocal.Five.Marked
end

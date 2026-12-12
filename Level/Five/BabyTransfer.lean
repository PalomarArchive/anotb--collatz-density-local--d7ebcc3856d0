module

public import Level.Five.BabyAngle
public import Level.Five.PrefixMarkStep

/-!
# A marked count row and its exact transfer

After t bits, each count i below the required depth has one common
continuation. A new one advances the count and rotates that mass.
The last count exits with the mark at t + 1. No later cut changes it.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

open CollatzPosDens Marked Finset

noncomputable def value (d t : ℕ) (x : ResidueGroup d) (f : ℕ → ℂ) (r : Row) : ℂ :=
  ∑ i ∈ range d, (entry r i).val * continuation d t i x f

noncomputable def update (d : ℕ) (x : ResidueGroup d) (t : ℕ) (r : Row) (i : ℕ) : ℂ :=
  (entry r i).val + turn d x t (i - 1) * (prior r i).val

theorem initial {d : ℕ} (hd : 0 < d) (x : ResidueGroup d) (f : ℕ → ℂ) :
    value d 0 x f [start] = dft d x f := by
  rw [value, sum_eq_single_of_mem 0 (mem_range.mpr hd)]
  · simp [entry, start_val, continuation, dft]
  · intro i _ hi
    cases i with
    | zero => exact (hi rfl).elim
    | succ i => simp [entry, origin_val]

theorem continued {d t i : ℕ} (hi : i < d) (x : ResidueGroup d) {f : ℕ → ℂ}
    (hf : Bounded f) :
    2 * continuation d t i x f = continuation d (t + 1) i x f +
      turn d x t i * continuation d (t + 1) (i + 1) x f := by
  have he : 3 ^ i * (x * 2⁻¹ ^ t) * 2⁻¹ = 3 ^ i * (x * 2⁻¹ ^ (t + 1)) := by
    rw [pow_succ, mul_assoc, mul_assoc]
  unfold continuation turn
  rw [show d - i = d - (i + 1) + 1 by omega, cut_step _ _ _ (hf.shift t), he, shift_shift,
    pow_succ' (3 : ResidueGroup d) i, mul_assoc]

private theorem shift_sum {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) :
    ∑ i ∈ range d, g i =
      (∑ i ∈ range d, if i = 0 then 0 else g (i - 1)) + g (d - 1) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [sum_range_succ g, sum_range_succ' (fun i => if i = 0 then 0 else g (i - 1))]
    simp

/-- The exit is isolated before another bit is read. -/
theorem transfer {d : ℕ} (hd : 0 < d) (t : ℕ) (x : ResidueGroup d) {f : ℕ → ℂ}
    (hf : Bounded f) (r : Row) :
    2 * value d t x f r =
      (∑ i ∈ range d, update d x t r i * continuation d (t + 1) i x f) +
      turn d x t (d - 1) * (entry r (d - 1)).val * f (t + 1) := by
  let g (i : ℕ) := turn d x t i * (entry r i).val * continuation d (t + 1) (i + 1) x f
  have hexit : g (d - 1) = turn d x t (d - 1) * (entry r (d - 1)).val * f (t + 1) := by
    dsimp only [g]
    rw [Nat.sub_add_cancel hd, continuation, Nat.sub_self, core_zero, shift, add_zero]
  calc
    _ = (∑ i ∈ range d, (entry r i).val * continuation d (t + 1) i x f) +
        ∑ i ∈ range d, g i := by
      rw [value, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_left_comm, continued (mem_range.mp hi) x hf]
      unfold g
      ring
    _ = _ := by
      rw [shift_sum hd g, hexit, ← add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      cases i with
      | zero => simp [update, prior, origin_val]
      | succ i => simp [update, prior, g, add_mul]

end CollatzLocal.Five.Baby
end

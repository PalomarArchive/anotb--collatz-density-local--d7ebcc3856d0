module

public import Level.Five.BabyTransfer

/-!
# Cost of a checked row

The errors from a phase and a rounded complex update cost at most
720 and 4 integer units respectively. A charge of 1000 per count
therefore covers the error before dividing by two. The exact continuation
in each count has norm at most one for every allowed mark.
-/

@[expose] public section

namespace CollatzLocal.Five.Baby

open CollatzPosDens Marked Finset

theorem valid_entry {d : ℕ} {r : Row} (hr : rowCheck d r = true) {i : ℕ} (hi : i < d) :
    (entry r i).Valid := of_decide_eq_true (checkTo_sound hr hi)

private theorem prior_bound {d : ℕ} {r : Row} (hr : rowCheck d r = true)
    {i : ℕ} (hi : i < d) : ‖(prior r i).val‖ ≤ 1 := by
  rw [prior]
  split
  · simp [origin_val]
  · exact (valid_entry hr (show i - 1 < d by omega)).unit

theorem update_error {d a t : ℕ} (hd : d ≤ 4) {x : ResidueGroup d}
    (hx : x = -(a : ResidueGroup d)) {r q : Row} (hr : rowCheck d r = true)
    (hq : stepCheck d a t r q = true) {i : ℕ} (hi : i < d) :
    ‖update d x t r i - 2 * (entry q i).val‖ ≤ (1000 : ℝ) / D := by
  have hh : Residual 2 (entry r i) (phase (index d a t (i - 1))) (prior r i) (entry q i) :=
    of_decide_eq_true (checkTo_sound hq hi)
  have hu := hh.bound
  rw [Nat.cast_ofNat] at hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ?_ hu).trans
    (show (720 : ℝ) / D + 4 / D ≤ 1000 / D by norm_num [D]))
  rw [update, add_sub_add_left_eq_sub, ← sub_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (prior_bound hr hi)).trans
    (turn_error hd hx t (i - 1))

private theorem radiusSum_eq (r : Row) (d : ℕ) :
    (radiusSum r d : ℝ) = ∑ i ∈ range d, ((entry r i).b : ℝ) := by
  induction d with
  | zero => simp [radiusSum]
  | succ d ih => rw [radiusSum, Nat.cast_add, ih, sum_range_succ]

theorem final_row {d : ℕ} {r : Row} (hr : rowCheck d r = true) (t : ℕ)
    (x : ResidueGroup d) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖value d t x f r‖ ≤ (radiusSum r d : ℝ) / D := by
  rw [value, radiusSum_eq, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (hf.norm_continuation_le_one d t i x)).trans (valid_entry hr (mem_range.mp hi)).norm

theorem row_step {d a t : ℕ} (hd : 0 < d) (hd' : d ≤ 4) {x : ResidueGroup d}
    (hx : x = -(a : ResidueGroup d)) {r q : Row} (hr : rowCheck d r = true)
    (hq : stepCheck d a t r q = true) {f : ℕ → ℂ} (hf : Bounded f) :
    2 * ‖value d t x f r‖ ≤ 2 * ‖value d (t + 1) x f q‖ +
      d * ((1000 : ℝ) / D) + ((entry r (d - 1)).b : ℝ) / D := by
  let S := ∑ i ∈ range d, update d x t r i * continuation d (t + 1) i x f
  have he : ‖S - 2 * value d (t + 1) x f q‖ ≤ d * ((1000 : ℝ) / D) := by
    unfold S value
    rw [mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (s := range d)
      (g := fun _ => (1000 : ℝ) / D) ?_).trans_eq ?_)
    · intro i hi
      rw [← mul_assoc, ← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (hf.norm_continuation_le_one d (t + 1) i x)).trans
          (update_error hd' hx hr hq (mem_range.mp hi))
    · rw [sum_const, nsmul_eq_mul, card_range]
  have hS : ‖S‖ ≤ 2 * ‖value d (t + 1) x f q‖ + d * ((1000 : ℝ) / D) := by
    have hu := (norm_sub_norm_le S (2 * value d (t + 1) x f q)).trans he
    rw [norm_mul, Complex.norm_ofNat] at hu
    exact sub_le_iff_le_add'.mp hu
  have hv := valid_entry hr (show d - 1 < d by omega)
  have heq : 2 * ‖value d t x f r‖ = ‖2 * value d t x f r‖ := by
    rw [norm_mul, Complex.norm_ofNat]
  rw [heq, transfer hd t x hf]
  refine (norm_add_le _ _).trans (add_le_add hS ?_)
  rw [norm_mul, norm_mul, turn_norm, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf (t + 1))).trans hv.norm

end CollatzLocal.Five.Baby
end
